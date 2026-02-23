import React, { useState, useEffect, useRef, useCallback } from 'react';

/* ── Minimal synchronous zlib inflate/deflate for PDF stream manipulation ── */
/* Uses browser's native DecompressionStream where available, with sync fallback */
function pako_inflate(compressed) {
  /* Synchronous zlib inflate using raw JS implementation */
  /* PDF uses zlib (deflate with 2-byte header) */
  var data = compressed;
  /* Check for zlib header (78 01, 78 5E, 78 9C, 78 DA) */
  var hasHeader = data.length > 2 && data[0] === 0x78;
  var startIdx = hasHeader ? 2 : 0;
  /* Use a simple inflate implementation */
  return tinf_uncompress(data, startIdx);
}
function pako_deflate(uncompressed) {
  /* Synchronous zlib deflate - we use raw deflate + zlib wrapper */
  var deflated = tinf_compress(uncompressed);
  /* Add zlib header: 78 9C (default compression) */
  var result = new Uint8Array(deflated.length + 6);
  result[0] = 0x78;
  result[1] = 0x9C;
  result.set(deflated, 2);
  /* Add Adler-32 checksum */
  var a = 1, b = 0;
  for (var i = 0; i < uncompressed.length; i++) {
    a = (a + uncompressed[i]) % 65521;
    b = (b + a) % 65521;
  }
  var checksum = (b << 16) | a;
  result[deflated.length + 2] = (checksum >> 24) & 0xFF;
  result[deflated.length + 3] = (checksum >> 16) & 0xFF;
  result[deflated.length + 4] = (checksum >> 8) & 0xFF;
  result[deflated.length + 5] = checksum & 0xFF;
  return result;
}

/* Tiny inflate - based on tinf by Joergen Ibsen, public domain */
function tinf_uncompress(source, startIdx) {
  var TINF_OK = 0, TINF_DATA_ERROR = -3;
  var d = { source: source, sourceIndex: startIdx, tag: 0, bitcount: 0 };
  var dest = [];

  function tinf_getbit(d) {
    if (!d.bitcount--) {
      d.tag = d.source[d.sourceIndex++];
      d.bitcount = 7;
    }
    var bit = d.tag & 1;
    d.tag >>>= 1;
    return bit;
  }
  function tinf_read_bits(d, num, base) {
    if (!num) return base;
    var val = 0;
    for (var i = 0; i < num; i++) val |= tinf_getbit(d) << i;
    return val + base;
  }
  function tinf_decode_symbol(d, t) {
    var sum = 0, cur = 0, len = 0;
    do {
      cur = 2 * cur + tinf_getbit(d);
      len++;
      sum += t.table[len] || 0;
      cur -= t.table[len] || 0;
    } while (cur >= 0);
    return t.trans[sum + cur];
  }

  /* Build tree from lengths */
  function tinf_build_tree(t, lengths, off, num) {
    t.table = new Uint16Array(16);
    t.trans = new Uint16Array(288);
    for (var i = 0; i < 16; i++) t.table[i] = 0;
    for (var i = 0; i < num; i++) t.table[lengths[off + i]]++;
    t.table[0] = 0;
    var sum = 0, offs = new Uint16Array(16);
    for (var i = 0; i < 16; i++) { offs[i] = sum; sum += t.table[i]; }
    for (var i = 0; i < num; i++) {
      if (lengths[off + i]) t.trans[offs[lengths[off + i]]++] = i;
    }
  }

  var sltree = {}, sdtree = {};
  /* Build fixed trees */
  var lengths = new Uint8Array(320);
  for (var i = 0; i < 144; i++) lengths[i] = 8;
  for (var i = 144; i < 256; i++) lengths[i] = 9;
  for (var i = 256; i < 280; i++) lengths[i] = 7;
  for (var i = 280; i < 288; i++) lengths[i] = 8;
  tinf_build_tree(sltree, lengths, 0, 288);
  for (var i = 0; i < 32; i++) lengths[i] = 5;
  tinf_build_tree(sdtree, lengths, 0, 32);

  var length_bits = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  var length_base = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  var dist_bits = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  var dist_base = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];

  var clcidx = [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];

  function tinf_decode_trees(d, lt, dt) {
    var hlit = tinf_read_bits(d, 5, 257);
    var hdist = tinf_read_bits(d, 5, 1);
    var hclen = tinf_read_bits(d, 4, 4);
    var codeLen = new Uint8Array(19);
    for (var i = 0; i < hclen; i++) codeLen[clcidx[i]] = tinf_read_bits(d, 3, 0);
    var codeTree = {};
    tinf_build_tree(codeTree, codeLen, 0, 19);
    var allLengths = new Uint8Array(hlit + hdist);
    var idx = 0;
    while (idx < hlit + hdist) {
      var sym = tinf_decode_symbol(d, codeTree);
      if (sym < 16) { allLengths[idx++] = sym; }
      else if (sym === 16) { var prev = allLengths[idx - 1]; var rep = tinf_read_bits(d, 2, 3); while (rep--) allLengths[idx++] = prev; }
      else if (sym === 17) { var rep = tinf_read_bits(d, 3, 3); while (rep--) allLengths[idx++] = 0; }
      else { var rep = tinf_read_bits(d, 7, 11); while (rep--) allLengths[idx++] = 0; }
    }
    tinf_build_tree(lt, allLengths, 0, hlit);
    tinf_build_tree(dt, allLengths, hlit, hdist);
  }

  function tinf_inflate_block_data(d, lt, dt) {
    while (1) {
      var sym = tinf_decode_symbol(d, lt);
      if (sym === 256) return TINF_OK;
      if (sym < 256) { dest.push(sym); }
      else {
        sym -= 257;
        var length = tinf_read_bits(d, length_bits[sym], length_base[sym]);
        var distSym = tinf_decode_symbol(d, dt);
        var offs = tinf_read_bits(d, dist_bits[distSym], dist_base[distSym]);
        var start = dest.length - offs;
        for (var i = start; i < start + length; i++) dest.push(dest[i]);
      }
    }
  }

  function tinf_inflate_uncompressed_block(d) {
    /* Align to byte boundary */
    d.bitcount = 0;
    var length = d.source[d.sourceIndex] | (d.source[d.sourceIndex + 1] << 8);
    d.sourceIndex += 4;
    for (var i = 0; i < length; i++) dest.push(d.source[d.sourceIndex++]);
    return TINF_OK;
  }

  var bfinal, btype;
  do {
    bfinal = tinf_getbit(d);
    btype = tinf_read_bits(d, 2, 0);
    if (btype === 0) tinf_inflate_uncompressed_block(d);
    else if (btype === 1) tinf_inflate_block_data(d, sltree, sdtree);
    else if (btype === 2) {
      var lt = {}, dt = {};
      tinf_decode_trees(d, lt, dt);
      tinf_inflate_block_data(d, lt, dt);
    }
  } while (!bfinal);

  return new Uint8Array(dest);
}

/* Simple store-only "deflate" - wraps data as uncompressed deflate blocks */
/* This produces valid deflate that any PDF reader can decode */
function tinf_compress(data) {
  /* Use stored blocks (type 0) - no actual compression but always valid */
  var blocks = [];
  var pos = 0;
  var blockSize = 65535;
  while (pos < data.length) {
    var remaining = data.length - pos;
    var len = Math.min(remaining, blockSize);
    var isFinal = (pos + len >= data.length) ? 1 : 0;
    blocks.push(isFinal); /* BFINAL */
    /* Block type 00 (stored) */
    blocks.push(len & 0xFF);
    blocks.push((len >> 8) & 0xFF);
    blocks.push((~len) & 0xFF);
    blocks.push(((~len) >> 8) & 0xFF);
    for (var i = 0; i < len; i++) blocks.push(data[pos + i]);
    pos += len;
  }
  return new Uint8Array(blocks);
}

/* ── CRC32 for ZIP ── */
var crc32Table = null;
function crc32(buf) {
  if (!crc32Table) {
    crc32Table = new Uint32Array(256);
    for (var i = 0; i < 256; i++) {
      var c = i;
      for (var j = 0; j < 8; j++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
      crc32Table[i] = c;
    }
  }
  var crc = 0xFFFFFFFF;
  for (var k = 0; k < buf.length; k++) crc = crc32Table[(crc ^ buf[k]) & 0xFF] ^ (crc >>> 8);
  return (crc ^ 0xFFFFFFFF) >>> 0;
}

/* ── Minimal ZIP reader using browser native inflate ── */
async function miniUnzipAsync(u8) {
  var files = {};
  var dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  var i = 0;
  while (i < u8.length - 30) {
    if (dv.getUint32(i, true) !== 0x04034b50) { i++; continue; }
    var compMethod = dv.getUint16(i + 8, true);
    var compSize = dv.getUint32(i + 18, true);
    var fnLen = dv.getUint16(i + 26, true);
    var exLen = dv.getUint16(i + 28, true);
    var fn = "";
    for (var j = 0; j < fnLen; j++) fn += String.fromCharCode(u8[i + 30 + j]);
    var dataStart = i + 30 + fnLen + exLen;
    var rawData = u8.slice(dataStart, dataStart + compSize);
    if (compMethod === 0) {
      files[fn] = rawData;
    } else if (compMethod === 8) {
      try {
        var ds = new DecompressionStream("raw-deflate");
        var writer = ds.writable.getWriter();
        writer.write(rawData);
        writer.close();
        var chunks = [];
        var reader = ds.readable.getReader();
        while (true) {
          var rd = await reader.read();
          if (rd.done) break;
          chunks.push(rd.value);
        }
        var totalLen = 0;
        for (var ci = 0; ci < chunks.length; ci++) totalLen += chunks[ci].length;
        var result = new Uint8Array(totalLen);
        var off = 0;
        for (var ci2 = 0; ci2 < chunks.length; ci2++) { result.set(chunks[ci2], off); off += chunks[ci2].length; }
        files[fn] = result;
      } catch(e) {
        files[fn] = rawData;
      }
    }
    i = dataStart + compSize;
  }
  return files;
}

/* ── Minimal ZIP writer ── */
function miniZip(filesObj) {
  var names = Object.keys(filesObj);
  var parts = [];
  var cdEntries = [];
  var offset = 0;
  for (var fi = 0; fi < names.length; fi++) {
    var nm = names[fi];
    var data = filesObj[nm];
    if (!(data instanceof Uint8Array)) data = new TextEncoder().encode(data);
    var nameBytes = new TextEncoder().encode(nm);
    var crcVal = crc32(data);
    /* Local file header: 30 bytes + name + data (stored, no compression) */
    var lh = new Uint8Array(30 + nameBytes.length + data.length);
    var ldv = new DataView(lh.buffer);
    ldv.setUint32(0, 0x04034b50, true);
    ldv.setUint16(4, 20, true);
    ldv.setUint16(8, 0, true); /* stored */
    ldv.setUint32(14, crcVal, true);
    ldv.setUint32(18, data.length, true);
    ldv.setUint32(22, data.length, true);
    ldv.setUint16(26, nameBytes.length, true);
    lh.set(nameBytes, 30);
    lh.set(data, 30 + nameBytes.length);
    parts.push(lh);
    /* Central directory entry */
    var ce = new Uint8Array(46 + nameBytes.length);
    var cdv = new DataView(ce.buffer);
    cdv.setUint32(0, 0x02014b50, true);
    cdv.setUint16(4, 20, true);
    cdv.setUint16(6, 20, true);
    cdv.setUint16(12, 0, true);
    cdv.setUint32(16, crcVal, true);
    cdv.setUint32(20, data.length, true);
    cdv.setUint32(24, data.length, true);
    cdv.setUint16(28, nameBytes.length, true);
    cdv.setUint32(42, offset, true);
    ce.set(nameBytes, 46);
    cdEntries.push(ce);
    offset += lh.length;
  }
  var cdOffset = offset;
  var cdSize = 0;
  for (var ci = 0; ci < cdEntries.length; ci++) { parts.push(cdEntries[ci]); cdSize += cdEntries[ci].length; }
  var eocd = new Uint8Array(22);
  var edv = new DataView(eocd.buffer);
  edv.setUint32(0, 0x06054b50, true);
  edv.setUint16(8, names.length, true);
  edv.setUint16(10, names.length, true);
  edv.setUint32(12, cdSize, true);
  edv.setUint32(16, cdOffset, true);
  parts.push(eocd);
  var total = 0;
  for (var ti = 0; ti < parts.length; ti++) total += parts[ti].length;
  var result = new Uint8Array(total);
  var ro = 0;
  for (var ri = 0; ri < parts.length; ri++) { result.set(parts[ri], ro); ro += parts[ri].length; }
  return result;
}

/* ── TOKENS ── */
const NAVY = "#1B2A4A";
const GREEN = "#2D8B4E";
const GD = "#246E3E";
const WBG = "#F7F5F0";
const CBG = "#FFFFFF";
const BDR = "#E2DFD8";
const T1 = "#1B2A4A";
const T2 = "#5A6478";
const TM = "#8A9098";
const AMB = "#E67E22";

const UWS = [
  { name: "Morgan Chutter", id: 20, email: "morgan@chutteruw.com" },
  { name: "Kevin Williams", id: 21, email: "kevin@chutteruw.com" },
  { name: "Mark Paje", id: 26, email: "mark@chutteruw.com" },
  { name: "Katelyn Lane", id: 29, email: "katelyn@chutteruw.com" },
  { name: "Joey Wu", id: 31, email: "joey@chutteruw.com" },
  { name: "Matt Wooding", id: 34, email: "matt@chutteruw.com" },
  { name: "Matt Johnson", id: 35, email: "mjohnson@chutteruw.com" },
  { name: "Jay Dhawan", id: 37, email: "jay@chutteruw.com" },
  { name: "Nicholas Reid", id: 38, email: "nicholas@chutteruw.com" },
];
const DEFAULT_CONTRACTS = [
  { name: "Sompo", umr: "TBD", agreement: "TBD", term: "" },
  { name: "Atrium", umr: "TBD", agreement: "BA2504108", term: "" },
];
const STMTS = [
  { id: 1, title: "Scope of Operations", body: "The insured\u2019s business operations and scope of work remain unchanged from those previously declared and disclosed to insurers.", dp: "If not confirmed, provide details:" },
  { id: 2, title: "Loss History & Liability Claims", body: "The insured has not sustained or been involved in any liability claims, losses, incidents, or occurrences during the past five (5) years, whether reported to insurers or not.", dp: "If not confirmed, provide full details:" },
  { id: 3, title: "Revenue Variance", body: "The insured\u2019s forecasted gross revenues have not increased or decreased by more than twenty percent (20%) compared to the revenue projection for the prior twelve (12) months.", dp: "If not confirmed, provide details and updated projections:" },
];

/* ── ICONS ── */
function Chk({ size = 14 }) {
  return <svg width={size} height={size} viewBox="0 0 14 14" fill="none"><path d="M2.5 7.5L5.5 10.5L11.5 3.5" stroke="white" strokeWidth="2" strokeLinecap="round" strokeLinejoin="round" /></svg>;
}
function Alrt({ size = 16 }) {
  return <svg width={size} height={size} viewBox="0 0 16 16" fill="none"><path d="M8 1L1 14h14L8 1z" stroke={AMB} strokeWidth="1.5" fill="none" /><path d="M8 6v3" stroke={AMB} strokeWidth="1.5" strokeLinecap="round" /><circle cx="8" cy="11.5" r="0.75" fill={AMB} /></svg>;
}
function MLI() {
  return <svg width="18" height="18" viewBox="0 0 18 18" fill="none"><rect x="1.5" y="3.5" width="15" height="11" rx="2" stroke="white" strokeWidth="1.5" /><path d="M1.5 5.5L9 10L16.5 5.5" stroke="white" strokeWidth="1.5" strokeLinecap="round" /></svg>;
}
function SLD({ size = 20 }) {
  return <svg width={size} height={size} viewBox="0 0 20 20" fill="none"><path d="M10 1.5L3 4.5V9.5C3 13.5 6 16.5 10 18.5C14 16.5 17 13.5 17 9.5V4.5L10 1.5Z" stroke={NAVY} strokeWidth="1.5" fill="none" /><path d="M7 10L9 12L13 8" stroke={GREEN} strokeWidth="1.5" strokeLinecap="round" strokeLinejoin="round" /></svg>;
}
function FI({ size = 20, color = GREEN }) {
  return <svg width={size} height={size} viewBox="0 0 20 20" fill="none"><path d="M4 2h8l5 5v11a1 1 0 01-1 1H4a1 1 0 01-1-1V3a1 1 0 011-1z" stroke={color} strokeWidth="1.5" fill="none" /><path d="M12 2v5h5" stroke={color} strokeWidth="1.5" strokeLinecap="round" /></svg>;
}
function BND() {
  return <svg width="20" height="20" viewBox="0 0 20 20" fill="none"><circle cx="10" cy="10" r="8" stroke="white" strokeWidth="1.5" fill="none" /><path d="M7 10l2 2 4-4" stroke="white" strokeWidth="2" strokeLinecap="round" strokeLinejoin="round" /></svg>;
}
function UPI() {
  return <svg width="36" height="36" viewBox="0 0 48 48" fill="none"><rect x="4" y="8" width="40" height="32" rx="4" stroke={NAVY} strokeWidth="2" fill="none" opacity="0.3" /><path d="M24 30V16M24 16L18 22M24 16L30 22" stroke={GREEN} strokeWidth="2.5" strokeLinecap="round" strokeLinejoin="round" /></svg>;
}
function PDFI() {
  return <svg width="18" height="18" viewBox="0 0 18 18" fill="none"><rect x="2" y="1" width="14" height="16" rx="2" stroke="white" strokeWidth="1.5" fill="none" /><path d="M6 7h6M6 10h4" stroke="white" strokeWidth="1.2" strokeLinecap="round" /></svg>;
}
function SSI({ size = 14 }) {
  return <svg width={size} height={size} viewBox="0 0 20 20" fill="none"><rect x="2" y="2" width="16" height="16" rx="2" stroke={GREEN} strokeWidth="1.5" fill="none" /><path d="M2 7h16M2 12h16M7 2v16M12 2v16" stroke={GREEN} strokeWidth="1" opacity="0.5" /></svg>;
}

/* ── SHARED ── */
function Fade({ children, delay = 0 }) {
  const [v, setV] = useState(false);
  useEffect(() => { const t = setTimeout(() => setV(true), delay); return () => clearTimeout(t); }, [delay]);
  return (
    <div style={{ opacity: v ? 1 : 0, transform: v ? "translateY(0)" : "translateY(12px)", transition: "opacity .5s, transform .5s" }}>
      {children}
    </div>
  );
}

function EF({ label, value, onChange, disabled }) {
  return (
    <div style={{ marginBottom: 10 }}>
      <div style={{ fontSize: 11, color: TM, fontWeight: 500, marginBottom: 2 }}>{label}</div>
      <input
        value={value}
        onChange={(e) => onChange(e.target.value)}
        disabled={disabled}
        style={{ width: "100%", boxSizing: "border-box", padding: "8px 10px", border: "1px solid " + BDR, borderRadius: 6, fontSize: 14, fontWeight: 600, color: disabled ? TM : T1, fontFamily: "'DM Sans',sans-serif", background: disabled ? "#F0EFEC" : "#FEFCF8", outline: "none" }}
      />
    </div>
  );
}


/* ── BIFF8 PARSER (proven working in browser) ── */
function parseXLS(buf) {
  const u8 = new Uint8Array(buf);
  const dv = new DataView(buf);

  /* --- OLE2 Compound File: extract Workbook stream --- */
  var wb;
  if (u8[0] === 0xD0 && u8[1] === 0xCF && u8[2] === 0x11 && u8[3] === 0xE0) {
    var secSizeExp = dv.getUint16(30, true);
    var secSize = 1 << secSizeExp;
    var fatSectors = dv.getUint32(44, true);
    var firstDir = dv.getUint32(48, true);

    /* Read FAT */
    var fat = [];
    for (var fi = 0; fi < Math.min(fatSectors, 109); fi++) {
      var fatSec = dv.getUint32(76 + fi * 4, true);
      if (fatSec >= 0xFFFFFFFE) break;
      var fatOff = (fatSec + 1) * secSize;
      for (var fj = 0; fj < secSize / 4; fj++) {
        fat.push(dv.getUint32(fatOff + fj * 4, true));
      }
    }

    /* Read a chain of sectors into a byte array */
    function readChain(startSec) {
      var parts = [];
      var sec = startSec;
      var safety = 0;
      while (sec < 0xFFFFFFFE && safety++ < 10000) {
        var off = (sec + 1) * secSize;
        parts.push(u8.slice(off, off + secSize));
        sec = (sec < fat.length) ? fat[sec] : 0xFFFFFFFE;
      }
      var total = 0;
      for (var pi = 0; pi < parts.length; pi++) total += parts[pi].length;
      var result = new Uint8Array(total);
      var rOff = 0;
      for (var pi = 0; pi < parts.length; pi++) { result.set(parts[pi], rOff); rOff += parts[pi].length; }
      return result;
    }

    /* Read directory to find Workbook stream */
    var dirData = readChain(firstDir);
    var wbStart = -1, wbSize = 0;
    for (var di = 0; di + 128 <= dirData.length; di += 128) {
      var nameLen = dirData[di + 64] | (dirData[di + 65] << 8);
      var name = "";
      for (var ni = 0; ni < nameLen - 2; ni += 2) {
        name += String.fromCharCode(dirData[di + ni] | (dirData[di + ni + 1] << 8));
      }
      if (name === "Workbook" || name === "Book") {
        wbStart = dirData[di + 116] | (dirData[di + 117] << 8) | (dirData[di + 118] << 16) | (dirData[di + 119] << 24);
        wbSize = dirData[di + 120] | (dirData[di + 121] << 8) | (dirData[di + 122] << 16) | (dirData[di + 123] << 24);
        break;
      }
    }
    if (wbStart >= 0) {
      wb = readChain(wbStart);
      if (wbSize > 0 && wbSize < wb.length) wb = wb.slice(0, wbSize);
    }
  }

  if (!wb) wb = u8; /* Fallback to raw bytes if not OLE2 */

  var wbDv = new DataView(wb.buffer, wb.byteOffset, wb.byteLength);

  /* --- BIFF8 parsing on the extracted Workbook stream --- */
  const bofs = [];
  let pos = 0;
  while (pos < wb.length - 4) {
    var rt0 = wbDv.getUint16(pos, true);
    var rs0 = wbDv.getUint16(pos + 2, true);
    if (rt0 === 0x0809 && rs0 >= 8 && pos + 4 + rs0 <= wb.length) {
      var ver = wbDv.getUint16(pos + 4, true);
      var dt = wbDv.getUint16(pos + 6, true);
      if (ver === 0x0600) bofs.push({ pos: pos, type: dt });
    }
    pos += (rs0 > 0 ? 4 + rs0 : 4);
  }

  if (bofs.length < 1) return { cells: {}, sst: [] };
  const globEnd = bofs.length > 1 ? bofs[1].pos : wb.length;
  const sst = [];
  pos = bofs[0].pos;
  while (pos < globEnd - 4) {
    const rt = wbDv.getUint16(pos, true);
    const rs = wbDv.getUint16(pos + 2, true);
    if (rt === 0x00FC && rs > 8) {
      const unique = wbDv.getUint32(pos + 8, true);
      let off = pos + 12;
      const end = pos + 4 + rs;
      for (let si = 0; si < unique && off < end - 2; si++) {
        const sLen = wbDv.getUint16(off, true);
        const flags = wb[off + 2];
        off += 3;
        const wide = flags & 1, rich = flags & 8, ext = flags & 4;
        let richRuns = 0, extSz = 0;
        if (rich && off + 2 <= end) { richRuns = wbDv.getUint16(off, true); off += 2; }
        if (ext && off + 4 <= end) { extSz = wbDv.getUint32(off, true); off += 4; }
        let s = "";
        if (wide) {
          const bl = sLen * 2;
          if (off + bl <= wb.length) { const chars = []; for (let j = 0; j < sLen; j++) chars.push(String.fromCharCode(wbDv.getUint16(off + j * 2, true))); s = chars.join(""); }
          off += bl;
        } else {
          if (off + sLen <= wb.length) { const chars = []; for (let j = 0; j < sLen; j++) chars.push(String.fromCharCode(wb[off + j])); s = chars.join(""); }
          off += sLen;
        }
        off += richRuns * 4 + extSz;
        sst.push(s);
      }
    }
    pos += (rs > 0 ? 4 + rs : 4);
  }
  const sheetBofs = bofs.filter(b => b.type === 0x10);
  if (sheetBofs.length < 1) return { cells: {}, sst };
  const sheetStart = sheetBofs[0].pos;
  const sheetEnd = sheetBofs.length > 1 ? sheetBofs[1].pos : wb.length;
  const cells = {};
  pos = sheetStart;
  while (pos < sheetEnd - 4) {
    const rt = wbDv.getUint16(pos, true);
    const rs = wbDv.getUint16(pos + 2, true);
    if (rt === 0x00FD && rs >= 10) {
      const row = wbDv.getUint16(pos + 4, true), col = wbDv.getUint16(pos + 6, true);
      const idx = wbDv.getUint32(pos + 10, true);
      if (idx < sst.length) cells[row + "," + col] = sst[idx];
    } else if (rt === 0x0203 && rs >= 14) {
      const row = wbDv.getUint16(pos + 4, true), col = wbDv.getUint16(pos + 6, true);
      cells[row + "," + col] = wbDv.getFloat64(pos + 10, true);
    } else if (rt === 0x027E && rs >= 10) {
      const row = wbDv.getUint16(pos + 4, true), col = wbDv.getUint16(pos + 6, true);
      const rk = wbDv.getUint32(pos + 10, true);
      let val;
      if (rk & 2) {
        val = rk >> 2;
        if (val > 0x1FFFFFFF) val -= 0x40000000;
        if (rk & 1) val /= 100;
      } else {
        const tmp = new ArrayBuffer(8);
        const tdv = new DataView(tmp);
        tdv.setUint32(0, 0, true);
        tdv.setUint32(4, rk & 0xFFFFFFFC, true);
        val = tdv.getFloat64(0, true);
        if (rk & 1) val /= 100;
      }
      cells[row + "," + col] = val;
    } else if (rt === 0x00BE && rs >= 6) {
      /* MULRK - multiple RK values in one record */
      const row = wbDv.getUint16(pos + 4, true);
      const firstCol = wbDv.getUint16(pos + 6, true);
      const lastCol = wbDv.getUint16(pos + 4 + rs - 2, true);
      let moff = pos + 8;
      for (let mc = firstCol; mc <= lastCol && moff + 6 <= pos + 4 + rs - 2; mc++) {
        /* Each entry: xf(2) + rk(4) = 6 bytes */
        const rk = wbDv.getUint32(moff + 2, true);
        let val;
        if (rk & 2) {
          val = rk >> 2;
          if (val > 0x1FFFFFFF) val -= 0x40000000;
          if (rk & 1) val /= 100;
        } else {
          const tmp = new ArrayBuffer(8);
          const tdv = new DataView(tmp);
          tdv.setUint32(0, 0, true);
          tdv.setUint32(4, rk & 0xFFFFFFFC, true);
          val = tdv.getFloat64(0, true);
          if (rk & 1) val /= 100;
        }
        cells[row + "," + mc] = val;
        moff += 6;
      }
    } else if (rt === 0x0006 && rs >= 14) {
      /* FORMULA - read cached numeric result */
      const row = wbDv.getUint16(pos + 4, true), col = wbDv.getUint16(pos + 6, true);
      /* Bytes 6-13 of record data contain the result */
      /* Check if result is a number (not string/bool/error) */
      /* If byte 12-13 (relative to data start) == 0xFFFF, it's a string/bool/error */
      var resHi = wbDv.getUint16(pos + 16, true);
      if (resHi !== 0xFFFF) {
        /* It's a cached numeric result */
        cells[row + "," + col] = wbDv.getFloat64(pos + 10, true);
      }
    }
    pos += (rs > 0 ? 4 + rs : 4);
  }
  return { cells, sst };
}

function excelDateToISO(serial) {
  if (!serial || serial < 1) return "";
  const d = new Date((serial - 25569) * 86400000);
  return d.toISOString().split("T")[0];
}

function parseWorkup(buf) {
  const { cells } = parseXLS(buf);
  const c = (r, col) => cells[r + "," + col] || "";
  const s = (v) => String(v || "").trim();
  const n = (v) => { const x = Number(v); return isNaN(x) ? 0 : x; };
  /* Limit table: col 4 = increment, col 6 = cumulative, col 7 = label */
  const m1 = n(c(28, 4)), m2 = n(c(30, 4)), m3 = n(c(31, 4)), m4 = n(c(32, 4)), m5 = n(c(33, 4)), se = n(c(29, 4));
  /* Cumulative premiums from column 6 (formula results) - preferred source */
  const cum1 = n(c(29, 6)) || m1 + se;
  const cum2 = n(c(30, 6)) || cum1 + m2;
  const cum3 = n(c(31, 6)) || cum2 + m3;
  const cum4 = n(c(32, 6)) || cum3 + m4;
  const cum5 = n(c(33, 6)) || cum4 + m5;
  /* Selected premium: from $Xmill = formula result (35,4), falling back to (16,10) */
  var selectedPremium = n(c(35, 4)) || n(c(16, 10));
  return {
    insuredName: s(c(2, 1)), province: s(c(3, 1)), renewalDate: excelDateToISO(n(c(4, 1))),
    mailingAddress: s(c(30, 11)) || s(c(3, 1)),
    operations: s(c(7, 1)), iaoCode: s(c(8, 1)), yearsInBiz: s(c(10, 1)), yearsWithCUS: s(c(11, 1)),
    employees: s(c(12, 1)), losses: s(c(15, 1)) || "None",
    broker: s(c(2, 10)), attention: s(c(4, 10)), brokerEmail: s(c(5, 10)),
    agreementNo: s(c(8, 10)), policyNo: s(c(10, 10)),
    termStart: excelDateToISO(n(c(11, 10))), termEnd: excelDateToISO(n(c(11, 12))),
    controlNo: s(c(12, 10)), spaCode: s(c(14, 10)), premium: selectedPremium, policyFee: n(c(37, 4)) || 150,
    defaultLimit: (function() { var lb = s(c(35, 3)); var m = lb.match(/\$(\d+)\s*mill/i); return m ? "$" + Number(m[1]).toLocaleString() + ",000,000" : ""; })(),
    grossRevenue: n(c(20, 1)) || n(c(25, 1)),
    cum1M: cum1, cum2M: cum2, cum3M: cum3, cum4M: cum4, cum5M: cum5,
    avgRateCurrent: n(c(19, 11)) || n(c(20, 3)), avgRatePrevious: n(c(20, 11)),
    quotedLimit: s(c(35, 3)),
    revenuePrevYear: n(c(22, 11)), premiumPrevYear: n(c(24, 11)),
    conditions: [s(c(46, 0)), s(c(47, 0)), s(c(48, 0)), s(c(49, 0))].filter(x => x.length > 3),
  };
}

function parseCond(buf) {
  const u8 = new Uint8Array(buf);
  const strs = [];
  let cur = "";
  for (let i = 0; i < u8.length; i++) {
    if (u8[i] >= 32 && u8[i] < 127) cur += String.fromCharCode(u8[i]);
    else { if (cur.trim().length > 3) strs.push(cur.trim()); cur = ""; }
  }
  if (cur.trim().length > 3) strs.push(cur.trim());
  const conds = [], exts = [];
  for (const v of strs) {
    if (/exclusion|clause|warranty|additional insured|lma|pfas|manual|sub-surface|underground|delete endorsement|cyber/i.test(v) && v.length > 5) conds.push(v);
    if (/tenant|employee benefit|sef|medical expense|advertising|broad form/i.test(v) && v.length > 5) exts.push(v);
  }
  return { conditions: conds.length ? conds : ["As Existing"], extensions: exts, deductible: "$2,500" };
}


/* ── PDF GENERATION ── */
function dlPDFQuote(q) {
  const fd = (d) => d ? new Date(d + "T12:00:00").toLocaleDateString("en-US", { year: "numeric", month: "long", day: "numeric" }) : "";
  const lr = (q.limitTable || []).map(r =>
    '<tr style="background:' + (r.selected ? '#f0faf3' : 'transparent') + '"><td style="padding:8px 14px;border-bottom:1px solid #e2dfd8;font-size:13px;font-weight:' + (r.selected ? 700 : 400) + '">' + r.limit + '</td><td style="padding:8px 14px;border-bottom:1px solid #e2dfd8;font-size:13px;text-align:right;font-weight:700;color:' + (r.selected ? '#246E3E' : '#1B2A4A') + '">$' + r.premium.toLocaleString() + '</td></tr>'
  ).join("");
  const sel = q.limitTable && q.limitTable.find(r => r.selected);
  const cl = (q.conditions || []).map(c => "<li style='margin-bottom:3px'>" + c + "</li>").join("");
  const h = '<!DOCTYPE html><html><head><meta charset="utf-8"><style>@import url("https://fonts.googleapis.com/css2?family=DM+Sans:wght@400;500;600;700;800&display=swap");*{margin:0;padding:0;box-sizing:border-box}body{font-family:"DM Sans",sans-serif;color:#1B2A4A}@page{size:letter;margin:.5in .6in}@media print{body{-webkit-print-color-adjust:exact;print-color-adjust:exact}}</style></head><body><div style="max-width:680px;margin:0 auto;padding:16px">' +
    '<div style="background:linear-gradient(135deg,#1B2A4A,#2A3F6E);border-radius:10px;padding:24px 28px 20px;margin-bottom:20px"><div style="display:flex;justify-content:space-between"><div><div style="color:rgba(255,255,255,.5);font-size:10px;font-weight:700;letter-spacing:.08em;text-transform:uppercase;margin-bottom:6px">Chutter Underwriting Services</div><div style="color:white;font-size:22px;font-weight:800">Renewal Quote</div></div><div style="text-align:right"><div style="color:rgba(255,255,255,.5);font-size:10px">Prepared by</div><div style="color:white;font-size:13px;font-weight:600">' + q.uw.name + '</div><div style="color:rgba(255,255,255,.4);font-size:11px">' + q.uw.email + '</div></div></div></div>' +
    '<div style="display:flex;gap:14px;margin-bottom:16px"><div style="flex:1;padding:12px 16px;background:#f8f7f4;border:1px solid #e2dfd8;border-radius:8px"><div style="font-size:10px;font-weight:700;color:#8a9098;text-transform:uppercase;margin-bottom:6px">Broker</div><div style="font-size:14px;font-weight:700">' + q.broker + '</div><div style="font-size:12px;color:#5a6478">Attn: ' + q.attention + '</div><div style="font-size:11px;color:#5a6478">' + q.brokerEmail + '</div></div><div style="flex:1;padding:12px 16px;background:#f8f7f4;border:1px solid #e2dfd8;border-radius:8px"><div style="font-size:10px;font-weight:700;color:#8a9098;text-transform:uppercase;margin-bottom:6px">Named Insured</div><div style="font-size:14px;font-weight:700">' + q.insuredName + '</div><div style="font-size:12px;color:#5a6478">Policy: ' + q.policyNumber + '</div></div></div>' +
    '<div style="padding:12px 16px;background:#f0faf3;border:1.5px solid rgba(45,139,78,.25);border-radius:8px;margin-bottom:16px;display:flex;justify-content:space-between"><div><div style="font-size:10px;font-weight:700;color:#8a9098;text-transform:uppercase">Policy Term</div><div style="font-size:14px;font-weight:700;color:#246E3E">' + fd(q.renewalDate) + ' to ' + fd(q.expiryDate) + '</div></div><div style="text-align:right"><div style="font-size:10px;font-weight:700;color:#8a9098;text-transform:uppercase">Deductible</div><div style="font-size:14px;font-weight:700">' + q.deductible + '</div></div></div>' +
    '<div style="margin-bottom:16px"><div style="font-size:11px;font-weight:700;color:#8a9098;letter-spacing:.06em;text-transform:uppercase;margin-bottom:6px;border-bottom:2px solid #1B2A4A;padding-bottom:5px">Limit &amp; Premium</div><table style="width:100%;border-collapse:collapse"><thead><tr style="background:#f8f7f4"><th style="padding:7px 14px;text-align:left;font-size:11px;font-weight:700;color:#5a6478;border-bottom:1.5px solid #e2dfd8">Limit</th><th style="padding:7px 14px;text-align:right;font-size:11px;font-weight:700;color:#5a6478;border-bottom:1.5px solid #e2dfd8">Premium</th></tr></thead><tbody>' + lr + '</tbody></table>' +
    (sel ? '<div style="margin-top:8px;padding:10px 14px;background:#f0faf3;border:1.5px solid rgba(45,139,78,.25);border-radius:6px;display:flex;justify-content:space-between"><span style="font-size:13px;font-weight:700;color:#246E3E">Quoted: ' + sel.limit + '</span><span style="font-size:16px;font-weight:800;color:#246E3E">$' + sel.premium.toLocaleString() + '</span></div>' : '') +
    '<div style="margin-top:5px;font-size:11px;color:#5a6478">Policy Fee: $' + q.policyFee + ' (Non-Refundable) | Commission: 15%</div></div>' +
    '<div style="margin-bottom:16px"><div style="font-size:11px;font-weight:700;color:#8a9098;letter-spacing:.06em;text-transform:uppercase;margin-bottom:6px;border-bottom:2px solid #1B2A4A;padding-bottom:5px">Conditions</div><ul style="font-size:11px;color:#5a6478;padding-left:16px;line-height:1.6">' + (cl || "<li>As Existing</li>") + '</ul></div>' +
    '<div style="padding:12px 16px;background:#fff8f0;border:1.5px solid #f0dcc8;border-radius:8px;margin-bottom:16px"><div style="font-size:10px;font-weight:700;color:#E67E22;text-transform:uppercase;margin-bottom:3px">Important Notice</div><div style="font-size:11px;color:#5a6478;line-height:1.5">This renewal offer is valid for 30 days. To bind, the broker must confirm the Statement of Facts.</div></div>' +
    '<div style="text-align:center;font-size:10px;color:#8a9098;border-top:1px solid #e2dfd8;padding-top:10px"><strong>Chutter Underwriting Services</strong><br/>420-321 Water St, Vancouver BC | 604-984-0285</div></div></body></html>';
  var blob = new Blob([h], { type: "text/html" });
  var url = URL.createObjectURL(blob);
  var a = document.createElement("a");
  a.href = url;
  a.download = (q.insuredName || "Quote").replace(/[^a-zA-Z0-9 ]/g, "") + " - Renewal Quote.html";
  document.body.appendChild(a);
  a.click();
  document.body.removeChild(a);
  URL.revokeObjectURL(url);
}


/* ── BROKER SOF HTML GENERATOR ── */
function dlBrokerSOF(data) {
  var fd = function(d) { return d ? new Date(d + "T12:00:00").toLocaleDateString("en-US", { year: "numeric", month: "long", day: "numeric" }) : ""; };
  var fds = function(d) { try { return new Date(d + "T12:00:00").toLocaleDateString("en-CA"); } catch(e) { return d; } };
  var prem = Number(data.premium) || 0;
  var expPrem = Number(data.expiringPremium) || 0;
  var fee = Number(data.policyFee) || 0;
  var commAmt = (prem * 0.15).toFixed(2);
  var netPrem = (prem - Number(commAmt)).toFixed(2);
  var totalDue = (Number(netPrem) + fee).toFixed(2);
  var dueD = new Date(data.renewalDate + "T12:00:00");
  var dueDEnd = new Date(dueD.getFullYear(), dueD.getMonth() + 2, 0, 12);
  var dueDate = fds(dueDEnd.toISOString().split("T")[0]);
  var uwName = data.underwriter ? data.underwriter.name : "";
  var uwEmail = data.underwriter ? data.underwriter.email : "";
  var uwFirst = uwName.split(" ")[0] || "";
  var brokerEmail = data.brokerEmail || "";
  var agreementNo = data.agreementNo || (data.contract ? data.contract.agreement : "TBD") || "TBD";
  var contractName = data.contract ? data.contract.name : "";
  var condList = ["As Existing"];
  var condHtml = '<li style="margin-bottom:3px">As Existing</li>';
  var condText = "As Existing";

  var css = '*{margin:0;padding:0;box-sizing:border-box}body{font-family:"DM Sans",sans-serif;background:#F7F5F0;color:#1B2A4A}' +
    '.wrap{max-width:640px;margin:0 auto;padding:20px}' +
    '.hdr{background:linear-gradient(135deg,#1B2A4A,#2A3F6E);padding:26px 24px 22px;text-align:center}' +
    '.hdr h1{color:#fff;font-size:22px;font-weight:700;margin:0 0 3px}.hdr p{color:rgba(255,255,255,.5);font-size:13px;margin:0}' +
    '.hdr .sub{color:rgba(255,255,255,.5);font-size:11px;font-weight:700;letter-spacing:.08em;text-transform:uppercase;margin-bottom:8px}' +
    '.quote{background:linear-gradient(135deg,#F0FAF3,#E8F5EC);border:1.5px solid rgba(45,139,78,.25);border-radius:12px;padding:20px 24px;margin-bottom:16px;text-align:center}' +
    '.quote .nm{font-size:20px;font-weight:800;margin-bottom:2px}.quote .cgl{font-size:13px;color:#5A6478;margin-bottom:14px}' +
    '.quote .nums{display:flex;justify-content:center;gap:28px;margin-bottom:14px}' +
    '.quote .lb{font-size:10px;font-weight:700;color:#8A9098;text-transform:uppercase}.quote .vl{font-size:22px;font-weight:800;color:#246E3E}' +
    '.quote .ex{font-size:14px;font-weight:600;color:#8A9098;text-decoration:line-through;margin-bottom:2px}' +
    '.quote .sp{width:1px;background:rgba(45,139,78,.2)}.quote .mt{display:flex;justify-content:center;gap:20px;font-size:12px;color:#5A6478}' +
    '.cd{background:#fff;border:1.5px solid #E2DFD8;border-radius:10px;padding:18px 22px;margin-bottom:14px}' +
    '.cd.ok{background:#F0FAF3;border-color:#2D8B4E}.cd.fail{background:#FFF8F0;border-color:#E67E22}' +
    '.cd .tp{display:flex;align-items:flex-start;gap:12px}' +
    '.cd .nu{width:26px;height:26px;min-width:26px;border-radius:6px;display:flex;align-items:center;justify-content:center;background:#EBE8E2;color:#fff;font-size:12px;font-weight:700}' +
    '.cd .nu.ok{background:#2D8B4E}.cd .nu.fail{background:#E67E22}' +
    '.cd .tt{font-weight:700;font-size:14px;margin-bottom:5px}.cd .bd{font-size:13px;line-height:1.6;color:#5A6478}' +
    '.bs{display:flex;gap:8px;margin-top:14px;margin-left:38px}' +
    '.bt{padding:6px 16px;border-radius:6px;font-size:13px;font-weight:600;cursor:pointer;border:1.5px solid #D0CEC8;background:transparent;color:#5A6478;font-family:"DM Sans",sans-serif}' +
    '.bt.so{border-color:#2D8B4E;background:#2D8B4E;color:#fff}.bt.sf{border-color:#E67E22;background:#E67E22;color:#fff}' +
    '.dt{margin-top:12px;margin-left:38px;display:none}.dt.sh{display:block}' +
    '.dt textarea{width:100%;border:1px solid #E0D8CC;border-radius:6px;padding:8px 10px;font-size:13px;font-family:"DM Sans",sans-serif;resize:vertical;outline:none}' +
    '.dt .dp{font-size:12px;font-weight:600;color:#E67E22;margin-bottom:4px}' +
    '.dc{margin-bottom:14px;padding:16px 20px;background:#fff;border:1.5px solid #E2DFD8;border-radius:10px}.dc.ck{border-color:#2D8B4E}' +
    '.dc p{font-size:13px;color:#5A6478;line-height:1.6;margin:0 0 12px}' +
    '.cr{display:flex;align-items:center;gap:10px;cursor:pointer;background:none;border:none;padding:0;font-family:"DM Sans",sans-serif}' +
    '.cb{width:20px;height:20px;border-radius:5px;border:1.5px solid #C8C5BE;display:flex;align-items:center;justify-content:center}.cb.on{border-color:#2D8B4E;background:#2D8B4E}.cb svg{display:none}.cb.on svg{display:block}' +
    '.cl{font-size:13px;font-weight:600;color:#5A6478}.cl.on{color:#2D8B4E}' +
    '.sg{margin-bottom:14px;padding:16px 20px;background:#fff;border:1.5px solid #E2DFD8;border-radius:10px}' +
    '.sg input{width:100%;border:none;border-bottom:1.5px solid #E2DFD8;padding:8px 0;font-size:16px;font-family:"DM Sans",sans-serif;font-weight:600;color:#1B2A4A;outline:none}' +
    '.sg .lb{font-size:11px;color:#8A9098;margin-top:4px}' +
    '.ac{padding:18px 22px;background:#fff;border:1.5px solid #E2DFD8;border-radius:10px}' +
    '.sh{font-size:11px;font-weight:700;color:#8A9098;letter-spacing:.06em;text-transform:uppercase;margin-bottom:10px;margin-top:4px}' +
    '.g2{display:grid;grid-template-columns:1fr 1fr;gap:8px 22px}.g2 .fl{font-size:11px;color:#8A9098;font-weight:500}.g2 .fv{font-size:13px;color:#1B2A4A;font-weight:600}' +
    '.bb{width:100%;padding:13px;border-radius:8px;font-size:15px;font-weight:700;cursor:pointer;border:none;color:#fff;font-family:"DM Sans",sans-serif;display:flex;align-items:center;justify-content:center;gap:10px}.bb.gn{background:linear-gradient(135deg,#2D8B4E,#246E3E)}.bb:disabled{opacity:.6;cursor:wait}' +
    '#conf{display:none}' +
    '.cs{background:#fff;border:1.5px solid #E2DFD8;border-radius:10px;padding:22px 26px;margin-bottom:16px}' +
    '.rw{display:flex;justify-content:space-between;padding:7px 0;border-bottom:1px solid #E2DFD8;font-size:13px}.rw .rl{color:#5A6478}.rw .rv{color:#1B2A4A;font-weight:600;text-align:right}.rw .rv.gn{color:#246E3E;font-weight:800}' +
    '.hh{font-size:11px;font-weight:700;color:#8A9098;letter-spacing:.06em;text-transform:uppercase;border-bottom:2px solid #1B2A4A;padding-bottom:8px;margin-bottom:12px}' +
    '.ig{display:grid;grid-template-columns:1fr 1fr 70px 70px 70px 60px 80px;gap:4px}' +
    '.ih{background:#1B2A4A;padding:9px 10px;border-radius:8px 8px 0 0}.ih div{font-size:9px;font-weight:700;color:rgba(255,255,255,.8)}' +
    '.ib{padding:10px}.ib div{font-size:11px}' +
    '.tb{display:flex;gap:5px;margin-bottom:18px;background:#EBE8E2;border-radius:10px;padding:4px}' +
    '.tn{flex:1;padding:9px 12px;border-radius:8px;border:none;font-size:12px;font-weight:600;cursor:pointer;font-family:"DM Sans",sans-serif;text-align:center}.tn.a{background:#fff;color:#1B2A4A}.tn.i{background:transparent;color:#8A9098}' +
    '.st{display:none}.st.a{display:block}' +
    '.pb{margin-top:16px;width:100%;padding:13px;border-radius:8px;font-size:15px;font-weight:700;cursor:pointer;border:none;background:linear-gradient(135deg,#1B2A4A,#2A3F6E);color:#fff;font-family:"DM Sans",sans-serif}' +
    '#es{padding:10px 16px;border-radius:8px;text-align:center;font-size:13px;font-weight:600;margin-bottom:14px;display:none}' +
    '@media print{body{background:#fff}.wrap{padding:10px}button,.bs,.pb,.bb,.tb,#es{display:none!important}#sf{display:none!important}#conf{display:block!important}.st{display:block!important}.hdr,.quote,.cs{-webkit-print-color-adjust:exact;print-color-adjust:exact}}';

  function sofCard(id, title, body, dp) {
    return '<div class="cd" id="s' + id + '"><div class="tp"><div class="nu" id="n' + id + '">' + id + '</div><div><div class="tt">' + title + '</div><div class="bd">' + body + '</div></div></div><div class="bs"><button class="bt" onclick="tg(' + id + ',true)">Confirmed</button><button class="bt" onclick="tg(' + id + ',false)">Cannot Confirm</button></div><div class="dt" id="d' + id + '"><div class="dp">' + dp + '</div><textarea id="t' + id + '" rows="2" placeholder="Enter details..."></textarea></div></div>';
  }

  var html = '<!DOCTYPE html><html><head><meta charset="utf-8"><title>Quote & SOF - ' + data.insuredName + '</title>' +
    '<link href="https://fonts.googleapis.com/css2?family=DM+Sans:wght@400;500;600;700;800&family=Playfair+Display:wght@700;800&display=swap" rel="stylesheet">' +
    '<scr'+'ipt src="https://cdn.jsdelivr.net/npm/@emailjs/browser@4/dist/email.min.js"><\/scr'+'ipt>' +
    '<style>' + css + '</style></head><body>' +
    '<div class="hdr"><div class="sub">Chutter Underwriting Services</div><h1>Renewal Quote & Statement of Facts</h1><p>' + data.insuredName + ' \u2014 ' + data.policyNumber + '</p></div>' +
    '<div class="wrap">' +
    '<div class="quote"><div class="lb" style="margin-bottom:6px">Renewal Quote</div><div class="nm">' + data.insuredName + '</div><div class="cgl">Commercial General Liability</div><div class="nums"><div><div class="lb">Limit</div><div class="vl">' + data.limit + '</div></div><div class="sp"></div><div><div class="lb">Premium</div>' + (expPrem > 0 ? '<div class="ex">$' + expPrem.toLocaleString() + '</div>' : '') + '<div class="vl">$' + prem.toLocaleString() + '</div></div></div><div class="mt"><span>Policy Fee: $' + fee + '</span><span>Deductible: ' + data.deductible + '</span><span>Commission: 15%</span></div></div>' +
    '<div class="cd" style="margin-bottom:16px"><div class="sh" style="margin-top:0">Policy Details</div><div class="g2"><div><div class="fl">Policy Number</div><div class="fv">' + data.policyNumber + '</div></div><div><div class="fl">Effective</div><div class="fv">' + fd(data.renewalDate) + '</div></div><div><div class="fl">Expiry</div><div class="fv">' + fd(data.expiryDate) + '</div></div><div><div class="fl">Province</div><div class="fv">' + data.province + '</div></div><div><div class="fl">Operations</div><div class="fv">' + data.operations + '</div></div><div><div class="fl">Broker</div><div class="fv">' + data.broker + '</div></div></div></div>' +
    '<div class="cd" style="margin-bottom:16px"><div class="sh" style="margin-top:0">Terms & Conditions</div><ul style="font-size:13px;color:#5A6478;padding-left:18px;line-height:1.7">' + condHtml + '</ul></div>' +
    '<div id="sf"><div class="sh">Statement of Facts</div>' +
    sofCard(1, "Scope of Operations", "The insured\u2019s business operations and scope of work remain unchanged from those previously declared and disclosed to insurers.", "If not confirmed, provide details:") +
    sofCard(2, "Loss History & Liability Claims", "The insured has not sustained or been involved in any liability claims, losses, incidents, or occurrences during the past five (5) years, whether reported to insurers or not.", "If not confirmed, provide full details:") +
    sofCard(3, "Revenue Variance", "The insured\u2019s forecasted gross revenues have not increased or decreased by more than twenty percent (20%) compared to the revenue projection for the prior twelve (12) months.", "If not confirmed, provide details and updated projections:") +
    '<div class="dc" id="db"><div class="sh" style="margin-top:0">Declaration</div><p>By submitting this form, I warrant that I have made reasonable enquiries of the Named Insured and that the responses provided above are true, accurate, and complete.</p><button class="cr" onclick="td()"><div class="cb" id="dcc"><svg width="12" height="12" viewBox="0 0 14 14" fill="none"><path d="M2.5 7.5L5.5 10.5L11.5 3.5" stroke="white" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"/></svg></div><span class="cl" id="dl">I agree to the above declaration</span></button></div>' +
    '<div class="sg"><div class="sh" style="margin-top:0">Broker Contact</div><div class="lb" style="margin-bottom:6px">Please confirm your email address for correspondence</div><input type="email" id="be" value="' + brokerEmail + '" placeholder="your.email@brokerage.com" style="width:100%;border:none;border-bottom:1.5px solid #E2DFD8;padding:8px 0;font-size:14px;font-family:DM Sans,sans-serif;font-weight:500;color:#1B2A4A;outline:none" /></div>' +
    '<div class="sg"><div class="sh" style="margin-top:0">Broker Signature</div><input type="text" id="sn" placeholder="Type your full name" /><div class="lb">Date: ' + new Date().toLocaleDateString("en-US", { year: "numeric", month: "long", day: "numeric" }) + '</div></div>' +
    '<div class="ac" id="ab"><div style="text-align:center;color:#8A9098;font-size:13px">Please respond to all three statements.</div></div></div>' +
    '<div id="es"></div>' +
    '<div id="conf">' +
    '<div style="background:linear-gradient(135deg,#246E3E,#2D8B4E);border-radius:12px;padding:24px;text-align:center;margin-bottom:18px"><div style="width:52px;height:52px;border-radius:50%;background:rgba(255,255,255,.15);display:flex;align-items:center;justify-content:center;margin:0 auto 12px"><svg width="26" height="26" viewBox="0 0 28 28" fill="none"><path d="M5 14L11 20L23 8" stroke="white" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/></svg></div><h2 style="color:#fff;font-size:20px;font-weight:800;margin:0 0 4px;font-family:Playfair Display,serif">Policy Bound</h2><p style="color:rgba(255,255,255,.7);font-size:14px;margin:0">' + data.insuredName + ' \u2014 ' + data.limit + ' = $' + prem.toLocaleString() + '</p><p id="em-msg" style="color:rgba(255,255,255,.5);font-size:12px;margin-top:8px"></p></div>' +
    '<div class="cs"><div class="hh">Bind Confirmation</div>' +
    '<div class="rw"><span class="rl">Named Insured</span><span class="rv">' + data.insuredName + '</span></div>' +
    '<div class="rw"><span class="rl">Policy Number</span><span class="rv">' + data.policyNumber + '</span></div>' +
    '<div class="rw"><span class="rl">Effective</span><span class="rv">' + fd(data.renewalDate) + '</span></div>' +
    '<div class="rw"><span class="rl">Expiry</span><span class="rv">' + fd(data.expiryDate) + '</span></div>' +
    '<div class="rw"><span class="rl">Limit</span><span class="rv">' + data.limit + '</span></div>' +
    '<div class="rw"><span class="rl">Premium</span><span class="rv gn">$' + prem.toLocaleString() + '</span></div>' +
    '<div class="rw"><span class="rl">Policy Fee</span><span class="rv">$' + fee + '</span></div>' +
    '<div class="rw"><span class="rl">Conditions</span><span class="rv">As Existing</span></div>' +
    '<div class="hh" style="margin-top:18px">SOF Results</div>' +
    '<div class="rw"><span class="rl">1. Scope of Operations</span><span class="rv" id="c1"></span></div>' +
    '<div class="rw"><span class="rl">2. Loss History</span><span class="rv" id="c2"></span></div>' +
    '<div class="rw"><span class="rl">3. Revenue Variance</span><span class="rv" id="c3"></span></div>' +
    '<div class="rw"><span class="rl">Confirmed by</span><span class="rv" id="cs"></span></div>' +
    '<div class="rw"><span class="rl">Date</span><span class="rv" id="cdd"></span></div>' +
    '</div>' +
    '<div style="text-align:center;padding:20px 0 10px;font-size:13px;color:#8A9098">Your underwriter has been notified. No further action required.</div>' +
    '<button class="pb" onclick="window.print()">Print / Save as PDF</button>' +
    '</div></div>';

  /* JavaScript for the standalone HTML */
  var js = 'var st={1:null,2:null,3:null},dk=false;\n' +
    'emailjs.init("oIGyJtnfFX85Kwg0O");\n' +
    'function tg(id,v){if(st[id]===v)st[id]=null;else st[id]=v;var c=document.getElementById("s"+id),n=document.getElementById("n"+id),d=document.getElementById("d"+id),bs=c.querySelectorAll(".bt");c.className="cd"+(st[id]===true?" ok":st[id]===false?" fail":"");n.className="nu"+(st[id]===true?" ok":st[id]===false?" fail":"");if(st[id]===true){n.innerHTML="\\u2713";bs[0].className="bt so";bs[1].className="bt"}else if(st[id]===false){n.innerHTML=id;bs[0].className="bt";bs[1].className="bt sf"}else{n.innerHTML=id;bs[0].className="bt";bs[1].className="bt"}d.className=st[id]===false?"dt sh":"dt";up()}\n' +
    'function td(){dk=!dk;document.getElementById("dcc").className=dk?"cb on":"cb";document.getElementById("dl").className=dk?"cl on":"cl";document.getElementById("db").className=dk?"dc ck":"dc";up()}\n' +
    'function up(){var aa=st[1]!==null&&st[2]!==null&&st[3]!==null,ac=st[1]===true&&st[2]===true&&st[3]===true,sg=document.getElementById("sn").value.trim(),em=document.getElementById("be").value.trim(),bx=document.getElementById("ab");if(!aa){bx.innerHTML=\'<div style="text-align:center;color:#8A9098;font-size:13px">Please respond to all three statements.</div>\';return}if(!dk){bx.innerHTML=\'<div style="text-align:center;color:#8A9098;font-size:13px">Please accept the declaration.</div>\';return}if(!em||em.indexOf("@")<1){bx.innerHTML=\'<div style="text-align:center;color:#8A9098;font-size:13px">Please confirm your email address above.</div>\';return}if(!sg){bx.innerHTML=\'<div style="text-align:center;color:#8A9098;font-size:13px">Please type your name as signature above.</div>\';return}if(ac){bx.innerHTML=\'<div style="display:flex;align-items:center;gap:8px;margin-bottom:10px"><div style="width:8px;height:8px;border-radius:50%;background:#2D8B4E"></div><span style="font-size:13px;font-weight:600;color:#2D8B4E">All confirmed \\u2014 I hereby authorize Chutter Underwriting Services to bind coverage as quoted above.</span></div><button class="bb gn" onclick="bd()">Authorize to Bind</button>\'}else{bx.innerHTML=\'<div style="display:flex;align-items:center;gap:8px;margin-bottom:8px;font-size:13px;font-weight:600;color:#E67E22">Underwriter review required</div><button class="bb" style="background:linear-gradient(135deg,#1B2A4A,#2A3F6E)" onclick="bd()">Submit for Review</button>\'}}\n' +
    'document.getElementById("sn").addEventListener("input",up);\n' +
    'document.getElementById("be").addEventListener("input",up);\n' +
    'function bd(){\n' +
    '  var btn=document.querySelector(".bb");if(btn){btn.disabled=true;btn.textContent="Sending notification..."}\n' +
    '  var sg=document.getElementById("sn").value;\n' +
    '  var brokerEm=document.getElementById("be").value.trim();\n' +
    '  var dn=new Date().toLocaleDateString("en-US",{year:"numeric",month:"long",day:"numeric"});\n' +
    '  var ac=st[1]===true&&st[2]===true&&st[3]===true;\n' +
    '  var sofLines=[\n' +
    '    "1. Scope of Operations: "+(st[1]===true?"Confirmed":"NOT CONFIRMED - "+(document.getElementById("t1").value||"N/A")),\n' +
    '    "2. Loss History: "+(st[2]===true?"Confirmed":"NOT CONFIRMED - "+(document.getElementById("t2").value||"N/A")),\n' +
    '    "3. Revenue Variance: "+(st[3]===true?"Confirmed":"NOT CONFIRMED - "+(document.getElementById("t3").value||"N/A"))\n' +
    '  ];\n' +
    '  var subj=ac?"BOUND - ' + data.insuredName + ' - ' + data.policyNumber + '":"REFERRAL - ' + data.insuredName + ' - ' + data.policyNumber + '";\n' +
    '  var msg="Hi ' + uwFirst + ',\\n\\n"+(ac?"All SOF confirmed. Broker has authorized to bind.":"UW review needed \\u2014 see SOF details below.")+"\\n\\n--- POLICY DETAILS ---\\n\\nInsured: ' + data.insuredName + '\\nPolicy: ' + data.policyNumber + '\\nEffective: ' + fd(data.renewalDate) + '\\nExpiry: ' + fd(data.expiryDate) + '\\nLimit: ' + data.limit + '\\nPremium: $' + prem.toLocaleString() + '\\nPolicy Fee: $' + fee + '\\nCommission: 15%\\nDeductible: ' + data.deductible + '\\n\\nConditions:\\n' + condText + '\\n\\n--- SOF RESULTS ---\\n\\n"+sofLines.join("\\n")+"\\n\\nConfirmed by: "+sg+"\\nDate: "+dn+"\\nBroker Email: "+brokerEm+"\\n\\n--- INVOICE ---\\n\\nGross Premium: $' + prem.toLocaleString() + '\\nCommission (15%): $' + commAmt + '\\nNet Premium: $' + netPrem + '\\nPolicy Fee: $' + fee + '\\nTotal Due: $' + totalDue + '\\nDue Date: ' + dueDate + '\\n\\n--- BROKER ---\\n\\n' + data.broker + '\\nAttn: ' + data.attention + '\\nEmail: "+brokerEm+"\\n\\nThis notification was sent automatically from the Renewal Express SOF form.";\n' +
    '  emailjs.send("service_sy45zmp","template_w1db8nd",{\n' +
    '    to_email:"' + uwEmail + '",\n' +
    '    subject:subj,\n' +
    '    message:msg,\n' +
    '    from_name:sg+" (via ' + data.broker + ')",\n' +
    '    reply_to:brokerEm\n' +
    '  }).then(function(){\n' +
    '    saveBound(ac);\n' +
    '    showConf(sg,dn,ac,"\\u2713 Bind notification sent to ' + uwEmail + '");\n' +
    '  },function(err){\n' +
    '    console.error("EmailJS error:",err);\n' +
    '    saveBound(ac);\n' +
    '    showConf(sg,dn,ac,"\\u26A0 Email failed to send \\u2014 please forward this page to ' + uwEmail + '");\n' +
    '  });\n' +
    '}\n' +
    'function saveBound(ac){\n' +
    '  try{\n' +
    '    var entry={\n' +
    '      insuredName:"' + (data.insuredName || '').replace(/"/g, '\\"') + '",\n' +
    '      policyNumber:"' + (data.policyNumber || '').replace(/"/g, '\\"') + '",\n' +
    '      province:"' + (data.province || '').replace(/"/g, '\\"') + '",\n' +
    '      operations:"' + (data.operations || '').replace(/"/g, '\\"') + '",\n' +
    '      employees:"' + (data.employees || '').replace(/"/g, '\\"') + '",\n' +
    '      losses:"' + (data.losses || '').replace(/"/g, '\\"') + '",\n' +
    '      broker:"' + (data.broker || '').replace(/"/g, '\\"') + '",\n' +
    '      attention:"' + (data.attention || '').replace(/"/g, '\\"') + '",\n' +
    '      brokerEmail:"' + (data.brokerEmail || '').replace(/"/g, '\\"') + '",\n' +
    '      premium:"' + String(prem) + '",\n' +
    '      expiringPremium:"' + String(expPrem) + '",\n' +
    '      limit:"' + (data.limit || '').replace(/"/g, '\\"') + '",\n' +
    '      policyFee:"' + String(fee) + '",\n' +
    '      deductible:"' + (data.deductible || '').replace(/"/g, '\\"') + '",\n' +
    '      renewalDate:"' + (data.renewalDate || '') + '",\n' +
    '      expiryDate:"' + (data.expiryDate || '') + '",\n' +
    '      agreementNo:"' + agreementNo + '",\n' +
    '      controlNo:"' + (data.controlNo || '') + '",\n' +
    '      mailingAddress:"' + (data.mailingAddress || '').replace(/"/g, '\\"') + '",\n' +
    '      boundDate:new Date().toISOString(),\n' +
    '      boundBy:document.getElementById("sn").value.trim(),\n' +
    '      sofConfirmed:ac,\n' +
    '      _key:"bound:"+"' + (data.policyNumber || '') + '"\n' +
    '    };\n' +
    '    var list=[];\n' +
    '    try{var s=localStorage.getItem("cus_bound");if(s)list=JSON.parse(s)}catch(e){}\n' +
    '    list=[entry].concat(list.filter(function(x){return x._key!==entry._key}));\n' +
    '    localStorage.setItem("cus_bound",JSON.stringify(list));\n' +
    '  }catch(e){console.error("saveBound error:",e)}\n' +
    '}\n' +
    'function showConf(sg,dn,ac,emailMsg){\n' +
    '  document.getElementById("sf").style.display="none";\n' +
    '  document.getElementById("conf").style.display="block";\n' +
    '  document.getElementById("em-msg").textContent=emailMsg;\n' +
    '  for(var i=1;i<=3;i++){var e=document.getElementById("c"+i);e.textContent=st[i]===true?"\\u2713 Confirmed":"\\u2717 Not Confirmed \\u2014 "+(document.getElementById("t"+i).value||"N/A");e.style.color=st[i]===true?"#246E3E":"#E67E22"}\n' +
    '  document.getElementById("cs").textContent=sg;\n' +
    '  document.getElementById("cdd").textContent=dn;\n' +
    '  window.scrollTo(0,0);\n' +
    '  var esb=document.getElementById("es");\n' +
    '  esb.style.display="block";\n' +
    '  if(emailMsg.indexOf("\\u2713")===0){esb.style.background="#F0FAF3";esb.style.color="#246E3E";esb.style.border="1.5px solid rgba(45,139,78,.25)"}else{esb.style.background="#FFF8F0";esb.style.color="#E67E22";esb.style.border="1.5px solid #f0dcc8"}\n' +
    '  esb.textContent=emailMsg;\n' +
    '}';

  html += '<scr'+'ipt>' + js + '<\/scr'+'ipt></body></html>';

  var blob = new Blob([html], { type: "text/html" });
  var url = URL.createObjectURL(blob);
  var a = document.createElement("a");
  a.href = url;
  a.download = (data.insuredName || "SOF").replace(/[^a-zA-Z0-9 ]/g, "") + " - Quote & SOF.html";
  document.body.appendChild(a);
  a.click();
  document.body.removeChild(a);
  URL.revokeObjectURL(url);
}

/* ── APP ── */
function App() {
  const [step, setStep] = useState("drop");
  const [intake, setIntake] = useState(null);
  const [qd, setQd] = useState(null);
  const [boundList, setBoundList] = useState(function() {
    try { var s = localStorage.getItem("cus_bound"); return s ? JSON.parse(s) : []; } catch(e) { return []; }
  });
  const [quotedList, setQuotedList] = useState(function() {
    try { var s = localStorage.getItem("cus_quoted"); return s ? JSON.parse(s) : []; } catch(e) { return []; }
  });
  const [contracts, setContracts] = useState(DEFAULT_CONTRACTS);

  useEffect(function() {
    try { localStorage.setItem("cus_bound", JSON.stringify(boundList)); } catch(e) {}
  }, [boundList]);

  useEffect(function() {
    try { localStorage.setItem("cus_quoted", JSON.stringify(quotedList)); } catch(e) {}
  }, [quotedList]);

  function saveQuoted(d) {
    var entry = {
      insuredName: d.insuredName, policyNumber: d.policyNumber, province: d.province,
      operations: d.operations, employees: d.employees, losses: d.losses,
      broker: d.broker, attention: d.attention, brokerEmail: d.brokerEmail,
      premium: d.premium, expiringPremium: d.expiringPremium, limit: d.limit,
      policyFee: d.policyFee, deductible: d.deductible,
      renewalDate: d.renewalDate, expiryDate: d.expiryDate,
      grossRevenue: d.grossRevenue, yearsInBiz: d.yearsInBiz, yearsWithCUS: d.yearsWithCUS,
      underwriter: d.underwriter, contract: d.contract,
      conditions: d.conditions, extensions: d.extensions,
      agreementNo: d.agreementNo, controlNo: d.controlNo, spaCode: d.spaCode, iaoCode: d.iaoCode, mailingAddress: d.mailingAddress, avgRateCurrent: d.avgRateCurrent,
      quotedDate: new Date().toISOString(),
      _key: "quoted:" + (d.policyNumber || Date.now())
    };
    setQuotedList(function(prev) { return [entry].concat(prev.filter(function(x) { return x._key !== entry._key; })); });
  }

  function bindQuoted(key) {
    var entry = quotedList.find(function(x) { return x._key === key; });
    if (!entry) return;
    var bound = Object.assign({}, entry, {
      boundDate: new Date().toISOString(),
      boundBy: entry.underwriter ? entry.underwriter.name : "",
      _key: "bound:" + (entry.policyNumber || Date.now())
    });
    setBoundList(function(prev) { return [bound].concat(prev); });
    setQuotedList(function(prev) { return prev.filter(function(x) { return x._key !== key; }); });
  }

  function saveBound(d) {
    var entry = {
      insuredName: d.insuredName, policyNumber: d.policyNumber, province: d.province,
      operations: d.operations, employees: d.employees, losses: d.losses,
      broker: d.broker, attention: d.attention, brokerEmail: d.brokerEmail,
      premium: d.premium, expiringPremium: d.expiringPremium, limit: d.limit,
      policyFee: d.policyFee, deductible: d.deductible,
      renewalDate: d.renewalDate, expiryDate: d.expiryDate,
      grossRevenue: d.grossRevenue, yearsInBiz: d.yearsInBiz, yearsWithCUS: d.yearsWithCUS,
      underwriter: d.underwriter, contract: d.contract,
      conditions: d.conditions, extensions: d.extensions,
      agreementNo: d.agreementNo, controlNo: d.controlNo, spaCode: d.spaCode, iaoCode: d.iaoCode, mailingAddress: d.mailingAddress, avgRateCurrent: d.avgRateCurrent,
      boundDate: new Date().toISOString(),
      boundBy: d.underwriter ? d.underwriter.name : "",
      _key: "bound:" + (d.policyNumber || Date.now())
    };
    setBoundList(function(prev) { return [entry].concat(prev); });
    /* Remove from quoted if it was there */
    setQuotedList(function(prev) { return prev.filter(function(x) { return x.policyNumber !== d.policyNumber; }); });
  }

  function goHome() { setStep("drop"); setIntake(null); setQd(null); }

  if (step === "drop") return <DropPage onDone={function(d) { setIntake(d); setStep("quote"); }} boundList={boundList} quotedList={quotedList} bindQuoted={bindQuoted} contracts={contracts} setContracts={setContracts} />;
  if (step === "quote") return <QuotePage intake={intake} onDone={function(d) { setQd(d); saveQuoted(d); setStep("drop"); }} goHome={goHome} />;
  if (step === "bound") return <BoundPage data={qd} onNew={goHome} />;
  return null;
}

/* ── HEADER ── */
function Header({ title, subtitle, goHome }) {
  return (
    <div style={{ background: "linear-gradient(135deg," + NAVY + ",#2A3F6E)", padding: "26px 24px 22px" }}>
      <div style={{ maxWidth: 660, margin: "0 auto" }}>
        <div onClick={goHome} style={{ display: "flex", alignItems: "center", gap: 10, marginBottom: 8, cursor: goHome ? "pointer" : "default" }}>
          <SLD size={20} />
          <span style={{ color: "rgba(255,255,255,.5)", fontSize: 11, fontWeight: 700, letterSpacing: ".08em", textTransform: "uppercase" }}>Chutter Underwriting Services</span>
          {goHome && <span style={{ color: "rgba(255,255,255,.3)", fontSize: 11, marginLeft: "auto" }}>{"\u2190"} Home</span>}
        </div>
        <h1 style={{ color: "white", fontSize: 22, fontWeight: 700, margin: "0 0 3px" }}>{title}</h1>
        {subtitle && <p style={{ color: "rgba(255,255,255,.5)", fontSize: 13, margin: 0 }}>{subtitle}</p>}
      </div>
    </div>
  );
}


/* ── DROP PAGE ── */
function DropPage({ onDone, boundList, quotedList, bindQuoted, contracts, setContracts }) {
  const [wf, setWf] = useState(null);
  const [cf, setCf] = useState(null);
  const [wd, setWd] = useState(null);
  const [cd, setCd] = useState(null);
  const [uw, setUw] = useState("");
  const [ct, setCt] = useState("");
  const [drag, setDrag] = useState(null);
  const [dpTab, setDpTab] = useState("new");
  const wr = useRef(null);
  const cr = useRef(null);

  const handleFile = useCallback(function(e, type) {
    e.preventDefault();
    setDrag(null);
    const f = (e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0]) || (e.target && e.target.files && e.target.files[0]);
    if (!f) return;
    if (type === "w") setWf(f); else setCf(f);
    const reader = new FileReader();
    reader.onload = function(ev) {
      try {
        const buf = ev.target.result;
        if (type === "w") setWd(parseWorkup(buf));
        else setCd(parseCond(buf));
      } catch (err) { console.error("Parse:", err); }
    };
    reader.readAsArrayBuffer(f);
  }, []);

  const ok = wf && cf && uw && ct;

  function dropStyle(over, has) {
    return {
      border: "2px dashed " + (over ? GREEN : has ? GD : BDR), borderRadius: 12, padding: "28px 20px",
      textAlign: "center", cursor: "pointer", transition: "all .3s",
      background: over ? "#F0FAF3" : has ? "#F6FBF8" : CBG, minHeight: 110,
      display: "flex", flexDirection: "column", alignItems: "center", justifyContent: "center", gap: 6,
    };
  }

  return (
    <div style={{ minHeight: "100vh", background: WBG, fontFamily: "'DM Sans',sans-serif" }}>
      <Fade>
        <div style={{ background: "linear-gradient(135deg," + NAVY + ",#2A3F6E)", padding: "30px 24px 26px" }}>
          <div style={{ maxWidth: 640, margin: "0 auto" }}>
            <div style={{ display: "flex", alignItems: "center", gap: 10, marginBottom: 10 }}>
              <SLD size={22} />
              <span style={{ color: "rgba(255,255,255,.5)", fontSize: 11, fontWeight: 700, letterSpacing: ".08em", textTransform: "uppercase" }}>Chutter Underwriting Services</span>
            </div>
            <h1 style={{ color: "white", fontSize: 24, fontWeight: 800, margin: "0 0 4px", fontFamily: "'Playfair Display',serif" }}>Renewal Express</h1>
            <p style={{ color: "rgba(255,255,255,.5)", fontSize: 13, margin: 0 }}>Upload workup & conditions to generate a broker quote PDF</p>
          </div>
        </div>
      </Fade>
      <div style={{ maxWidth: 640, margin: "0 auto", padding: "24px 20px 60px" }}>
        <Fade delay={80}>
          <div style={{ display: "flex", gap: 5, marginBottom: 20, background: "#EBE8E2", borderRadius: 10, padding: 4 }}>
            <button onClick={function() { setDpTab("new"); }} style={{ flex: 1, padding: "10px 14px", borderRadius: 8, border: "none", fontSize: 13, fontWeight: 600, cursor: "pointer", fontFamily: "'DM Sans',sans-serif", background: dpTab === "new" ? "#fff" : "transparent", color: dpTab === "new" ? T1 : TM }}>
              <span style={{ marginRight: 6 }}>+</span>New Quote
            </button>
            <button onClick={function() { setDpTab("quoted"); }} style={{ flex: 1, padding: "10px 14px", borderRadius: 8, border: "none", fontSize: 13, fontWeight: 600, cursor: "pointer", fontFamily: "'DM Sans',sans-serif", background: dpTab === "quoted" ? "#fff" : "transparent", color: dpTab === "quoted" ? NAVY : TM, position: "relative" }}>
              Quoted{quotedList.length > 0 && <span style={{ display: "inline-block", marginLeft: 6, background: NAVY, color: "#fff", borderRadius: 10, fontSize: 10, fontWeight: 700, padding: "1px 6px", minWidth: 18, textAlign: "center" }}>{quotedList.length}</span>}
            </button>
            <button onClick={function() { setDpTab("log"); }} style={{ flex: 1, padding: "10px 14px", borderRadius: 8, border: "none", fontSize: 13, fontWeight: 600, cursor: "pointer", fontFamily: "'DM Sans',sans-serif", background: dpTab === "log" ? "#fff" : "transparent", color: dpTab === "log" ? T1 : TM }}>
              Bound
            </button>
            <button onClick={function() { setDpTab("contracts"); }} style={{ flex: 1, padding: "10px 14px", borderRadius: 8, border: "none", fontSize: 13, fontWeight: 600, cursor: "pointer", fontFamily: "'DM Sans',sans-serif", background: dpTab === "contracts" ? "#fff" : "transparent", color: dpTab === "contracts" ? T1 : TM }}>
              Contracts
            </button>
          </div>
        </Fade>

        {dpTab === "quoted" ? <QuotedLog quotedList={quotedList} bindQuoted={bindQuoted} /> : dpTab === "log" ? <BoundLog boundList={boundList} /> : dpTab === "contracts" ? <ContractsManager contracts={contracts} setContracts={setContracts} /> : (<>
        <Fade delay={100}>
          <div style={{ marginBottom: 18 }}>
            <label style={{ fontSize: 12, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", display: "block", marginBottom: 8 }}>Upload Files</label>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 14 }}>
              <div onDragOver={function(e) { e.preventDefault(); setDrag("w"); }} onDragLeave={function() { setDrag(null); }} onDrop={function(e) { handleFile(e, "w"); }} onClick={function() { wr.current && wr.current.click(); }} style={dropStyle(drag === "w", !!wf)}>
                <input ref={wr} type="file" accept=".xls,.xlsx" style={{ display: "none" }} onChange={function(e) { handleFile(e, "w"); }} />
                {wf ? (<><FI size={24} /><span style={{ fontSize: 13, fontWeight: 600, color: GD }}>{wf.name}</span><span style={{ fontSize: 11, color: TM }}>Uploaded</span></>) : (<><UPI /><span style={{ fontSize: 13, fontWeight: 600, color: T1 }}>Renewal Work Up</span><span style={{ fontSize: 11, color: TM }}>Drop .xls/.xlsx</span></>)}
              </div>
              <div onDragOver={function(e) { e.preventDefault(); setDrag("c"); }} onDragLeave={function() { setDrag(null); }} onDrop={function(e) { handleFile(e, "c"); }} onClick={function() { cr.current && cr.current.click(); }} style={dropStyle(drag === "c", !!cf)}>
                <input ref={cr} type="file" accept=".xls,.xlsx" style={{ display: "none" }} onChange={function(e) { handleFile(e, "c"); }} />
                {cf ? (<><FI size={24} /><span style={{ fontSize: 13, fontWeight: 600, color: GD }}>{cf.name}</span><span style={{ fontSize: 11, color: TM }}>Uploaded</span></>) : (<><UPI /><span style={{ fontSize: 13, fontWeight: 600, color: T1 }}>Conditions Summary</span><span style={{ fontSize: 11, color: TM }}>Drop .xls/.xlsx</span></>)}
              </div>
            </div>
          </div>
        </Fade>
        <Fade delay={180}>
          <div style={{ marginBottom: 14 }}>
            <label style={{ fontSize: 12, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", display: "block", marginBottom: 6 }}>Quoting Underwriter</label>
            <select value={uw} onChange={function(e) { setUw(e.target.value); }} style={{ width: "100%", padding: "11px 14px", borderRadius: 8, border: "1.5px solid " + (uw ? GREEN : BDR), fontSize: 14, fontFamily: "'DM Sans',sans-serif", fontWeight: 500, color: uw ? T1 : TM, background: CBG, cursor: "pointer" }}>
              <option value="">Select underwriter...</option>
              {UWS.map(function(u) { return <option key={u.id} value={u.name}>{u.name} {"\u2014"} {u.email}</option>; })}
            </select>
          </div>
        </Fade>
        <Fade delay={220}>
          <div style={{ marginBottom: 24 }}>
            <label style={{ fontSize: 12, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", display: "block", marginBottom: 6 }}>Contract</label>
            <div style={{ display: "flex", gap: 12 }}>
              {contracts.map(function(c) {
                return (
                  <button key={c.name} onClick={function() { setCt(c.name); }} style={{ flex: 1, padding: "13px 16px", borderRadius: 10, border: "1.5px solid " + (ct === c.name ? GREEN : BDR), background: ct === c.name ? "#F0FAF3" : CBG, cursor: "pointer" }}>
                    <div style={{ fontSize: 15, fontWeight: 700, color: ct === c.name ? GD : T1, fontFamily: "'DM Sans',sans-serif" }}>{c.name}</div>
                    <div style={{ fontSize: 11, color: TM, marginTop: 2 }}>UMR: {c.umr || "TBD"}</div>
                  </button>
                );
              })}
            </div>
          </div>
        </Fade>
        <Fade delay={280}>
          <button disabled={!ok} onClick={function() { onDone({ wd: wd, cd: cd, uw: UWS.find(function(u) { return u.name === uw; }), ct: contracts.find(function(c) { return c.name === ct; }) }); }} style={{ width: "100%", padding: "14px", borderRadius: 10, fontSize: 15, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: ok ? "pointer" : "not-allowed", border: "none", background: ok ? "linear-gradient(135deg," + GREEN + "," + GD + ")" : "#D0CEC8", color: "white", display: "flex", alignItems: "center", justifyContent: "center", gap: 10, opacity: ok ? 1 : 0.6 }}>
            Generate Express Quote
          </button>
          {!ok && <p style={{ textAlign: "center", fontSize: 12, color: TM, marginTop: 8 }}>Upload both files, select underwriter & contract</p>}
        </Fade>
        </>)}
      </div>
    </div>
  );
}


/* ── CONTRACTS MANAGER ── */
function ContractsManager({ contracts, setContracts }) {
  const [editing, setEditing] = useState(null);
  const [adding, setAdding] = useState(false);
  const [nm, setNm] = useState("");
  const [umr, setUmr] = useState("");
  const [agr, setAgr] = useState("");
  const [trm, setTrm] = useState("");

  function save() {
    if (!nm.trim()) return;
    var entry = { name: nm.trim(), umr: umr.trim() || "TBD", agreement: agr.trim() || "TBD", term: trm.trim() };
    if (editing !== null) {
      setContracts(function(prev) { var n = prev.slice(); n[editing] = entry; return n; });
      setEditing(null);
    } else {
      setContracts(function(prev) { return prev.concat([entry]); });
    }
    setAdding(false); setNm(""); setUmr(""); setAgr(""); setTrm("");
  }

  function startEdit(i) {
    var c = contracts[i];
    setNm(c.name); setUmr(c.umr || ""); setAgr(c.agreement || ""); setTrm(c.term || "");
    setEditing(i); setAdding(true);
  }

  function remove(i) {
    setContracts(function(prev) { return prev.filter(function(_, idx) { return idx !== i; }); });
    if (editing === i) { setEditing(null); setAdding(false); setNm(""); setUmr(""); setAgr(""); setTrm(""); }
  }

  var inp = { width: "100%", border: "none", borderBottom: "1.5px solid " + BDR, padding: "10px 0", fontSize: 14, fontWeight: 500, color: T1, fontFamily: "'DM Sans',sans-serif", outline: "none", background: "transparent" };

  return React.createElement("div", null,
    contracts.map(function(c, i) {
      return React.createElement("div", { key: i, style: { background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "14px 18px", marginBottom: 10 } },
        React.createElement("div", { style: { display: "flex", justifyContent: "space-between", alignItems: "center" } },
          React.createElement("div", null,
            React.createElement("div", { style: { fontSize: 15, fontWeight: 700, color: T1 } }, c.name),
            React.createElement("div", { style: { fontSize: 12, color: TM, marginTop: 2 } },
              "Agreement: " + (c.agreement || "TBD") + (c.term ? " \u2022 Term: " + c.term : "")
            )
          ),
          React.createElement("div", { style: { display: "flex", gap: 8 } },
            React.createElement("button", { onClick: function() { startEdit(i); }, style: { background: "none", border: "none", cursor: "pointer", fontSize: 12, fontWeight: 600, color: NAVY, fontFamily: "'DM Sans',sans-serif" } }, "Edit"),
            React.createElement("button", { onClick: function() { remove(i); }, style: { background: "none", border: "none", cursor: "pointer", fontSize: 12, fontWeight: 600, color: "#C0392B", fontFamily: "'DM Sans',sans-serif" } }, "Remove")
          )
        )
      );
    }),

    adding ? React.createElement("div", { style: { background: CBG, border: "1.5px solid " + GREEN, borderRadius: 10, padding: "18px 20px", marginBottom: 10 } },
      React.createElement("div", { style: { fontSize: 13, fontWeight: 700, color: T1, marginBottom: 14 } }, editing !== null ? "Edit Contract" : "Add Contract"),
      React.createElement("div", { style: { marginBottom: 12 } },
        React.createElement("label", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase" } }, "Contract Name"),
        React.createElement("input", { value: nm, onChange: function(e) { setNm(e.target.value); }, placeholder: "e.g. Sompo, Atrium", style: inp })
      ),
      React.createElement("div", { style: { marginBottom: 12 } },
        React.createElement("label", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase" } }, "Agreement / Contract Number"),
        React.createElement("input", { value: agr, onChange: function(e) { setAgr(e.target.value); }, placeholder: "e.g. BA2504108", style: inp })
      ),
      React.createElement("div", { style: { marginBottom: 12 } },
        React.createElement("label", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase" } }, "UMR"),
        React.createElement("input", { value: umr, onChange: function(e) { setUmr(e.target.value); }, placeholder: "e.g. B0999CUS250001", style: inp })
      ),
      React.createElement("div", { style: { marginBottom: 16 } },
        React.createElement("label", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase" } }, "Term"),
        React.createElement("input", { value: trm, onChange: function(e) { setTrm(e.target.value); }, placeholder: "e.g. Jan 1, 2025 - Jan 1, 2026", style: inp })
      ),
      React.createElement("div", { style: { display: "flex", gap: 10 } },
        React.createElement("button", { onClick: save, disabled: !nm.trim(), style: { flex: 1, padding: 12, borderRadius: 10, border: "none", fontSize: 14, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: nm.trim() ? "pointer" : "not-allowed", background: nm.trim() ? "linear-gradient(135deg," + GREEN + "," + GD + ")" : "#D0CEC8", color: "white" } }, editing !== null ? "Update" : "Add Contract"),
        React.createElement("button", { onClick: function() { setAdding(false); setEditing(null); setNm(""); setUmr(""); setAgr(""); setTrm(""); }, style: { padding: "12px 20px", borderRadius: 10, border: "1.5px solid " + BDR, fontSize: 14, fontWeight: 600, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", background: CBG, color: T2 } }, "Cancel")
      )
    ) : React.createElement("button", { onClick: function() { setAdding(true); }, style: { width: "100%", padding: 14, borderRadius: 10, border: "1.5px dashed " + BDR, fontSize: 14, fontWeight: 600, cursor: "pointer", fontFamily: "'DM Sans',sans-serif", background: "transparent", color: GREEN, display: "flex", alignItems: "center", justifyContent: "center", gap: 8, marginTop: 6 } },
      React.createElement("svg", { width: 16, height: 16, viewBox: "0 0 24 24", fill: "none", stroke: GREEN, strokeWidth: 2 },
        React.createElement("line", { x1: 12, y1: 5, x2: 12, y2: 19 }),
        React.createElement("line", { x1: 5, y1: 12, x2: 19, y2: 12 })
      ),
      "Add New Contract"
    )
  );
}


/* ── PDF TEXT EXTRACTOR (lightweight, no deps) ── */
function extractPDFText(buf) {
  var u8 = new Uint8Array(buf);
  var raw = "";
  for (var i = 0; i < u8.length; i++) raw += String.fromCharCode(u8[i]);
  var texts = [];

  /* Find each stream and try to decompress if FlateDecode */
  var streamRe = /stream\r?\n/g;
  var match;
  while ((match = streamRe.exec(raw)) !== null) {
    var streamStart = match.index + match[0].length;
    var endIdx = raw.indexOf("endstream", streamStart);
    if (endIdx < 0) continue;
    var chunk = raw.substring(streamStart, endIdx);

    /* Check if FlateDecode */
    var dictStart = raw.lastIndexOf("<<", match.index);
    var dictChunk = raw.substring(Math.max(0, dictStart), match.index);
    var isFlate = dictChunk.indexOf("FlateDecode") !== -1;

    var textContent = chunk;
    if (isFlate) {
      try {
        var compressed = new Uint8Array(chunk.length);
        for (var j = 0; j < chunk.length; j++) compressed[j] = chunk.charCodeAt(j);
        var decompressed = pako_inflate(compressed);
        textContent = "";
        for (var k = 0; k < decompressed.length; k++) textContent += String.fromCharCode(decompressed[k]);
      } catch(e) {
        textContent = chunk; /* fallback to raw */
      }
    }

    /* Extract text from TJ/Tj operators: [(text)-kern(more)] TJ or (text) Tj */
    var tjRe = /\(([^)]*)\)/g;
    var m;
    while ((m = tjRe.exec(textContent)) !== null) {
      if (m[1].length > 0) texts.push(m[1]);
    }
  }
  return texts.join(" ");
}

function parsePolicyPDF(buf) {
  var text = extractPDFText(buf);
  var result = { policyTerm: "", agreementNo: "", umr: "", policyNo: "", insuredName: "", premium: "", dateIssued: "" };
  // Agreement No
  var agrM = text.match(/Agreement\s*No\.?\s*:?\s*(BA\d{5,})/i);
  if (agrM) result.agreementNo = agrM[1];
  // UMR
  var umrM = text.match(/UMR\s*(?:No\.?)?\s*:?\s*(B\d{3,}[A-Z0-9]+)/i);
  if (umrM) result.umr = umrM[1];
  // Policy No
  var polM = text.match(/Policy\s*No\.?\s*:?\s*([A-Z]{3,}[A-Z0-9]+\d+)/i);
  if (polM) result.policyNo = polM[1];
  // Premium
  var premM = text.match(/Premium\s*\$?\s*([\d,]+)/i);
  if (premM) result.premium = premM[1].replace(/,/g, "");
  // Date Issued
  var diM = text.match(/Date\s*Issued:?\s*([A-Z][A-Z]+\s+\d{1,2},?\s+\d{4})/i);
  if (diM) result.dateIssued = diM[1].replace(",", "");
  // Policy Period - look for date patterns near "Policy Period" or "Effective"
  var termM = text.match(/(?:Effective\s*(?:from)?|Policy\s*Period[^)]*?)\s*:?\s*([A-Z][a-z]+\s+\d{1,2},?\s+\d{4})\s*(?:to|[-\u2013])\s*([A-Z][a-z]+\s+\d{1,2},?\s+\d{4})/i);
  if (termM) result.policyTerm = termM[1] + " to " + termM[2];
  // Also try purely numeric date patterns like 04/01/2025
  if (!result.policyTerm) {
    var numTermM = text.match(/(?:Effective|Policy\s*Period)[^0-9]*(\d{1,2}[\/\-]\d{1,2}[\/\-]\d{4})\s*(?:to|[-\u2013])\s*(\d{1,2}[\/\-]\d{1,2}[\/\-]\d{4})/i);
    if (numTermM) result.policyTerm = numTermM[1] + " to " + numTermM[2];
  }
  // Named Insured - text right after "Named Insured"
  var niM = text.match(/Named\s*Insured[^A-Z]*([A-Z][A-Z0-9 \/&.,]+(?:INC|LTD|CORP|LLC|CO)?\.?)/i);
  if (niM) result.insuredName = niM[1].trim();
  return result;
}


/* ── QUOTED LOG ── */
function QuotedLog({ quotedList, bindQuoted }) {
  var sorted = (quotedList || []).slice().sort(function(a, b) {
    return (b.quotedDate || "").localeCompare(a.quotedDate || "");
  });

  if (sorted.length === 0) {
    return (
      <Fade>
        <div style={{ textAlign: "center", padding: "60px 20px" }}>
          <svg width="48" height="48" viewBox="0 0 48 48" fill="none" style={{ margin: "0 auto 16px", display: "block", opacity: 0.3 }}>
            <rect x="8" y="6" width="32" height="36" rx="4" stroke={TM} strokeWidth="2" fill="none"/>
            <path d="M16 18h16M16 24h12M16 30h8" stroke={TM} strokeWidth="2" strokeLinecap="round"/>
          </svg>
          <div style={{ fontSize: 16, fontWeight: 700, color: T1, marginBottom: 6 }}>No quoted policies</div>
          <div style={{ fontSize: 13, color: TM }}>Policies will appear here after you download the Quote & SOF</div>
        </div>
      </Fade>
    );
  }

  return (
    <Fade>
      <div style={{ fontSize: 12, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", marginBottom: 12 }}>Awaiting Broker Response ({sorted.length})</div>
      {sorted.map(function(e) {
        var qd = e.quotedDate ? new Date(e.quotedDate).toLocaleDateString("en-US", { month: "short", day: "numeric" }) : "";
        var prem = Number(e.premium) || 0;
        return (
          <div key={e._key} style={{ background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "14px 18px", marginBottom: 10 }}>
            <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 8 }}>
              <div>
                <div style={{ fontSize: 15, fontWeight: 700, color: T1 }}>{e.insuredName}</div>
                <div style={{ fontSize: 12, color: TM }}>{e.policyNumber} &middot; {e.limit} = ${prem.toLocaleString()} &middot; Quoted {qd}</div>
              </div>
              <div style={{ padding: "3px 10px", borderRadius: 12, background: NAVY + "15", fontSize: 11, fontWeight: 700, color: NAVY }}>Quoted</div>
            </div>
            <div style={{ display: "flex", gap: 8 }}>
              <button onClick={function() { bindQuoted(e._key); }} style={{ flex: 1, padding: "10px", borderRadius: 8, fontSize: 13, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", border: "none", background: "linear-gradient(135deg," + GREEN + "," + GD + ")", color: "white", display: "flex", alignItems: "center", justifyContent: "center", gap: 6 }}>
                <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="white" strokeWidth="3" strokeLinecap="round" strokeLinejoin="round"><path d="M5 13l4 4L19 7"/></svg>
                Bind
              </button>
              <button onClick={function() { dlBrokerSOF(e); }} style={{ padding: "10px 14px", borderRadius: 8, fontSize: 13, fontWeight: 600, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", border: "1.5px solid " + BDR, background: "transparent", color: T2, display: "flex", alignItems: "center", gap: 6 }}>
                <PDFI />Re-download
              </button>
            </div>
          </div>
        );
      })}
    </Fade>
  );
}


/* ── BOUND LOG ── */
function BoundLog({ boundList }) {
  const [entries, setEntries] = useState(boundList || []);
  const [expanded, setExpanded] = useState(null);
  const [viewTab, setViewTab] = useState("summary");
  const [policyDocs, setPolicyDocs] = useState({});
  const [pdfDrag, setPdfDrag] = useState(false);
  const pdfRef = useRef(null);

  useEffect(function() {
    setEntries(boundList || []);
  }, [boundList]);

  function handleDocDrop(e, entryKey) {
    e.preventDefault();
    setPdfDrag(false);
    var f = (e.dataTransfer && e.dataTransfer.files && e.dataTransfer.files[0]) || (e.target && e.target.files && e.target.files[0]);
    if (!f) return;
    var ext = f.name.toLowerCase();
    if (!ext.endsWith(".docx") && !ext.endsWith(".doc")) return;
    var reader = new FileReader();
    reader.onload = async function(ev) {
      try {
        var rawBytes = ev.target.result;
        var zip = await JSZip.loadAsync(rawBytes);
        var docFile = zip.file("word/document.xml");
        if (!docFile) { console.error("No word/document.xml in docx"); return; }
        var xmlText = await docFile.async("string");
        var plain = xmlText.replace(/<[^>]+>/g, " ").replace(/\s+/g, " ");

        var parsed = { policyTerm: "", agreementNo: "", umr: "", policyNo: "", premium: "" };
        var agrM = plain.match(/Agreement\s*No\.?\s*:?\s*(BA\d{5,})/i);
        if (agrM) parsed.agreementNo = agrM[1];
        var umrM = plain.match(/UMR\s*(?:No\.?)?\s*:?\s*(B\d{3,}[A-Z0-9]+)/i);
        if (umrM) parsed.umr = umrM[1];
        var polM = plain.match(/Policy\s*No\.?\s*:?\s*([A-Z]{3,}[A-Z0-9]+\d+)/i);
        if (polM) parsed.policyNo = polM[1];
        var premM = plain.match(/Premium\s*\$?\s*([\d,]+)/i);
        if (premM) parsed.premium = premM[1].replace(/,/g, "");
        var termM = plain.match(/(?:Effective\s*(?:from)?|Policy\s*Period)[^A-Z]*([A-Z][A-Z]+\s+\d{1,2},?\s+\d{4})\s*(?:to|[-\u2013])\s*([A-Z][A-Z]+\s+\d{1,2},?\s+\d{4})/i);
        if (termM) parsed.policyTerm = termM[1] + " to " + termM[2];

        setPolicyDocs(function(prev) {
          var n = Object.assign({}, prev);
          n[entryKey] = { fileName: f.name, parsed: parsed, rawBytes: rawBytes };
          return n;
        });
        if (parsed.agreementNo || parsed.umr || parsed.policyTerm) {
          setEntries(function(prev) {
            return prev.map(function(entry) {
              if (entry._key === entryKey) {
                var updated = Object.assign({}, entry);
                if (parsed.agreementNo) updated._expiringAgreement = parsed.agreementNo;
                if (parsed.umr) updated._expiringUMR = parsed.umr;
                if (parsed.policyTerm) updated._expiringTerm = parsed.policyTerm;
                if (parsed.policyNo) updated._expiringPolicyNo = parsed.policyNo;
                if (parsed.premium) updated._expiringParsedPremium = parsed.premium;
                return updated;
              }
              return entry;
            });
          });
        }
      } catch(err) { console.error("DOCX parse error:", err); }
    };
    reader.readAsArrayBuffer(f);
  }

  async function generateRenewalDoc(d) {
    var doc = policyDocs[d._key];
    if (!doc || !doc.rawBytes) return;
    var parsed = doc.parsed;
    var prem = Number(d.premium) || 0;
    /* NEW values come from the contract (renewal), not the workup (expiring) */
    var newAgr = (d.contract ? d.contract.agreement : "") || "";
    var newUmr = (d.contract ? d.contract.umr : "") || "";
    /* OLD values come from what was parsed out of the expiring policy docx */
    var oldAgr = parsed.agreementNo || "";
    var oldUmr = parsed.umr || "";
    var oldPrem = Number(parsed.premium) || 0;

    var renewStart = d.renewalDate ? new Date(d.renewalDate + "T12:00:00") : null;
    var renewEnd = d.expiryDate ? new Date(d.expiryDate + "T12:00:00") : null;
    var mnths = ["JANUARY","FEBRUARY","MARCH","APRIL","MAY","JUNE","JULY","AUGUST","SEPTEMBER","OCTOBER","NOVEMBER","DECEMBER"];
    var fmtD = function(dt) {
      if (!dt) return "";
      return mnths[dt.getMonth()] + " " + dt.getDate() + ", " + dt.getFullYear();
    };

    var zip = await JSZip.loadAsync(doc.rawBytes);
    var docFile = zip.file("word/document.xml");
    if (!docFile) { console.error("No word/document.xml"); return; }
    var xml = await docFile.async("string");

    /* --- Replacements --- */

    /* 1. Agreement No */
    if (oldAgr && newAgr && newAgr !== "TBD" && oldAgr !== newAgr) {
      xml = xml.split(oldAgr).join(newAgr);
    }

    /* 2. UMR - replace entire old UMR with new UMR */
    if (oldUmr && newUmr && newUmr !== "TBD" && oldUmr !== newUmr) {
      var oldUmrInXml = oldAgr && newAgr && newAgr !== "TBD" ? oldUmr.replace(oldAgr, newAgr) : oldUmr;
      xml = xml.split(oldUmrInXml).join(newUmr);
    }

    /* 3. Policy Period dates - handle two XML patterns:
       Full:  <w:t>APRIL 2, 2025</w:t>
       Split: <w:t>APRIL</w:t>...<w:t> 2, 2025</w:t>
       Use placeholders to avoid cascading replacements */
    if (parsed.policyTerm && renewStart && renewEnd) {
      var tp = parsed.policyTerm.split(/\s+to\s+/i);
      if (tp.length === 2) {
        var oldStart = tp[0].trim();
        var oldEnd = tp[1].trim();
        var newStart = fmtD(renewStart);
        var newEnd = fmtD(renewEnd);
        /* Parse out month, day, year from old dates */
        var startParts = oldStart.match(/^(\w+)\s+(\d+),?\s+(\d{4})$/);
        var endParts = oldEnd.match(/^(\w+)\s+(\d+),?\s+(\d{4})$/);
        var newStartParts = newStart.match(/^(\w+)\s+(\d+),?\s+(\d{4})$/);
        var newEndParts = newEnd.match(/^(\w+)\s+(\d+),?\s+(\d{4})$/);
        if (startParts && endParts && newStartParts && newEndParts) {
          /* Phase 1: Replace all old dates with placeholders */
          /* Full tag: <w:t>APRIL 2, 2025</w:t> */
          xml = xml.split("<w:t>" + oldStart + "</w:t>").join("<w:t>\x01STARTDATE\x01</w:t>");
          xml = xml.split("<w:t>" + oldEnd + "</w:t>").join("<w:t>\x01ENDDATE\x01</w:t>");
          /* Split tag: <w:t> 2, 2025</w:t> (the " day, year" part) */
          var oldStartDayYear = " " + startParts[2] + ", " + startParts[3];
          var oldEndDayYear = " " + endParts[2] + ", " + endParts[3];
          var newStartDayYear = " " + newStartParts[2] + ", " + newStartParts[3];
          var newEndDayYear = " " + newEndParts[2] + ", " + newEndParts[3];
          /* Only replace day-year portions that follow the month in a split tag */
          xml = xml.split(oldStartDayYear + "</w:t>").join("\x01STARTDY\x01</w:t>");
          xml = xml.split(oldEndDayYear + "</w:t>").join("\x01ENDDY\x01</w:t>");
          /* Also replace month if it changed */
          if (startParts[1] !== newStartParts[1]) {
            xml = xml.split("<w:t>" + startParts[1] + "</w:t>").join("<w:t>" + newStartParts[1] + "</w:t>");
          }
          if (endParts[1] !== newEndParts[1]) {
            xml = xml.split("<w:t>" + endParts[1] + "</w:t>").join("<w:t>" + newEndParts[1] + "</w:t>");
          }
          /* Phase 2: Replace placeholders with new values */
          xml = xml.split("\x01STARTDATE\x01").join(newStart);
          xml = xml.split("\x01ENDDATE\x01").join(newEnd);
          xml = xml.split("\x01STARTDY\x01").join(newStartDayYear);
          xml = xml.split("\x01ENDDY\x01").join(newEndDayYear);
        }
      }
    }

    /* 4. Premium - replace only within <w:t> tags */
    var replaceInTags = function(xmlStr, oldVal, newVal) {
      var oldStr = String(oldVal);
      var newStr = String(newVal);
      return xmlStr.replace(new RegExp("(<w:t[^>]*>)([^<]*)" , "g"), function(m, tag, text) {
        return tag + text.split(oldStr).join(newStr);
      });
    };
    if (oldPrem && prem && oldPrem !== prem) {
      var oldPremFmt = oldPrem.toLocaleString("en-US");
      var newPremFmt = prem.toLocaleString("en-US");
      xml = replaceInTags(xml, oldPremFmt, newPremFmt);
    }

    /* 5. MRP and cancel - replace "$ NUMBER" runs with percentage text.
       MRP structure:    <w:t>$</w:t></w:r><w:r ...><w:rPr>...</w:rPr><w:t>1,438</w:t>
       Cancel structure: <w:t>Except $</w:t></w:r><w:r ...><w:rPr>...</w:rPr><w:t>719</w:t> */
    if (oldPrem) {
      var oldMrp = Math.round(oldPrem * 0.5);
      var oldCancel = Math.round(oldPrem * 0.25);
      var mrpStr = oldMrp.toLocaleString("en-US");
      var cancelStr = oldCancel.toLocaleString("en-US");
      /* Match: <w:t>$</w:t> followed by a new run then <w:t>NUMBER</w:t> 
         Replace entire sequence with single run containing percentage text */
      var mrpRe = new RegExp(
        "<w:t>\\$</w:t></w:r><w:r[^>]*><w:rPr>[\\s\\S]{0,200}?</w:rPr><w:t>" +
        mrpStr.replace(/,/g, ",") + "</w:t>", "g"
      );
      xml = xml.replace(mrpRe, "<w:t>50% of Premium</w:t>");
      /* Cancel: <w:t>Except $</w:t> ... <w:t>NUMBER</w:t> */
      var cancelRe = new RegExp(
        "<w:t>Except \\$</w:t></w:r><w:r[^>]*><w:rPr>[\\s\\S]{0,200}?</w:rPr><w:t>" +
        cancelStr.replace(/,/g, ",") + "</w:t>", "g"
      );
      xml = xml.replace(cancelRe, "<w:t>Except 25% of Premium</w:t>");
    }

    /* 6. CUS office address update */
    xml = xml.split("401 \u2013 850 ").join("420 \u2013 321 Water Street ");
    xml = xml.split("Harbourside").join("");
    xml = xml.split(" Drive ").join(" ");
    xml = xml.split("North Vancouver, British Columbia").join("Vancouver, British Columbia");
    xml = xml.split("V7P 0A").join("V6B 1B");
    xml = xml.split("3  Canada").join("8  Canada");

    zip.file("word/document.xml", xml);
    var blob = await zip.generateAsync({ type: "blob", mimeType: "application/vnd.openxmlformats-officedocument.wordprocessingml.document" });
    var url = URL.createObjectURL(blob);
    var a = document.createElement("a");
    a.href = url;
    a.download = (d.insuredName || "Renewal").replace(/[^a-zA-Z0-9 ]/g, "") + " - Renewal Policy.docx";
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
  }

  function fd(d) { return d ? new Date(d + "T12:00:00").toLocaleDateString("en-US", { year: "numeric", month: "short", day: "numeric" }) : ""; }
  function fds(d) { try { return new Date(d + "T12:00:00").toLocaleDateString("en-CA"); } catch(e) { return String(d); } }

  function Row(l, v, g) {
    return React.createElement("div", { style: { display: "flex", justifyContent: "space-between", padding: "7px 0", borderBottom: "1px solid " + BDR, fontSize: 13 } },
      React.createElement("span", { style: { color: T2 } }, l),
      React.createElement("span", { style: { color: g ? GD : T1, fontWeight: 600, textAlign: "right" } }, v)
    );
  }

  function dlPdf(title, rows, d) {
    var css = '@page{size:letter;margin:.6in}*{margin:0;padding:0;box-sizing:border-box}body{font-family:-apple-system,BlinkMacSystemFont,Segoe UI,Roboto,sans-serif;color:#1B2A4A;padding:30px}h1{font-size:18px;font-weight:800;margin-bottom:4px}h2{font-size:11px;font-weight:700;color:#8A9098;letter-spacing:.06em;text-transform:uppercase;border-bottom:2px solid #1B2A4A;padding-bottom:6px;margin:18px 0 10px}.sub{font-size:12px;color:#8A9098;margin-bottom:18px}.rw{display:flex;justify-content:space-between;padding:7px 0;border-bottom:1px solid #E2DFD8;font-size:13px}.rl{color:#5A6478}.rv{font-weight:600;text-align:right}.gn{color:#246E3E;font-weight:800}.hdr{background:linear-gradient(135deg,#1B2A4A,#2A3F6E);padding:20px 24px;color:white;margin:-30px -30px 24px;-webkit-print-color-adjust:exact;print-color-adjust:exact}.hdr h1{color:white}.hdr .sub{color:rgba(255,255,255,.5)}';
    var html = '<!DOCTYPE html><html><head><meta charset="utf-8"><title>' + title + ' - ' + d.insuredName + '</title><style>' + css + '</style></head><body>';
    html += '<div class="hdr"><div style="font-size:10px;font-weight:700;letter-spacing:.08em;text-transform:uppercase;color:rgba(255,255,255,.5);margin-bottom:6px">Chutter Underwriting Services</div><h1>' + title + '</h1><div class="sub">' + d.insuredName + ' — ' + d.policyNumber + '</div></div>';
    for (var i = 0; i < rows.length; i++) {
      if (rows[i].hd) { html += '<h2>' + rows[i].hd + '</h2>'; }
      else { html += '<div class="rw"><span class="rl">' + rows[i].l + '</span><span class="rv' + (rows[i].g ? ' gn' : '') + '">' + rows[i].v + '</span></div>'; }
    }
    html += '<scr'+'ipt>window.onload=function(){window.print()}<\/scr'+'ipt></body></html>';
    var blob = new Blob([html], { type: "text/html" });
    var url = URL.createObjectURL(blob);
    var a = document.createElement("a");
    a.href = url;
    a.download = (d.insuredName || "doc").replace(/[^a-zA-Z0-9 ]/g, "") + " - " + title + ".html";
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
    URL.revokeObjectURL(url);
  }

  function dlSheet(tab, d) {
    var prem = Number(d.premium) || 0;
    var fee = Number(d.policyFee) || 0;
    var commAmt = (prem * 0.15).toFixed(2);
    var netPrem = (prem - Number(commAmt)).toFixed(2);
    var totalDue = (Number(netPrem) + fee).toFixed(2);
    /* Broker due date: last day of the month following the effective date */
    var effD = new Date(d.renewalDate + "T12:00:00");
    var brokerDueD = new Date(effD.getFullYear(), effD.getMonth() + 2, 0, 12);
    var brokerDueDt = fds(brokerDueD.toISOString().split("T")[0]);
    var agr = d.agreementNo || (d.contract ? d.contract.agreement : "TBD") || "TBD";
    var ctn = d.contract ? d.contract.name : "";
    var rows = [];
    if (tab === "summary") {
      rows = [
        { hd: "Insured Details" },
        { l: "Named Insured", v: d.insuredName }, { l: "Policy Number", v: d.policyNumber },
        { l: "Province", v: d.province }, { l: "Operations", v: d.operations },
        { l: "IAO Code", v: d.iaoCode || "" },
        { l: "Employees", v: d.employees || "" }, { l: "Loss History", v: d.losses || "None" },
        { hd: "Coverage & Premium" },
        { l: "Effective", v: fd(d.renewalDate) }, { l: "Expiry", v: fd(d.expiryDate) },
        { l: "Limit", v: d.limit }, { l: "Deductible", v: d.deductible },
        { l: "Gross Revenue", v: "$" + Number(d.grossRevenue).toLocaleString() },
        { l: "Expiring Rate", v: d.avgRateCurrent ? "$" + Number(d.avgRateCurrent).toFixed(2) : "N/A" },
        { l: "Renewal Rate", v: d.avgRateCurrent ? "$" + (Number(d.avgRateCurrent) * 0.975).toFixed(2) + " (-2.5%)" : "N/A" },
        { l: "Renewal Premium", v: "$" + prem.toLocaleString(), g: true },
        { l: "Policy Fee", v: "$" + fee }, { l: "Commission", v: "15%" },
        { hd: "Conditions" }
      ];
      var conds = d.conditions || [];
      if (conds.length === 0) rows.push({ l: "Conditions", v: "As Existing" });
      else conds.forEach(function(c, i) { rows.push({ l: "Condition " + (i + 1), v: c }); });
      rows.push({ hd: "Broker" });
      rows.push({ l: "Brokerage", v: d.broker });
      rows.push({ l: "Attention", v: d.attention });
      rows.push({ l: "Email", v: d.brokerEmail || "" });
      dlPdf("Risk Summary", rows, d);
    } else if (tab === "broker") {
      rows = [
        { l: "To", v: d.broker }, { l: "Attn", v: d.attention },
        { l: "Insured", v: d.insuredName }, { l: "Policy", v: d.policyNumber },
        { hd: "Premium Breakdown" },
        { l: "Effective", v: fds(d.renewalDate) }, { l: "Expiry", v: fds(d.expiryDate) },
        { l: "Gross Premium", v: "$" + prem.toLocaleString() },
        { l: "Commission (15%)", v: "$" + commAmt }, { l: "Net Premium", v: "$" + netPrem },
        { l: "Policy Fee", v: "$" + fee },
        { l: "Net Amount Due", v: "$" + totalDue, g: true }, { l: "Premium Due Date", v: brokerDueDt }
      ];
      dlPdf("Broker Invoice", rows, d);
    } else {
      rows = [
        { l: "Insured", v: d.insuredName }, { l: "Policy", v: d.policyNumber },
        { hd: "Internal Details" },
        { l: "Mailing Address", v: d.mailingAddress || d.province || "" },
        { l: "SPA", v: d.spaCode || "" },
        { l: "IAO Code", v: d.iaoCode || "" },
        { l: "Revenue", v: "$" + Number(d.grossRevenue).toLocaleString() },
        { l: "Policy Limit", v: d.limit },
        { l: "Broker Email", v: d.brokerEmail || "" },
        { l: "Effective", v: fds(d.renewalDate) }, { l: "Expiry", v: fds(d.expiryDate) },
        { l: "Expiring Rate", v: d.avgRateCurrent ? "$" + Number(d.avgRateCurrent).toFixed(2) : "N/A" },
        { l: "New Rate", v: d.avgRateCurrent ? "$" + (Number(d.avgRateCurrent) * 0.975).toFixed(2) + " (-2.5%)" : "N/A" },
        { l: "Control #", v: d.controlNo || "" },
        { hd: "Financials" },
        { l: "Agreement No.", v: agr }, { l: "Contract", v: ctn },
        { l: "Gross Premium", v: "$" + prem.toLocaleString() },
        { l: "Commission (15%)", v: "$" + commAmt },
        { l: "Net Premium", v: "$" + netPrem },
        { l: "Policy Fee", v: "$" + fee },
        { l: "Net Amount Due", v: "$" + totalDue, g: true },
        { l: "Premium Due Date", v: brokerDueDt }
      ];
      dlPdf("Internal Invoice", rows, d);
    }
  }

  if (entries.length === 0) return (
    React.createElement("div", { style: { textAlign: "center", padding: "50px 20px" } },
      React.createElement("div", { style: { fontSize: 40, marginBottom: 12 } }, "\uD83D\uDCCB"),
      React.createElement("div", { style: { fontSize: 16, fontWeight: 700, color: T1, marginBottom: 6 } }, "No bound policies yet"),
      React.createElement("div", { style: { fontSize: 13, color: TM } }, "Policies will appear here after the broker authorizes to bind")
    )
  );

  if (expanded !== null) {
    var d = entries[expanded];
    var prem = Number(d.premium) || 0;
    var fee = Number(d.policyFee) || 0;
    var commAmt = (prem * 0.15).toFixed(2);
    var netPrem = (prem - Number(commAmt)).toFixed(2);
    var totalDue = (Number(netPrem) + fee).toFixed(2);
    var dueEffD = new Date(d.renewalDate + "T12:00:00");
    var dueD2 = new Date(dueEffD.getFullYear(), dueEffD.getMonth() + 2, 0, 12);
    var dueDate = fds(dueD2.toISOString().split("T")[0]);
    var agreementNo = d.agreementNo || (d.contract ? d.contract.agreement : "TBD") || "TBD";
    var contractName = d.contract ? d.contract.name : "";

    return React.createElement("div", null,
      React.createElement("button", { onClick: function() { setExpanded(null); setViewTab("summary"); }, style: { background: "none", border: "none", cursor: "pointer", fontSize: 13, fontWeight: 600, color: GREEN, marginBottom: 14, fontFamily: "'DM Sans',sans-serif", padding: 0, display: "flex", alignItems: "center", gap: 6 } }, "\u2190 Back to Log"),
      React.createElement("div", { style: { background: "linear-gradient(135deg," + GD + "," + GREEN + ")", borderRadius: 12, padding: "18px 22px", textAlign: "center", marginBottom: 16 } },
        React.createElement("div", { style: { color: "#fff", fontSize: 18, fontWeight: 800, fontFamily: "'Playfair Display',serif" } }, d.insuredName),
        React.createElement("div", { style: { color: "rgba(255,255,255,.6)", fontSize: 13, marginTop: 2 } }, d.limit + " = $" + prem.toLocaleString() + " | Bound " + new Date(d.boundDate).toLocaleDateString("en-US", { month: "short", day: "numeric", year: "numeric" }))
      ),

      /* ── EXPIRING POLICY DROP ZONE ── */
      React.createElement("div", {
        style: { marginBottom: 16 }
      },
        policyDocs[d._key]
          ? React.createElement("div", { style: { background: "#F0FAF3", border: "1.5px solid rgba(45,139,78,.25)", borderRadius: 10, padding: "16px 20px" } },
              React.createElement("div", { style: { display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 12 } },
                React.createElement("div", { style: { display: "flex", alignItems: "center", gap: 8 } },
                  React.createElement("svg", { width: 18, height: 18, viewBox: "0 0 18 18", fill: "none" },
                    React.createElement("rect", { x: 2, y: 1, width: 14, height: 16, rx: 2, stroke: GREEN, strokeWidth: 1.5, fill: "none" }),
                    React.createElement("path", { d: "M6 7h6M6 10h4", stroke: GREEN, strokeWidth: 1.2, strokeLinecap: "round" })
                  ),
                  React.createElement("div", null,
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 700, color: GD } }, "Expiring Policy Loaded"),
                    React.createElement("div", { style: { fontSize: 11, color: TM } }, policyDocs[d._key].fileName)
                  )
                ),
                React.createElement("button", {
                  onClick: function() {
                    setPolicyDocs(function(prev) { var n = Object.assign({}, prev); delete n[d._key]; return n; });
                    setEntries(function(prev) {
                      return prev.map(function(entry) {
                        if (entry._key === d._key) {
                          var updated = Object.assign({}, entry);
                          delete updated._expiringAgreement; delete updated._expiringUMR;
                          delete updated._expiringTerm; delete updated._expiringPolicyNo;
                          return updated;
                        }
                        return entry;
                      });
                    });
                  },
                  style: { background: "none", border: "none", cursor: "pointer", fontSize: 11, fontWeight: 600, color: T2, fontFamily: "'DM Sans',sans-serif" }
                }, "\u2715 Remove")
              ),
              React.createElement("div", { style: { display: "grid", gridTemplateColumns: "1fr 28px 1fr", gap: 8, alignItems: "start" } },
                /* Expiring column */
                React.createElement("div", { style: { background: "#fff", border: "1px solid " + BDR, borderRadius: 8, padding: "12px 14px" } },
                  React.createElement("div", { style: { fontSize: 10, fontWeight: 700, color: "#C0392B", textTransform: "uppercase", letterSpacing: ".06em", marginBottom: 8 } }, "Expiring Policy"),
                  d._expiringTerm && React.createElement("div", { style: { marginBottom: 6 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "Term"),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 600, color: T1 } }, d._expiringTerm)
                  ),
                  d._expiringAgreement && React.createElement("div", { style: { marginBottom: 6 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "Agreement No."),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 600, color: T1 } }, d._expiringAgreement)
                  ),
                  d._expiringUMR && React.createElement("div", { style: { marginBottom: 0 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "UMR"),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 600, color: T1, wordBreak: "break-all" } }, d._expiringUMR)
                  ),
                  d._expiringPolicyNo && React.createElement("div", { style: { marginTop: 6 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "Policy No."),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 600, color: T1 } }, d._expiringPolicyNo)
                  ),
                  d._expiringParsedPremium && React.createElement("div", { style: { marginTop: 6 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "Premium"),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 600, color: T1 } }, "$" + Number(d._expiringParsedPremium).toLocaleString())
                  )
                ),
                /* Arrow */
                React.createElement("div", { style: { display: "flex", alignItems: "center", justifyContent: "center", paddingTop: 30 } },
                  React.createElement("svg", { width: 22, height: 22, viewBox: "0 0 24 24", fill: "none" },
                    React.createElement("path", { d: "M5 12h14M13 6l6 6-6 6", stroke: GREEN, strokeWidth: 2, strokeLinecap: "round", strokeLinejoin: "round" })
                  )
                ),
                /* Renewal column */
                React.createElement("div", { style: { background: "#F0FAF3", border: "1.5px solid rgba(45,139,78,.25)", borderRadius: 8, padding: "12px 14px" } },
                  React.createElement("div", { style: { fontSize: 10, fontWeight: 700, color: GD, textTransform: "uppercase", letterSpacing: ".06em", marginBottom: 8 } }, "Renewal Policy"),
                  React.createElement("div", { style: { marginBottom: 6 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "Term"),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 700, color: GD } }, fd(d.renewalDate) + " to " + fd(d.expiryDate))
                  ),
                  React.createElement("div", { style: { marginBottom: 6 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "Agreement No."),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 700, color: GD } }, agreementNo)
                  ),
                  React.createElement("div", { style: { marginBottom: 0 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "UMR"),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 700, color: GD, wordBreak: "break-all" } }, (d.contract && d.contract.umr) || "TBD")
                  ),
                  React.createElement("div", { style: { marginTop: 6 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "Policy No."),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 700, color: GD } }, d.policyNumber)
                  ),
                  React.createElement("div", { style: { marginTop: 6 } },
                    React.createElement("div", { style: { fontSize: 10, color: TM, fontWeight: 600 } }, "Premium"),
                    React.createElement("div", { style: { fontSize: 12, fontWeight: 800, color: GD } }, "$" + prem.toLocaleString())
                  )
                )
              ),
              /* Download Renewal Policy button */
              React.createElement("button", {
                onClick: function() { generateRenewalDoc(d); },
                style: {
                  width: "100%", padding: "12px 16px", borderRadius: 8, border: "none",
                  background: "linear-gradient(135deg," + GREEN + "," + GD + ")", color: "white",
                  fontSize: 14, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: "pointer",
                  display: "flex", alignItems: "center", justifyContent: "center", gap: 10, marginTop: 14
                }
              },
                React.createElement("svg", { width: 18, height: 18, viewBox: "0 0 24 24", fill: "none", stroke: "white", strokeWidth: 2 },
                  React.createElement("path", { d: "M21 15v4a2 2 0 01-2 2H5a2 2 0 01-2-2v-4" }),
                  React.createElement("polyline", { points: "7 10 12 15 17 10" }),
                  React.createElement("line", { x1: 12, y1: 15, x2: 12, y2: 3 })
                ),
                "Download Renewal Policy"
              ),
              React.createElement("div", { style: { fontSize: 11, color: TM, textAlign: "center", marginTop: 6 } },
                "Generates updated policy doc with new term, premium, agreement & UMR"
              )
            )
          : React.createElement("div", {
              onDragOver: function(e) { e.preventDefault(); setPdfDrag(true); },
              onDragLeave: function() { setPdfDrag(false); },
              onDrop: function(e) { handleDocDrop(e, d._key); },
              onClick: function() { pdfRef.current && pdfRef.current.click(); },
              style: {
                border: "2px dashed " + (pdfDrag ? GREEN : BDR),
                borderRadius: 10, padding: "20px 16px", textAlign: "center", cursor: "pointer",
                transition: "all .3s", background: pdfDrag ? "#F0FAF3" : CBG,
                display: "flex", flexDirection: "column", alignItems: "center", gap: 6
              }
            },
              React.createElement("input", { ref: pdfRef, type: "file", accept: ".docx,.doc", style: { display: "none" }, onChange: function(e) { handleDocDrop(e, d._key); } }),
              React.createElement("svg", { width: 28, height: 28, viewBox: "0 0 48 48", fill: "none" },
                React.createElement("rect", { x: 8, y: 4, width: 32, height: 40, rx: 4, stroke: pdfDrag ? GREEN : TM, strokeWidth: 2, fill: "none", opacity: 0.4 }),
                React.createElement("path", { d: "M24 32V18M24 18L18 24M24 18L30 24", stroke: pdfDrag ? GREEN : TM, strokeWidth: 2.5, strokeLinecap: "round", strokeLinejoin: "round" })
              ),
              React.createElement("div", { style: { fontSize: 13, fontWeight: 600, color: pdfDrag ? GD : T1 } }, "Drop Expiring Policy Doc"),
              React.createElement("div", { style: { fontSize: 11, color: TM } }, "Auto-extracts term, agreement & UMR for renewal comparison")
            )
      ),
      React.createElement("div", { style: { display: "flex", gap: 5, marginBottom: 16, background: "#EBE8E2", borderRadius: 10, padding: 4 } },
        ["summary", "broker", "internal"].map(function(t) {
          var lbl = t === "summary" ? "Risk Summary" : t === "broker" ? "Broker Invoice" : "Internal Invoice";
          return React.createElement("button", { key: t, onClick: function() { setViewTab(t); }, style: { flex: 1, padding: "9px 12px", borderRadius: 8, border: "none", fontSize: 12, fontWeight: 600, cursor: "pointer", fontFamily: "'DM Sans',sans-serif", background: viewTab === t ? "#fff" : "transparent", color: viewTab === t ? T1 : TM } }, lbl);
        })
      ),
      viewTab === "summary" && React.createElement("div", { style: { background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "20px 22px" } },
        React.createElement("div", { style: { display: "flex", justifyContent: "space-between", marginBottom: 16 } },
          React.createElement("div", null,
            React.createElement("div", { style: { fontSize: 16, fontWeight: 800, color: T1, fontFamily: "'Playfair Display',serif" } }, "Renewal Risk Summary"),
            React.createElement("div", { style: { fontSize: 12, color: TM, marginTop: 2 } }, "CGL \u2014 " + contractName)
          ),
          React.createElement("div", { style: { textAlign: "right" } },
            React.createElement("div", { style: { fontSize: 11, color: TM } }, "Agreement"),
            React.createElement("div", { style: { fontSize: 13, fontWeight: 700, color: T1 } }, agreementNo)
          )
        ),
        Row("Named Insured", d.insuredName), Row("Policy Number", d.policyNumber), Row("Province", d.province), Row("Operations", d.operations), Row("IAO Code", d.iaoCode || ""), Row("Employees", d.employees), Row("Loss History", d.losses || "None"),
        React.createElement("div", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", borderBottom: "2px solid " + NAVY, paddingBottom: 8, marginBottom: 10, marginTop: 16 } }, "Coverage & Premium"),
        Row("Effective", fd(d.renewalDate)), Row("Expiry", fd(d.expiryDate)), Row("Limit", d.limit), Row("Deductible", d.deductible), Row("Gross Revenue", "$" + Number(d.grossRevenue).toLocaleString()),
        Row("Expiring Rate", d.avgRateCurrent ? "$" + Number(d.avgRateCurrent).toFixed(2) : "N/A"),
        Row("Renewal Rate", d.avgRateCurrent ? "$" + (Number(d.avgRateCurrent) * 0.975).toFixed(2) + " (-2.5%)" : "N/A"),
        Row("Renewal Premium", "$" + prem.toLocaleString(), true), Row("Policy Fee", "$" + fee), Row("Commission", "15%"),
        React.createElement("div", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", borderBottom: "2px solid " + NAVY, paddingBottom: 8, marginBottom: 10, marginTop: 16 } }, "Conditions"),
        (d.conditions && d.conditions.length > 0) ? d.conditions.map(function(c, i) { return Row("Condition " + (i + 1), c); }) : Row("Conditions", "As Existing"),
        React.createElement("div", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", borderBottom: "2px solid " + NAVY, paddingBottom: 8, marginBottom: 10, marginTop: 16 } }, "Broker"),
        Row("Brokerage", d.broker), Row("Attention", d.attention), Row("Email", d.brokerEmail)
      ),
      viewTab === "broker" && React.createElement("div", { style: { background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "20px 22px" } },
        React.createElement("div", { style: { textAlign: "center", marginBottom: 20 } },
          React.createElement("div", { style: { fontSize: 16, fontWeight: 800, color: T1 } }, "CHUTTER UNDERWRITING SERVICES"),
          React.createElement("div", { style: { fontSize: 11, color: TM, marginTop: 3 } }, "420\u2013321 Water St, Vancouver BC V9B 1B8 | 604-984-0285")
        ),
        React.createElement("div", { style: { display: "flex", justifyContent: "space-between", marginBottom: 16 } },
          React.createElement("div", null,
            React.createElement("div", { style: { fontSize: 11, color: TM } }, "FROM"),
            React.createElement("div", { style: { fontSize: 14, fontWeight: 700 } }, d.underwriter ? d.underwriter.name : "")
          ),
          React.createElement("div", { style: { fontSize: 24, fontWeight: 800, color: T1 } }, "INVOICE")
        ),
        Row("To", d.broker), Row("Attn", d.attention), Row("Insured", d.insuredName), Row("Policy", d.policyNumber),
        React.createElement("div", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", borderBottom: "2px solid " + NAVY, paddingBottom: 8, marginBottom: 10, marginTop: 16 } }, "Premium Breakdown"),
        Row("Effective", fds(d.renewalDate)), Row("Expiry", fds(d.expiryDate)), Row("Gross Premium", "$" + prem.toLocaleString()), Row("Commission (15%)", "$" + commAmt), Row("Net Premium", "$" + netPrem), Row("Policy Fee", "$" + fee),
        React.createElement("div", { style: { textAlign: "right", marginTop: 16 } },
          React.createElement("div", { style: { fontSize: 12, color: TM } }, "Net Amount Due:"),
          React.createElement("div", { style: { fontSize: 22, fontWeight: 800, color: GD } }, "$" + totalDue),
          React.createElement("div", { style: { fontSize: 11, color: TM } }, "Due: " + dueDate)
        )
      ),
      viewTab === "internal" && React.createElement("div", { style: { background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "20px 22px" } },
        React.createElement("div", { style: { textAlign: "center", marginBottom: 20 } },
          React.createElement("div", { style: { fontSize: 16, fontWeight: 800, color: T1 } }, "CHUTTER UNDERWRITING SERVICES"),
          React.createElement("div", { style: { fontSize: 11, color: TM, marginTop: 3 } }, "Internal Accounting Invoice")
        ),
        Row("Insured", d.insuredName), Row("Policy", d.policyNumber),
        React.createElement("div", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", borderBottom: "2px solid " + NAVY, paddingBottom: 8, marginBottom: 10, marginTop: 16 } }, "Internal Details"),
        Row("Mailing Address", d.mailingAddress || d.province || ""),
        Row("SPA", d.spaCode || ""),
        Row("IAO Code", d.iaoCode || ""),
        Row("Revenue", "$" + Number(d.grossRevenue).toLocaleString()),
        Row("Policy Limit", d.limit),
        Row("Broker Email", d.brokerEmail || ""),
        Row("Effective", fds(d.renewalDate)), Row("Expiry", fds(d.expiryDate)),
        Row("Expiring Rate", d.avgRateCurrent ? "$" + Number(d.avgRateCurrent).toFixed(2) : "N/A"),
        Row("New Rate", d.avgRateCurrent ? "$" + (Number(d.avgRateCurrent) * 0.975).toFixed(2) + " (-2.5%)" : "N/A"),
        Row("Control #", d.controlNo || ""),
        React.createElement("div", { style: { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", borderBottom: "2px solid " + NAVY, paddingBottom: 8, marginBottom: 10, marginTop: 16 } }, "Financials"),
        Row("Agreement No.", agreementNo), Row("Contract", contractName),
        Row("Gross Premium", "$" + prem.toLocaleString()),
        Row("Commission (15%)", "$" + commAmt),
        Row("Net Premium", "$" + netPrem),
        Row("Policy Fee", "$" + fee),
        Row("Net Amount Due", "$" + totalDue, true),
        Row("Premium Due Date", dueDate)
      ),
      React.createElement("button", { onClick: function() { dlSheet(viewTab, d); }, style: { width: "100%", padding: 13, borderRadius: 10, fontSize: 14, fontWeight: 700, cursor: "pointer", border: "none", background: "linear-gradient(135deg," + NAVY + ",#2A3F6E)", color: "white", fontFamily: "'DM Sans',sans-serif", marginTop: 16, display: "flex", alignItems: "center", justifyContent: "center", gap: 8 } },
        React.createElement("svg", { width: 16, height: 16, viewBox: "0 0 24 24", fill: "none", stroke: "white", strokeWidth: 2 },
          React.createElement("path", { d: "M21 15v4a2 2 0 01-2 2H5a2 2 0 01-2-2v-4" }),
          React.createElement("polyline", { points: "7 10 12 15 17 10" }),
          React.createElement("line", { x1: 12, y1: 15, x2: 12, y2: 3 })
        ),
        "Download " + (viewTab === "summary" ? "Risk Summary" : viewTab === "broker" ? "Broker Invoice" : "Internal Invoice") + " (PDF)"
      )
    );
  }

  return React.createElement("div", null,
    entries.map(function(e, i) {
      var prem = Number(e.premium) || 0;
      var bd = e.boundDate ? new Date(e.boundDate).toLocaleDateString("en-US", { month: "short", day: "numeric" }) : "";
      return React.createElement("div", { key: e._key, onClick: function() { setExpanded(i); setViewTab("summary"); }, style: { background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "14px 18px", marginBottom: 10, cursor: "pointer", transition: "all .2s" } },
        React.createElement("div", { style: { display: "flex", justifyContent: "space-between", alignItems: "center" } },
          React.createElement("div", null,
            React.createElement("div", { style: { fontSize: 15, fontWeight: 700, color: T1 } }, e.insuredName),
            React.createElement("div", { style: { fontSize: 12, color: TM, marginTop: 2 } }, e.policyNumber + " \u2022 " + e.limit)
          ),
          React.createElement("div", { style: { textAlign: "right" } },
            React.createElement("div", { style: { fontSize: 15, fontWeight: 800, color: GD } }, "$" + prem.toLocaleString()),
            React.createElement("div", { style: { fontSize: 11, color: TM, marginTop: 2 } }, "Bound " + bd)
          )
        )
      );
    })
  );
}


/* ── QUOTE PAGE ── */
function QuotePage({ intake, onDone, goHome }) {
  const w = intake.wd || {};
  const c = intake.cd || {};
  const uw = intake.uw;
  const ct = intake.ct;

  const [insuredName, sIN] = useState(w.insuredName || "");
  const [policyNumber, sPN] = useState(w.policyNo || "");
  const [province, sPV] = useState(w.province || "ON");
  const [operations, sOP] = useState(w.operations || "");
  const [yearsInBiz, sYB] = useState(String(w.yearsInBiz || ""));
  const [yearsWithCUS, sYC] = useState(String(w.yearsWithCUS || ""));
  const [employees, sEM] = useState(String(w.employees || ""));
  const [broker, sBR] = useState(w.broker || "");
  const [attention, sAT] = useState(w.attention || "");
  const [brokerEmail, sBE] = useState(w.brokerEmail || "");
  const [grossRevenue, sGR] = useState(String(w.grossRevenue || ""));
  const [deductible, sDED] = useState(c.deductible || "$2,500");
  const [losses, sLO] = useState(String(w.losses || "None"));
  const [policyFee, sPF] = useState(String(w.policyFee || 150));
  const [renewalDate, sRD] = useState("");
  const [expiryDate, sED] = useState("");
  const [downloaded, setDownloaded] = useState(false);

  useEffect(function() {
    var src = w.termEnd || w.termStart || w.renewalDate;
    if (src) {
      var d = new Date(src + "T12:00:00");
      if (!w.termEnd) d.setFullYear(d.getFullYear() + 1);
      sRD(d.toISOString().split("T")[0]);
      var e = new Date(d);
      e.setFullYear(e.getFullYear() + 1);
      sED(e.toISOString().split("T")[0]);
    }
  }, []);

  var disc = 0.975;
  var e1 = w.cum1M || 0, e2 = w.cum2M || 0, e3 = w.cum3M || 0, e4 = w.cum4M || 0, e5 = w.cum5M || 0;
  const [p1, sP1] = useState(String(Math.round(e1 * disc)));
  const [p2, sP2] = useState(String(Math.round(e2 * disc)));
  const [p3, sP3] = useState(String(Math.round(e3 * disc)));
  const [p4, sP4] = useState(String(Math.round(e4 * disc)));
  const [p5, sP5] = useState(String(Math.round(e5 * disc)));
  const [selLim, setSelLim] = useState(w.defaultLimit || "$2,000,000");

  var lims = ["$1,000,000", "$2,000,000", "$3,000,000", "$4,000,000", "$5,000,000"];
  var exps = [e1, e2, e3, e4, e5];
  var pvs = [p1, p2, p3, p4, p5];
  var sts = [sP1, sP2, sP3, sP4, sP5];
  var lt = lims.map(function(l, i) { return { limit: l, premium: Number(pvs[i]) || 0, selected: selLim === l }; });
  var selRow = lt.find(function(r) { return r.selected; });
  var selPrem = selRow ? selRow.premium : 0;
  var expIdx = lims.indexOf(selLim);
  var expPrem = exps[expIdx] || 0;

  function doDownload() {
    var d = { insuredName: insuredName, policyNumber: policyNumber, province: province, operations: operations, yearsInBiz: yearsInBiz, yearsWithCUS: yearsWithCUS, employees: employees, broker: broker, attention: attention, brokerEmail: brokerEmail, grossRevenue: grossRevenue, deductible: deductible, losses: losses, policyFee: policyFee, renewalDate: renewalDate, expiryDate: expiryDate, underwriter: uw, contract: ct, premium: String(selPrem), expiringPremium: String(expPrem), limit: selLim, limitTable: lt, conditions: w.conditions || c.conditions, extensions: c.extensions, controlNo: w.controlNo, spaCode: w.spaCode || "", iaoCode: w.iaoCode || "", agreementNo: w.agreementNo, mailingAddress: w.mailingAddress || "", avgRateCurrent: w.avgRateCurrent || 0 };
    dlBrokerSOF(d);
    setDownloaded(true);
  }

  function doProceed() {
    var d = { insuredName: insuredName, policyNumber: policyNumber, province: province, operations: operations, yearsInBiz: yearsInBiz, yearsWithCUS: yearsWithCUS, employees: employees, broker: broker, attention: attention, brokerEmail: brokerEmail, grossRevenue: grossRevenue, deductible: deductible, losses: losses, policyFee: policyFee, renewalDate: renewalDate, expiryDate: expiryDate, underwriter: uw, contract: ct, premium: String(selPrem), expiringPremium: String(expPrem), limit: selLim, limitTable: lt, conditions: w.conditions || c.conditions, extensions: c.extensions, controlNo: w.controlNo, spaCode: w.spaCode || "", iaoCode: w.iaoCode || "", agreementNo: w.agreementNo, mailingAddress: w.mailingAddress || "", avgRateCurrent: w.avgRateCurrent || 0 };
    onDone(d);
  }

  return (
    <div style={{ minHeight: "100vh", background: WBG, fontFamily: "'DM Sans',sans-serif" }}>
      <Fade><Header title="Underwriter Review" subtitle="Review and finalize renewal terms before sending to broker" goHome={goHome} /></Fade>
      <div style={{ maxWidth: 660, margin: "0 auto", padding: "20px 20px 60px" }}>

        <Fade delay={60}>
          <div style={{ display: "flex", gap: 12, marginBottom: 16 }}>
            <div style={{ flex: 1, padding: "10px 14px", borderRadius: 8, background: "#EFF8F2", border: "1px solid " + GREEN + "30" }}>
              <div style={{ fontSize: 10, fontWeight: 700, color: TM, textTransform: "uppercase" }}>Underwriter</div>
              <div style={{ fontSize: 14, fontWeight: 700, color: GD }}>{uw.name}</div>
              <div style={{ fontSize: 11, color: T2 }}>{uw.email}</div>
            </div>
            <div style={{ flex: 1, padding: "10px 14px", borderRadius: 8, background: "#F0F2F8", border: "1px solid " + NAVY + "20" }}>
              <div style={{ fontSize: 10, fontWeight: 700, color: TM, textTransform: "uppercase" }}>Contract</div>
              <div style={{ fontSize: 14, fontWeight: 700, color: NAVY }}>{ct.name}</div>
              <div style={{ fontSize: 11, color: T2 }}>UMR: {ct.umr || "TBD"}</div>
            </div>
          </div>
        </Fade>

        {expPrem > 0 && (
          <Fade delay={80}>
            <div style={{ marginBottom: 16, padding: "12px 16px", borderRadius: 10, background: "linear-gradient(135deg,#F0FAF3,#E8F5EC)", border: "1.5px solid " + GREEN + "30", display: "flex", justifyContent: "space-between", alignItems: "center" }}>
              <div>
                <div style={{ fontSize: 10, fontWeight: 700, color: TM, textTransform: "uppercase" }}>Expiring ({selLim})</div>
                <div style={{ fontSize: 18, fontWeight: 600, color: T2, textDecoration: "line-through" }}>${expPrem.toLocaleString()}</div>
              </div>
              <div style={{ padding: "4px 12px", borderRadius: 20, background: GREEN, color: "white", fontSize: 12, fontWeight: 700 }}>{"\u2193"} 2.5%</div>
              <div style={{ textAlign: "right" }}>
                <div style={{ fontSize: 10, fontWeight: 700, color: TM, textTransform: "uppercase" }}>Renewal</div>
                <div style={{ fontSize: 22, fontWeight: 800, color: GD }}>${selPrem.toLocaleString()}</div>
              </div>
            </div>
          </Fade>
        )}

        <Fade delay={100}>
          <div style={{ background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "18px 22px", marginBottom: 16 }}>
            <div style={{ fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", marginBottom: 12 }}>Risk Details</div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "0 14px" }}>
              <EF label="Named Insured" value={insuredName} onChange={sIN} />
              <EF label="Policy Number" value={policyNumber} onChange={sPN} />
              <EF label="Province" value={province} onChange={sPV} />
              <EF label="Operations" value={operations} onChange={sOP} />
              <EF label="Years in Business" value={yearsInBiz} onChange={sYB} />
              <EF label="Years with CUS" value={yearsWithCUS} onChange={sYC} />
              <EF label="Employees" value={employees} onChange={sEM} />
              <EF label="Losses" value={losses} onChange={sLO} />
              <EF label="Gross Revenue" value={grossRevenue} onChange={sGR} />
              <EF label="Deductible" value={deductible} onChange={sDED} />
            </div>
          </div>
        </Fade>

        <Fade delay={120}>
          <div style={{ background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "18px 22px", marginBottom: 16 }}>
            <div style={{ fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", marginBottom: 12 }}>Broker Information</div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "0 14px" }}>
              <EF label="Brokerage" value={broker} onChange={sBR} />
              <EF label="Attention" value={attention} onChange={sAT} />
              <div style={{ gridColumn: "1/-1" }}><EF label="Broker Email" value={brokerEmail} onChange={sBE} /></div>
            </div>
          </div>
        </Fade>

        <Fade delay={150}>
          <div style={{ background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "18px 22px", marginBottom: 16 }}>
            <div style={{ fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", marginBottom: 12 }}>Limit & Premium (2.5% below expiring)</div>
            <div style={{ border: "1.5px solid " + BDR, borderRadius: 8, overflow: "hidden" }}>
              <div style={{ display: "grid", gridTemplateColumns: "36px 1fr 90px 90px", background: NAVY, padding: "7px 12px" }}>
                <div></div>
                <div style={{ fontSize: 10, fontWeight: 700, color: "rgba(255,255,255,.8)" }}>LIMIT</div>
                <div style={{ fontSize: 10, fontWeight: 700, color: "rgba(255,255,255,.5)", textAlign: "right" }}>EXPIRING</div>
                <div style={{ fontSize: 10, fontWeight: 700, color: "rgba(255,255,255,.8)", textAlign: "right" }}>RENEWAL</div>
              </div>
              {lims.map(function(lim, i) {
                var isSel = selLim === lim;
                return (
                  <div key={lim} onClick={function() { setSelLim(lim); }} style={{ display: "grid", gridTemplateColumns: "36px 1fr 90px 90px", padding: "9px 12px", cursor: "pointer", background: isSel ? "#F0FAF3" : "transparent", borderBottom: "1px solid " + BDR }}>
                    <div style={{ display: "flex", alignItems: "center" }}>
                      <div style={{ width: 16, height: 16, borderRadius: "50%", border: "2px solid " + (isSel ? GREEN : "#C8C5BE"), background: isSel ? GREEN : "transparent", display: "flex", alignItems: "center", justifyContent: "center" }}>
                        {isSel && <div style={{ width: 6, height: 6, borderRadius: "50%", background: "white" }} />}
                      </div>
                    </div>
                    <div style={{ fontSize: 13, fontWeight: isSel ? 700 : 500, color: isSel ? GD : T1 }}>{lim}</div>
                    <div style={{ fontSize: 12, color: TM, textAlign: "right", textDecoration: "line-through" }}>{exps[i] ? "$" + exps[i].toLocaleString() : "\u2014"}</div>
                    <div>
                      <input value={pvs[i]} onChange={function(e) { sts[i](e.target.value); }} onClick={function(e) { e.stopPropagation(); }} style={{ width: "100%", textAlign: "right", border: "none", background: "transparent", fontSize: 13, fontWeight: 700, color: isSel ? GD : T1, fontFamily: "'DM Sans',sans-serif", outline: "none" }} />
                    </div>
                  </div>
                );
              })}
            </div>
            <div style={{ display: "flex", justifyContent: "space-between", marginTop: 10, padding: "9px 14px", background: "#F0FAF3", borderRadius: 8, border: "1.5px solid " + GREEN + "30" }}>
              <span style={{ fontSize: 13, fontWeight: 700, color: GD }}>Quoted: {selLim} =</span>
              <span style={{ fontSize: 17, fontWeight: 800, color: GD }}>${selPrem.toLocaleString()}</span>
            </div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr 1fr", gap: "0 14px", marginTop: 12 }}>
              <EF label="Policy Fee ($)" value={policyFee} onChange={sPF} />
              <EF label="Effective Date" value={renewalDate} onChange={sRD} />
              <EF label="Expiry Date" value={expiryDate} onChange={sED} />
            </div>
            <div style={{ fontSize: 12, color: T2, marginTop: 2 }}>Commission: 15%</div>
          </div>
        </Fade>

        <Fade delay={200}>
          <button onClick={doDownload} style={{ width: "100%", padding: "14px", borderRadius: 10, fontSize: 15, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", border: "none", background: "linear-gradient(135deg," + NAVY + ",#2A3F6E)", color: "white", display: "flex", alignItems: "center", justifyContent: "center", gap: 10, marginBottom: 10 }}>
            <PDFI />{downloaded ? "Re-download Quote & SOF" : "Download Quote & SOF"}
          </button>
          {downloaded && (
            <button onClick={doProceed} style={{ width: "100%", padding: "14px", borderRadius: 10, fontSize: 15, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", border: "none", background: "linear-gradient(135deg," + GREEN + "," + GD + ")", color: "white", display: "flex", alignItems: "center", justifyContent: "center", gap: 10, marginBottom: 10 }}>
              <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="white" strokeWidth="3" strokeLinecap="round" strokeLinejoin="round"><path d="M5 13l4 4L19 7"/></svg>
              Save as Quoted
            </button>
          )}
        </Fade>
      </div>
    </div>
  );
}


/* ── BIND PAGE ── */
function BindPage({ data, onBound, goHome }) {
  const [conf, setConf] = useState({});
  const [det, setDet] = useState({});
  const [decl, setDecl] = useState(false);

  function tog(id, v) {
    setConf(function(p) { var n = Object.assign({}, p); n[id] = p[id] === v ? undefined : v; return n; });
    if (v) setDet(function(p) { var n = Object.assign({}, p); n[id] = ""; return n; });
  }

  var allAns = STMTS.every(function(s) { return conf[s.id] !== undefined; });
  var allConf = STMTS.every(function(s) { return conf[s.id] === true; });
  var anyDec = STMTS.some(function(s) { return conf[s.id] === false; });
  var decNoDet = STMTS.some(function(s) { return conf[s.id] === false && (!det[s.id] || !det[s.id].trim()); });
  var cnt = STMTS.filter(function(s) { return conf[s.id] !== undefined; }).length;

  function doBind() {
    var u = data.underwriter;
    var subj = encodeURIComponent("BIND - " + data.insuredName + " - " + data.policyNumber);
    var body = encodeURIComponent("Hi " + u.name.split(" ")[0] + ",\n\nAll SOF confirmed.\n\nInsured: " + data.insuredName + "\nPolicy: " + data.policyNumber + "\nEffective: " + data.renewalDate + "\nLimit: " + data.limit + "\nPremium: $" + Number(data.premium).toLocaleString() + "\nFee: $" + data.policyFee + "\n\nBinding docs to follow.");
    window.open("mailto:" + u.email + "?subject=" + subj + "&body=" + body, "_blank");
    onBound(data);
  }

  function doRefer() {
    var u = data.underwriter;
    var subj = encodeURIComponent("REFERRAL - " + data.insuredName);
    var lines = STMTS.map(function(s) { return conf[s.id] ? s.id + ". " + s.title + ": OK" : s.id + ". " + s.title + ": FAIL - " + (det[s.id] || "N/A"); });
    var body = encodeURIComponent("Hi " + u.name.split(" ")[0] + ",\n\nUW review needed:\n\nInsured: " + data.insuredName + "\n\n" + lines.join("\n"));
    window.open("mailto:" + u.email + "?subject=" + subj + "&body=" + body, "_blank");
  }

  return (
    <div style={{ minHeight: "100vh", background: WBG, fontFamily: "'DM Sans',sans-serif" }}>
      <Fade><Header title="Renewal Quote & Statement of Facts" subtitle={data.insuredName + " \u2014 " + data.policyNumber} goHome={goHome} /></Fade>
      <div style={{ maxWidth: 640, margin: "0 auto", padding: "20px 20px 60px" }}>

        <Fade delay={60}>
          <div style={{ background: "linear-gradient(135deg, #F0FAF3, #E8F5EC)", border: "1.5px solid " + GREEN + "40", borderRadius: 12, padding: "20px 24px", marginBottom: 16, textAlign: "center" }}>
            <div style={{ fontSize: 10, fontWeight: 700, color: TM, letterSpacing: ".08em", textTransform: "uppercase", marginBottom: 6 }}>Renewal Quote</div>
            <div style={{ fontSize: 20, fontWeight: 800, color: T1, marginBottom: 2 }}>{data.insuredName}</div>
            <div style={{ fontSize: 13, color: T2, marginBottom: 14 }}>Commercial General Liability</div>
            <div style={{ display: "flex", justifyContent: "center", gap: 28, marginBottom: 14 }}>
              <div>
                <div style={{ fontSize: 10, fontWeight: 700, color: TM, textTransform: "uppercase" }}>Limit</div>
                <div style={{ fontSize: 22, fontWeight: 800, color: GD }}>{data.limit}</div>
              </div>
              <div style={{ width: 1, background: GREEN + "30" }} />
              <div>
                <div style={{ fontSize: 10, fontWeight: 700, color: TM, textTransform: "uppercase" }}>Premium</div>
                {Number(data.expiringPremium) > 0 && <div style={{ fontSize: 14, fontWeight: 600, color: TM, textDecoration: "line-through", marginBottom: 2 }}>${Number(data.expiringPremium).toLocaleString()}</div>}
                <div style={{ fontSize: 22, fontWeight: 800, color: GD }}>${Number(data.premium).toLocaleString()}</div>
              </div>
            </div>
            <div style={{ display: "flex", justifyContent: "center", gap: 20, fontSize: 12, color: T2 }}>
              <span>Policy Fee: ${data.policyFee}</span>
              <span>Deductible: {data.deductible}</span>
              <span>Commission: 15%</span>
            </div>
          </div>
        </Fade>

        <Fade delay={70}>
          <div style={{ display: "flex", gap: 10, marginBottom: 16 }}>
            <button onClick={function() { dlBrokerSOF(data); }} style={{ flex: 1, padding: "12px", borderRadius: 10, fontSize: 14, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", border: "none", background: "linear-gradient(135deg," + NAVY + ",#2A3F6E)", color: "white", display: "flex", alignItems: "center", justifyContent: "center", gap: 8 }}>
              <PDFI />Download Quote & SOF
            </button>
            <button onClick={function() {
              var subj = encodeURIComponent("Renewal Quote & SOF - " + data.insuredName + " - " + data.policyNumber);
              var body = encodeURIComponent("Hi " + data.attention + ",\n\nPlease find attached the renewal quote and Statement of Facts for " + data.insuredName + ".\n\nTo proceed:\n1. Open the attached HTML file in your browser\n2. Review the quote details\n3. Confirm or decline each Statement of Facts\n4. Type your name as signature and submit\n5. Print/save the confirmation and reply to this email with it attached\n\nPlease let me know if you have any questions.\n\nThank you,\n" + data.underwriter.name + "\nChutter Underwriting Services\n" + data.underwriter.email);
              window.open("mailto:" + data.brokerEmail + "?subject=" + subj + "&body=" + body, "_blank");
            }} style={{ flex: 1, padding: "12px", borderRadius: 10, fontSize: 14, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", border: "1.5px solid " + NAVY, background: "transparent", color: NAVY, display: "flex", alignItems: "center", justifyContent: "center", gap: 8 }}>
              <MLI />Compose Email
            </button>
          </div>
          <p style={{ textAlign: "center", fontSize: 11, color: TM, marginTop: -10, marginBottom: 12 }}>Download the HTML file, then attach it to the email</p>
        </Fade>

        <Fade delay={80}>
          <div style={{ background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "16px 22px", marginBottom: 20 }}>
            <div style={{ fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", marginBottom: 10 }}>Policy Details</div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "8px 22px" }}>
              {[["Policy Number", data.policyNumber], ["Effective", data.renewalDate], ["Expiry", data.expiryDate], ["Province", data.province], ["Operations", data.operations], ["Broker", data.broker]].map(function(pair) {
                return (
                  <div key={pair[0]}>
                    <div style={{ fontSize: 11, color: TM, fontWeight: 500 }}>{pair[0]}</div>
                    <div style={{ fontSize: 13, color: T1, fontWeight: 600 }}>{pair[1]}</div>
                  </div>
                );
              })}
            </div>
          </div>
        </Fade>

        <Fade delay={120}>
          <div style={{ fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", marginBottom: 10, marginTop: 4 }}>Statement of Facts</div>
          <div style={{ display: "flex", alignItems: "center", gap: 10, marginBottom: 16 }}>
            <div style={{ flex: 1, height: 4, borderRadius: 4, background: "#E8E5DE", overflow: "hidden" }}>
              <div style={{ height: "100%", width: (cnt / 3 * 100) + "%", background: anyDec ? "linear-gradient(90deg," + GREEN + "," + AMB + ")" : GREEN, borderRadius: 4, transition: "width .4s" }} />
            </div>
            <span style={{ fontSize: 12, color: TM, fontWeight: 600 }}>{cnt}/3</span>
          </div>
        </Fade>

        {STMTS.map(function(s, idx) {
          var ic = conf[s.id] === true;
          var id = conf[s.id] === false;
          return (
            <Fade key={s.id} delay={160 + idx * 100}>
              <div style={{ background: ic ? "#F0FAF3" : id ? "#FFF8F0" : CBG, border: "1.5px solid " + (ic ? GREEN : id ? AMB : BDR), borderRadius: 10, padding: "18px 22px", marginBottom: 14 }}>
                <div style={{ display: "flex", alignItems: "flex-start", gap: 12 }}>
                  <div style={{ width: 26, height: 26, minWidth: 26, borderRadius: 6, display: "flex", alignItems: "center", justifyContent: "center", background: ic ? GREEN : id ? AMB : "#EBE8E2", color: "white", fontSize: 12, fontWeight: 700 }}>
                    {ic ? <Chk size={13} /> : s.id}
                  </div>
                  <div style={{ flex: 1 }}>
                    <div style={{ fontWeight: 700, fontSize: 14, color: T1, marginBottom: 5 }}>{s.title}</div>
                    <div style={{ fontSize: 13, lineHeight: 1.6, color: T2 }}>{s.body}</div>
                  </div>
                </div>
                <div style={{ display: "flex", gap: 8, marginTop: 14, marginLeft: 38 }}>
                  <button onClick={function() { tog(s.id, true); }} style={{ padding: "6px 16px", borderRadius: 6, fontSize: 13, fontWeight: 600, cursor: "pointer", border: ic ? "1.5px solid " + GREEN : "1.5px solid #D0CEC8", background: ic ? GREEN : "transparent", color: ic ? "white" : T2, fontFamily: "'DM Sans',sans-serif" }}>Confirmed</button>
                  <button onClick={function() { tog(s.id, false); }} style={{ padding: "6px 16px", borderRadius: 6, fontSize: 13, fontWeight: 600, cursor: "pointer", border: id ? "1.5px solid " + AMB : "1.5px solid #D0CEC8", background: id ? AMB : "transparent", color: id ? "white" : T2, fontFamily: "'DM Sans',sans-serif" }}>Cannot Confirm</button>
                </div>
                {id && (
                  <div style={{ marginTop: 12, marginLeft: 38 }}>
                    <div style={{ fontSize: 12, fontWeight: 600, color: AMB, marginBottom: 4, display: "flex", alignItems: "center", gap: 4 }}><Alrt size={13} />{s.dp}</div>
                    <textarea value={det[s.id] || ""} onChange={function(e) { setDet(function(p) { var n = Object.assign({}, p); n[s.id] = e.target.value; return n; }); }} rows={2} placeholder="Enter details..." style={{ width: "100%", boxSizing: "border-box", border: "1px solid #E0D8CC", borderRadius: 6, padding: "8px 10px", fontSize: 13, fontFamily: "'DM Sans',sans-serif", color: T1, background: "#FEFCF8", resize: "vertical", outline: "none" }} />
                  </div>
                )}
              </div>
            </Fade>
          );
        })}

        <Fade delay={500}>
          <div style={{ marginBottom: 14, padding: "16px 20px", background: CBG, border: "1.5px solid " + (decl ? GREEN : BDR), borderRadius: 10 }}>
            <div style={{ fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", marginBottom: 8 }}>Declaration</div>
            <p style={{ fontSize: 13, color: T2, lineHeight: 1.6, margin: "0 0 12px" }}>By submitting this form, I warrant that I have made reasonable enquiries of the Named Insured and that the responses provided above are true, accurate, and complete.</p>
            <button onClick={function() { setDecl(function(p) { return !p; }); }} style={{ display: "flex", alignItems: "center", gap: 10, background: "none", border: "none", padding: 0, cursor: "pointer", fontFamily: "'DM Sans',sans-serif" }}>
              <div style={{ width: 20, height: 20, borderRadius: 5, border: "1.5px solid " + (decl ? GREEN : "#C8C5BE"), background: decl ? GREEN : "transparent", display: "flex", alignItems: "center", justifyContent: "center" }}>{decl && <Chk size={12} />}</div>
              <span style={{ fontSize: 13, fontWeight: 600, color: decl ? GREEN : T2 }}>I agree to the above declaration</span>
            </button>
          </div>
        </Fade>

        <Fade delay={550}>
          <div style={{ padding: "18px 22px", background: CBG, border: "1.5px solid " + BDR, borderRadius: 10 }}>
            {!allAns ? (
              <div style={{ textAlign: "center", color: TM, fontSize: 13 }}>Please respond to all three statements.</div>
            ) : !decl ? (
              <div style={{ textAlign: "center", color: TM, fontSize: 13 }}>Please accept the declaration.</div>
            ) : allConf ? (
              <div>
                <div style={{ display: "flex", alignItems: "center", gap: 8, marginBottom: 10 }}>
                  <div style={{ width: 8, height: 8, borderRadius: "50%", background: GREEN }} />
                  <span style={{ fontSize: 13, fontWeight: 600, color: GREEN }}>All confirmed — eligible to bind</span>
                </div>
                <button onClick={doBind} style={{ width: "100%", padding: "13px", borderRadius: 8, fontSize: 15, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", border: "none", background: "linear-gradient(135deg," + GREEN + "," + GD + ")", color: "white", display: "flex", alignItems: "center", justifyContent: "center", gap: 10 }}>
                  <BND />Click to Bind
                </button>
              </div>
            ) : (
              <div>
                <div style={{ display: "flex", alignItems: "center", gap: 8, marginBottom: 8 }}>
                  <Alrt size={14} /><span style={{ fontSize: 13, fontWeight: 600, color: AMB }}>Underwriter review required</span>
                </div>
                <button disabled={decNoDet} onClick={doRefer} style={{ width: "100%", padding: "13px", borderRadius: 8, fontSize: 15, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: decNoDet ? "not-allowed" : "pointer", border: "none", background: decNoDet ? "#D0CEC8" : "linear-gradient(135deg," + NAVY + ",#2A3F6E)", color: "white", display: "flex", alignItems: "center", justifyContent: "center", gap: 10, opacity: decNoDet ? 0.7 : 1 }}>
                  <MLI />Submit for Underwriter Review
                </button>
              </div>
            )}
          </div>
        </Fade>
      </div>
    </div>
  );
}


/* ── BOUND PAGE ── */
function BoundPage({ data, onNew }) {
  const [tab, setTab] = useState("summary");
  var u = data.underwriter;

  function fd(d) { return d ? new Date(d + "T12:00:00").toLocaleDateString("en-US", { year: "numeric", month: "long", day: "numeric" }) : ""; }
  function fds(d) { try { return new Date(d + "T12:00:00").toLocaleDateString("en-CA"); } catch(e) { return String(d); } }
  function incY(v) { if (!v) return v; var m = String(v).match(/(\d+)/); return m ? String(v).replace(/\d+/, String(Number(m[1]) + 1)) : v; }

  var prem = Number(data.premium) || 0;
  var fee = Number(data.policyFee) || 0;
  var commAmt = (prem * 0.15).toFixed(2);
  var netPrem = (prem - Number(commAmt)).toFixed(2);
  var totalDue = (Number(netPrem) + fee).toFixed(2);
  var dueDate = (function() { var d = new Date(data.renewalDate + "T12:00:00"); var e = new Date(d.getFullYear(), d.getMonth() + 2, 0, 12); return fds(e.toISOString().split("T")[0]); })();

  var tabs = [
    { id: "summary", label: "Risk Summary", icon: <SLD size={14} /> },
    { id: "broker", label: "Broker Invoice", icon: <FI size={14} /> },
    { id: "internal", label: "Internal Invoice", icon: <SSI size={14} /> },
  ];

  function Row(label, value, bold, green) {
    return (
      <div style={{ display: "flex", justifyContent: "space-between", padding: "8px 0", borderBottom: "1px solid " + BDR }}>
        <span style={{ fontSize: 13, color: T2, fontWeight: 500 }}>{label}</span>
        <span style={{ fontSize: 13, color: green ? GD : T1, fontWeight: bold ? 800 : 600, textAlign: "right" }}>{value}</span>
      </div>
    );
  }

  var hd = { fontSize: 11, fontWeight: 700, color: TM, letterSpacing: ".06em", textTransform: "uppercase", borderBottom: "2px solid " + NAVY, paddingBottom: 8, marginBottom: 12 };
  var sht = { background: CBG, border: "1.5px solid " + BDR, borderRadius: 10, padding: "22px 26px" };

  return (
    <div style={{ minHeight: "100vh", background: WBG, fontFamily: "'DM Sans',sans-serif" }}>
      <Fade>
        <div style={{ background: "linear-gradient(135deg," + GD + "," + GREEN + ")", padding: "30px 24px 26px", textAlign: "center" }}>
          <div onClick={onNew} style={{ display: "flex", alignItems: "center", justifyContent: "center", gap: 8, marginBottom: 12, cursor: "pointer" }}>
            <SLD size={16} />
            <span style={{ color: "rgba(255,255,255,.5)", fontSize: 11, fontWeight: 700, letterSpacing: ".08em", textTransform: "uppercase" }}>Chutter Underwriting Services</span>
            <span style={{ color: "rgba(255,255,255,.3)", fontSize: 11 }}>{"\u2190"} Home</span>
          </div>
          <div style={{ width: 52, height: 52, borderRadius: "50%", background: "rgba(255,255,255,.15)", display: "flex", alignItems: "center", justifyContent: "center", margin: "0 auto 12px" }}>
            <svg width="26" height="26" viewBox="0 0 28 28" fill="none"><path d="M5 14L11 20L23 8" stroke="white" strokeWidth="3" strokeLinecap="round" strokeLinejoin="round" /></svg>
          </div>
          <h1 style={{ color: "white", fontSize: 22, fontWeight: 800, margin: "0 0 5px", fontFamily: "'Playfair Display',serif" }}>Policy Bound</h1>
          <p style={{ color: "rgba(255,255,255,.7)", fontSize: 14, margin: 0 }}>{data.insuredName} {"\u2014"} {data.limit} = ${prem.toLocaleString()}</p>
        </div>
      </Fade>

      <div style={{ maxWidth: 700, margin: "0 auto", padding: "20px 20px 60px" }}>
        <Fade delay={80}>
          <div style={{ display: "flex", gap: 5, marginBottom: 18, background: "#EBE8E2", borderRadius: 10, padding: 4 }}>
            {tabs.map(function(t) {
              return (
                <button key={t.id} onClick={function() { setTab(t.id); }} style={{ flex: 1, padding: "9px 12px", borderRadius: 8, border: "none", fontSize: 12, fontWeight: 600, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", background: tab === t.id ? CBG : "transparent", color: tab === t.id ? T1 : TM, display: "flex", alignItems: "center", justifyContent: "center", gap: 5 }}>
                  {t.icon}{t.label}
                </button>
              );
            })}
          </div>
        </Fade>

        {tab === "summary" && (
          <Fade delay={120}>
            <div style={sht}>
              <div style={{ display: "flex", justifyContent: "space-between", marginBottom: 18 }}>
                <div>
                  <div style={{ fontSize: 17, fontWeight: 800, color: NAVY, fontFamily: "'Playfair Display',serif" }}>Renewal Risk Summary</div>
                  <div style={{ fontSize: 12, color: TM, marginTop: 2 }}>CGL {"\u2014"} {data.contract.name}</div>
                </div>
                <div style={{ textAlign: "right" }}>
                  <div style={{ fontSize: 11, color: TM }}>Agreement</div>
                  <div style={{ fontSize: 13, fontWeight: 700, color: NAVY }}>{data.agreementNo || data.contract.agreement || "TBD"}</div>
                </div>
              </div>
              <div style={hd}>Insured Details</div>
              {Row("Named Insured", data.insuredName)}
              {Row("Policy Number", data.policyNumber)}
              {Row("Province", data.province)}
              {Row("Operations", data.operations)}
              {Row("Years in Business", incY(data.yearsInBiz))}
              {Row("Years with CUS", incY(data.yearsWithCUS))}
              {Row("Employees", data.employees)}
              {Row("Loss History", data.losses || "None")}
              <div style={Object.assign({}, hd, { marginTop: 18 })}>Coverage & Premium</div>
              {Row("Effective Date", fd(data.renewalDate))}
              {Row("Expiry Date", fd(data.expiryDate))}
              {Row("Limit", data.limit)}
              {Row("Deductible", data.deductible)}
              {Row("Gross Revenue", "$" + Number(data.grossRevenue).toLocaleString())}
              {Row("Renewal Premium", "$" + prem.toLocaleString(), true, true)}
              {Row("Policy Fee", "$" + fee)}
              {Row("Commission", "15%")}
              <div style={Object.assign({}, hd, { marginTop: 18 })}>Broker</div>
              {Row("Brokerage", data.broker)}
              {Row("Attention", data.attention)}
              {Row("Email", data.brokerEmail)}
            </div>
          </Fade>
        )}

        {tab === "broker" && (
          <Fade delay={120}>
            <div style={sht}>
              <div style={{ textAlign: "center", marginBottom: 22 }}>
                <div style={{ fontSize: 16, fontWeight: 800, color: NAVY }}>CHUTTER UNDERWRITING SERVICES</div>
                <div style={{ fontSize: 11, color: TM, marginTop: 3 }}>420{"\u2013"}321 Water St, Vancouver BC V9B 1B8 | 604-984-0285</div>
              </div>
              <div style={{ display: "flex", justifyContent: "space-between", marginBottom: 18 }}>
                <div><div style={{ fontSize: 11, color: TM }}>FROM</div><div style={{ fontSize: 14, fontWeight: 700 }}>{u.name}</div></div>
                <div style={{ textAlign: "right" }}><div style={{ fontSize: 26, fontWeight: 800, color: NAVY }}>INVOICE</div></div>
              </div>
              <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 10, marginBottom: 18, padding: "12px 14px", background: "#F8F7F4", borderRadius: 8 }}>
                <div><span style={{ fontSize: 11, color: TM }}>To: </span><span style={{ fontSize: 13, fontWeight: 600 }}>{data.broker}</span></div>
                <div><span style={{ fontSize: 11, color: TM }}>Attn: </span><span style={{ fontSize: 13, fontWeight: 600 }}>{data.attention}</span></div>
                <div><span style={{ fontSize: 11, color: TM }}>Insured: </span><span style={{ fontSize: 13, fontWeight: 600 }}>{data.insuredName}</span></div>
                <div><span style={{ fontSize: 11, color: TM }}>Policy: </span><span style={{ fontSize: 13, fontWeight: 600 }}>{data.policyNumber}</span></div>
              </div>
              <div style={{ border: "1.5px solid " + BDR, borderRadius: 8, overflow: "hidden" }}>
                <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr 70px 70px 70px 60px 80px", background: NAVY, padding: "9px 10px", gap: 4 }}>
                  {["EFFECTIVE", "EXPIRY", "GROSS", "COMM.", "NET", "FEE", "DUE"].map(function(h) { return <div key={h} style={{ fontSize: 9, fontWeight: 700, color: "rgba(255,255,255,.8)" }}>{h}</div>; })}
                </div>
                <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr 70px 70px 70px 60px 80px", padding: "10px", gap: 4 }}>
                  <div style={{ fontSize: 11 }}>{fds(data.renewalDate)}</div>
                  <div style={{ fontSize: 11 }}>{fds(data.expiryDate)}</div>
                  <div style={{ fontSize: 11, fontWeight: 700 }}>${prem.toLocaleString()}</div>
                  <div style={{ fontSize: 11, color: T2 }}>${commAmt}</div>
                  <div style={{ fontSize: 11 }}>${netPrem}</div>
                  <div style={{ fontSize: 11, color: T2 }}>${fee}</div>
                  <div style={{ fontSize: 11 }}>{dueDate}</div>
                </div>
              </div>
              <div style={{ marginTop: 18, textAlign: "right" }}>
                <div style={{ fontSize: 12, color: TM }}>Net Amount Due:</div>
                <div style={{ fontSize: 22, fontWeight: 800, color: GD }}>${totalDue}</div>
                <div style={{ fontSize: 11, color: TM }}>Due: {dueDate}</div>
              </div>
              <div style={{ marginTop: 16, padding: "10px 14px", background: "#FFF8F0", borderRadius: 8, fontSize: 11, color: T2 }}>
                <strong style={{ color: AMB }}>IMPORTANT:</strong> All premium must be received by the due date or cancellation per policy conditions will proceed.
              </div>
            </div>
          </Fade>
        )}

        {tab === "internal" && (
          <Fade delay={120}>
            <div style={sht}>
              <div style={{ textAlign: "center", marginBottom: 22 }}>
                <div style={{ fontSize: 16, fontWeight: 800, color: NAVY }}>CHUTTER UNDERWRITING SERVICES</div>
                <div style={{ fontSize: 11, color: TM, marginTop: 3 }}>Internal Accounting Invoice</div>
              </div>
              <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 10, marginBottom: 14, padding: "12px 14px", background: "#F8F7F4", borderRadius: 8 }}>
                <div><span style={{ fontSize: 11, color: TM }}>Insured: </span><span style={{ fontSize: 13, fontWeight: 600 }}>{data.insuredName}</span></div>
                <div><span style={{ fontSize: 11, color: TM }}>Policy: </span><span style={{ fontSize: 13, fontWeight: 600 }}>{data.policyNumber}</span></div>
              </div>
              <div style={hd}>Internal Details</div>
              {Row("Mailing Address", data.mailingAddress || data.province || "")}
              {Row("SPA", data.spaCode || "")}
              {Row("IAO Code", data.iaoCode || "")}
              {Row("Revenue", "$" + Number(data.grossRevenue).toLocaleString())}
              {Row("Policy Limit", data.limit)}
              {Row("Broker Email", data.brokerEmail || "")}
              {Row("Effective", fds(data.renewalDate))}
              {Row("Expiry", fds(data.expiryDate))}
              {Row("Expiring Rate", data.avgRateCurrent ? "$" + Number(data.avgRateCurrent).toFixed(2) : "N/A")}
              {Row("New Rate", data.avgRateCurrent ? "$" + (Number(data.avgRateCurrent) * 0.975).toFixed(2) + " (-2.5%)" : "N/A")}
              {Row("Control #", data.controlNo || "")}
              <div style={hd}>Financials</div>
              {Row("Agreement No.", data.agreementNo || (data.contract && data.contract.agreement) || "TBD")}
              {Row("Contract", data.contract ? data.contract.name : "")}
              {Row("Gross Premium", "$" + prem.toLocaleString())}
              {Row("Commission (15%)", "$" + (prem * 0.15).toFixed(2))}
              {Row("Net Premium", "$" + (prem - prem * 0.15).toFixed(2))}
              {Row("Policy Fee", "$" + fee)}
              {Row("Net Amount Due", "$" + totalDue, true, true)}
              {Row("Premium Due Date", dueDate)}
            </div>
          </Fade>
        )}

        <Fade delay={400}>
          <button onClick={onNew} style={{ width: "100%", padding: 14, borderRadius: 10, fontSize: 15, fontWeight: 700, fontFamily: "'DM Sans',sans-serif", cursor: "pointer", border: "1.5px solid " + BDR, background: CBG, color: T1, marginTop: 20, display: "flex", alignItems: "center", justifyContent: "center", gap: 10 }}>
            <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke={T1} strokeWidth="2"><line x1="12" y1="5" x2="12" y2="19"/><line x1="5" y1="12" x2="19" y2="12"/></svg>
            New Quote
          </button>
        </Fade>
      </div>
    </div>
  );
}


export default App;
