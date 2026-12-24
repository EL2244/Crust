import MoulinProg.LFieldCode
/-! Words in byte strings, and packed vectors. -/
namespace Threshold.JCode
open Threshold.Lang Threshold.Lang.Notation Threshold.Code

proc j_st8 (s : mut u8[8]) (x : u64) { unroll i in 0..8 { s[i] := low8(x >> (8 * i)); } }
proc j_ld (a : mut u64[]) (s : u8[]) { for i in 0..len(a) { a[i] := load64(s[8 * i :+ 8]); } }
proc j_st (s : mut u8[]) (a : u64[]) { for i in 0..len(a) { j_st8(s[8 * i :+ 8], a[i]); } }
proc j_ld4 (a : mut u64[]) (s : u8[]) { for i in 0..len(a) { a[i] := load32(s[4 * i :+ 4]); } }
proc j_st4 (s : mut u8[]) (a : u64[]) { for i in 0..len(a) { store32(s[4 * i :+ 4], a[i]); } }
/-- The length of n packed values. -/
proc j_bytes (n p : pub u64) : u64 {
  let r : u64 := 3 * n;
  if p != q { r := 9 * (n >> 1) + 5 * (n & 1); }
  return r;
}
proc j_ld3 (s : u8[3]) : u64 { return s[0] + (s[1] << 8) + (s[2] << 16); }
proc j_unpack (a : mut u64[]) (s : u8[]) (p : pub u64) {
  if p == q { for i in 0..len(a) { a[i] := j_ld3(s[3 * i :+ 3]); } }
  else {
    for i in 0..len(a) >> 1 {
      let x : u64 := load64(s[9 * i :+ 8]);
      a[2 * i] := x & 17179869183;
      a[2 * i + 1] := (x >> 34) + (s[9 * i + 8] << 30);
    }
    if len(a) & 1 == 1 {
      let o : u64 := 9 * (len(a) >> 1);
      a[len(a) - 1] := (load32(s[o :+ 4]) + (s[o + 4] << 32)) & 17179869183;
    }
  }
}
proc j_st3 (s : mut u8[3]) (x : u64) { unroll i in 0..3 { s[i] := low8(x >> (8 * i)); } }
proc j_pack (s : mut u8[]) (a : u64[]) (p : pub u64) {
  if p == q { for i in 0..len(a) { j_st3(s[3 * i :+ 3], a[i]); } }
  else {
    for i in 0..len(a) >> 1 {
      j_st8(s[9 * i :+ 8], a[2 * i] + ((a[2 * i + 1] & 1073741823) << 34));
      s[9 * i + 8] := low8(a[2 * i + 1] >> 30);
    }
    if len(a) & 1 == 1 {
      let o : u64 := 9 * (len(a) >> 1);
      j_st3(s[o :+ 3], a[len(a) - 1]);
      s[o + 3] := low8(a[len(a) - 1] >> 24);
      s[o + 4] := low8(a[len(a) - 1] >> 32);
    }
  }
}
/-- 1 if s is the packed form of n values below p. -/
proc j_valid (s : pub u8[]) (n p : pub u64) : u64 {
  let ok : u64 := 1;
  if p == q { for i in 0..n { if j_ld3(s[3 * i :+ 3]) >= p { ok := 0; } } }
  else {
    for i in 0..n >> 1 {
      let x : u64 := load64(s[9 * i :+ 8]);
      if x & 17179869183 >= p || (x >> 34) + (s[9 * i + 8] << 30) >= p { ok := 0; }
    }
    if n & 1 == 1 {
      let o : u64 := 9 * (n >> 1);
      if load32(s[o :+ 4]) + (s[o + 4] << 32) >= p { ok := 0; }
    }
  }
  return ok;
}
/-- The n words of a from place src on are packed to place dst. -/
proc j_packw (a : mut u8[]) (dst src n p : pub u64) {
  local t : u64[512];
  for b in 0..(n + 511) >> 9 {
    let m : u64 := sel(n - 512 * b < 512, n - 512 * b, 512);
    j_ld(t[0 :+ m], a[src + 4096 * b :+ 8 * m]);
    j_pack(a[dst + j_bytes(512 * b, p) :+ j_bytes(m, p)], t[0 :+ m], p);
  }
}
/-- The packed values of s become the words of a. -/
proc j_unpackw (a : mut u8[]) (s : u8[]) (p : pub u64) {
  local t : u64[512];
  let n : u64 := len(a) >> 3;
  for b in 0..(n + 511) >> 9 {
    let m : u64 := sel(n - 512 * b < 512, n - 512 * b, 512);
    j_unpack(t[0 :+ m], s[j_bytes(512 * b, p) :+ j_bytes(m, p)], p);
    j_st(a[4096 * b :+ 8 * m], t[0 :+ m]);
  }
}
end Threshold.JCode
