import Lang.Notation
/-! Arithmetic modulo q on words in [0, q), rounding, and small helpers on arrays. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Lang.Notation

def q : Nat := 8380417

/-- x mod q, for x < 2q. The top nine bits of t are equal, and 511 * 8396818 / 2^9 is q. -/
proc csub (x : u32) : u32 {
  let t : u32 := x -% q;
  return t +% (((t >> 23) * 8396818) >> 9);
}
/-- p mod q, for p < 2^49. -/
proc redq (p : u64) : u32 {
  let a : u32 := p >> 18;
  let m : u64 := a * 268697824;
  let h : u32 := m >> 33;
  return csub(p - h * q);
}
proc addq (a : u32) (b : u32) : u32 { return csub(a + b); }
proc subq (a : u32) (b : u32) : u32 { return csub(a + q - b); }
proc mulq (a : u32) (b : u32) : u32 {
  let p : u64 := a * b;
  return redq(p);
}
proc rd14 (w : pub u32) : u16 { return ((w * 1513306145824 + 140737488355328) >> 48) % 45056; }
/-- 2^(16 - s) - 1 if a = b, else 0, for a, b < 2^s. -/
proc ones (a b : u16) (s : pub u64) : u16 { return ((a ^ b) -% 1) >> s; }

proc load32 (s : u8[4]) : u32 { return s[0] + (s[1] << 8) + (s[2] << 16) + (s[3] << 24); }
proc load64 (s : u8[8]) : u64 { return load32(s[0 :+ 4]) + (load32(s[4 :+ 4]) << 32); }
proc store32 (s : mut u8[4]) (x : u64) {
  for i in 0..4 { s[i] := low8(x >> (8 * i)); }
}

proc vzero (a : mut u32[]) { for i in 0..len(a) { a[i] := 0; } }
proc vcopy (a : mut u32[]) (b : u32[]) { for i in 0..len(a) { a[i] := b[i]; } }
proc vadd (a : mut u32[]) (b : u32[]) { for i in 0..len(a) { a[i] := addq(a[i], b[i]); } }
proc vsub (a : mut u32[]) (b : u32[]) { for i in 0..len(a) { a[i] := subq(a[i], b[i]); } }
/-- a := x - a modulo q. -/
proc vfrom (a : mut u32[]) (x : u32) { for i in 0..len(a) { a[i] := subq(x, a[i]); } }
/-- 1 if lo <= a[i] < hi everywhere. -/
proc vin (a : pub u32[]) (lo : pub u32) (hi : pub u32) : u64 {
  let ok : u64 := 1;
  for i in 0..len(a) { if a[i] < lo || hi <= a[i] { ok := 0; } }
  return ok;
}
proc bzero (a : mut u8[]) { for i in 0..len(a) { a[i] := 0; } }
proc bcopy (a : mut u8[]) (b : u8[]) { for i in 0..len(a) { a[i] := b[i]; } }
/-- 1 if the strings are equal. -/
proc same (a : u8[]) (b : u8[]) : u64 {
  let d : u8 := 0;
  for i in 0..len(a) { d := d | (a[i] ^ b[i]); }
  return d == 0;
}
end Threshold.Code
