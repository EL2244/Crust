import Lang.Notation
/-! The modulus q, loads, and small helpers on arrays. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Lang.Notation

def q : Nat := 8380417

proc load32 (s : u8[4]) : u32 { return s[0] + (s[1] << 8) + (s[2] << 16) + (s[3] << 24); }
proc load64 (s : u8[8]) : u64 { return load32(s[0 :+ 4]) + (load32(s[4 :+ 4]) << 32); }
proc vzero (a : mut u32[]) { for i in 0..len(a) { a[i] := 0; } }
proc vcopy (a : mut u32[]) (b : u32[]) { for i in 0..len(a) { a[i] := b[i]; } }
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
end MlDsa.Code
