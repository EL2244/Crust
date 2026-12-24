import Prog.Code.Ntt
/-! Parts of Pick, the search over the offsets, in constant time: the score of rows, and the rounded rows of A that it reads. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Lang.Notation

/-- max(0, |a mod± 1024| - 331)^2 for x = a + 512. -/
proc term (x : u16) : u16 {
  let t : u16 := x <<% 6;
  let m : u16 := 0 -% (t >> 15);
  let a : u16 := ((t ^ m) -% m) >> 6;
  let d : u16 := 181 -% a;
  let f : u16 := d & ((d >> 15) -% 1);
  return f * f;
}
/-- The score of two rows. -/
proc half (b : u16[512]) (e : u16[1024]) : u32 {
  let lo : u16 := 0;
  let hi : u16 := 0;
  for j in 0..256 {
    let g : u16 := term(b[j] +% e[j]) + term(b[256 + j] +% e[768 + j]);
    lo := lo +% g;
    hi := hi + (g >> 8);
  }
  let r : u16 := lo -% (hi <<% 8);
  return 256 * hi + r;
}
/-- The rounded coefficients of a, -a, a, from the transform of a. Those of X^k a start at place 512 - k. -/
proc extend (e : mut pub u16[768]) (ah : pub u32[256]) {
  local a : pub u32[256];
  vcopy(a, ah);
  intt(a);
  for j in 0..256 {
    let r : u16 := rd14(a[j]);
    e[j] := r;
    e[256 + j] := rd14(subq(0, a[j]));
    e[512 + j] := r;
  }
}
/-- Four rows for column 0 of A, then four for column 1. -/
proc offsets (e : mut pub u16[6144]) (A : pub u32[4096]) {
  for r in 0..4 {
    extend(e[768 * r :+ _], A[1024 * r :+ _]);
    extend(e[3072 + 768 * r :+ _], A[1024 * r + 256 :+ _]);
  }
}
end Threshold.Code
