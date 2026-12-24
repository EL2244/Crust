import Prog.Code.Ntt
/-! Parts of Pick, the search over the offsets, in constant time: the score of rows, and the rounded rows of A that it reads. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Lang.Notation

/-- max(0, |a mod± 1024| - 390)^2 for x = a + 512. -/
proc term (x : u16) : u16 {
  let t : u16 := x <<% 6;
  let m : u16 := 0 -% (t >> 15);
  let a : u16 := ((t ^ m) -% m) >> 6;
  let d : u16 := 122 -% a;
  let f : u16 := d & ((d >> 15) -% 1);
  return f * f;
}
/-- The score of four rows. -/
proc half (b : u16[1024]) (e : u16[2560]) : u32 {
  let lo : u16 := 0;
  let hi : u16 := 0;
  for j in 0..256 {
    let g : u16 := term(b[j] +% e[j]) + term(b[256 + j] +% e[768 + j]) + term(b[512 + j] +% e[1536 + j]) + term(b[768 + j] +% e[2304 + j]);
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
/-- Eight rows for column 0 of A, then eight for column 1. -/
proc offsets (e : mut pub u16[12288]) (A : pub u32[14336]) {
  for r in 0..8 {
    extend(e[768 * r :+ _], A[1792 * r :+ _]);
    extend(e[6144 + 768 * r :+ _], A[1792 * r + 256 :+ _]);
  }
}
end Threshold.Code
