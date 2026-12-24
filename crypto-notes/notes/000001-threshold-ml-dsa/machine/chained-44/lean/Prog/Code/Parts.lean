import Prog.Code.Sample
import Prog.Code.Pick
import Prog.Code.Pack
/-! Parts of signing: the transform of SampleInBall, the hint, the shift by an offset, and Assemble. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Lang.Notation

/-- The transform of SampleInBall(c~). -/
proc ballt (c : mut u32[256]) (ct : u8[48]) {
  ball(c, ct);
  ntt(c);
}
/-- HintBitPack of [HighBits(r) != w1]; 1 if the weight is at most 80 and UseHint gives w1. -/
proc hints (y : mut pub u8[84]) (r w1 : pub u32[1024]) : u64 {
  bzero(y);
  let n : u64 := 0;
  let ok : u64 := 1;
  for i in 0..4 {
    for j in 0..256 {
      let x : u32 := r[256 * i + j];
      let u : u32 := (x + 95231) / 190464;
      let w : u32 := w1[256 * i + j];
      if u % 44 != w {
        if n < 80 { y[n] := j; }
        n := n + 1;
        if u * 190464 < x { if (u + 1) % 44 != w { ok := 0; } } else { if (u + 43) % 44 != w { ok := 0; } }
      }
    }
    if n <= 80 { y[80 + i] := n; } else { ok := 0; }
  }
  return ok;
}
/-- z := z + o_k. -/
proc shift (z : mut pub u32[1024]) (k : pub u64) {
  let i : u64 := k & 255;
  if k & 256 == 0 { z[i] := addq(z[i], 1); } else { z[i] := subq(z[i], 1); }
  let j : u64 := 256 + (k >> 9);
  z[j] := addq(z[j], 1);
}
/-- Assemble on the sum z of the first components; 1 if the tests of the verifier pass. -/
proc assemble (sig : mut pub u8[2420]) (z : mut pub u32[1024]) (A : pub u32[4096]) (pk : pub u8[1312]) (ct : pub u8[48])
    (c : pub u32[256]) (w1 : pub u32[1024]) (k : pub u64) : u64 {
  local t : pub u32[1024];
  local r : pub u32[1024];
  shift(z, k);
  unpack(t, pk[32 :+ 1280], 10);
  for n in 0..1024 { t[n] := 8192 * t[n]; }
  back(r, A, z, c, t);
  let ok : u64 := hints(sig[2336 :+ _], r, w1);
  vfrom(z, 131072);
  ok := ok & vin(z, 79, 262066);
  if ok == 1 {
    bcopy(sig[0 :+ 32], ct[0 :+ 32]);
    pack(sig[32 :+ 2304], z, 18);
  }
  return ok;
}
end Threshold.Code
