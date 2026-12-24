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
/-- HintBitPack of [HighBits(r) != w1]; 1 if the weight is at most 55 and UseHint gives w1. -/
proc hints (y : mut pub u8[61]) (r w1 : pub u32[1536]) : u64 {
  bzero(y);
  let n : u64 := 0;
  let ok : u64 := 1;
  for i in 0..6 {
    for j in 0..256 {
      let x : u32 := r[256 * i + j];
      let u : u32 := (x + 261887) / 523776;
      let w : u32 := w1[256 * i + j];
      if u % 16 != w {
        if n < 55 { y[n] := j; }
        n := n + 1;
        if u * 523776 < x { if (u + 1) % 16 != w { ok := 0; } } else { if (u + 15) % 16 != w { ok := 0; } }
      }
    }
    if n <= 55 { y[55 + i] := n; } else { ok := 0; }
  }
  return ok;
}
/-- z := z + o_k. -/
proc shift (z : mut pub u32[1280]) (k : pub u64) {
  let i : u64 := k & 255;
  if k & 256 == 0 { z[i] := addq(z[i], 1); } else { z[i] := subq(z[i], 1); }
  let j : u64 := 256 + (k >> 9);
  z[j] := addq(z[j], 1);
}
/-- Assemble on the sum z of the first components; 1 if the tests of the verifier pass. -/
proc assemble (sig : mut pub u8[3309]) (z : mut pub u32[1280]) (A : pub u32[7680]) (pk : pub u8[1952]) (ct : pub u8[48])
    (c : pub u32[256]) (w1 : pub u32[1536]) (k : pub u64) : u64 {
  local t : pub u32[1536];
  local r : pub u32[1536];
  shift(z, k);
  unpack(t, pk[32 :+ 1920], 10);
  for n in 0..1536 { t[n] := 8192 * t[n]; }
  back(r, A, z, c, t);
  let ok : u64 := hints(sig[3248 :+ _], r, w1);
  vfrom(z, 524288);
  ok := ok & vin(z, 197, 1048380);
  if ok == 1 {
    bcopy(sig[0 :+ 48], ct);
    pack(sig[48 :+ 3200], z, 20);
  }
  return ok;
}
end Threshold.Code
