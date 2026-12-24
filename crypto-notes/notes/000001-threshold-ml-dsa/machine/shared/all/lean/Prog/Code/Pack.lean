import Prog.Code.Arith
/-! Values of c bits as bytes, low bits first, for c <= 32. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Lang.Notation

proc pack (o : mut u8[]) (a : u32[]) (c : pub u64) {
  let acc : u64 := 0;
  for i in 0..len(a) {
    acc := acc + (a[i] << ((i * c) & 7));
    for p in (i * c) >> 3 .. ((i + 1) * c) >> 3 {
      o[p] := low8(acc);
      acc := acc >> 8;
    }
  }
}
proc unpack (a : mut u32[]) (o : u8[]) (c : pub u64) {
  let acc : u64 := 0;
  for i in 0..len(a) {
    for p in (i * c + 7) >> 3 .. ((i + 1) * c + 7) >> 3 { acc := acc + (o[p] << (8 * p - i * c)); }
    a[i] := acc & ((1 << c) - 1);
    acc := acc >> c;
  }
}
end Threshold.Code
