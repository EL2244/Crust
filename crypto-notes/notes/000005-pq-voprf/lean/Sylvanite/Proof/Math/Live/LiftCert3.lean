import Sylvanite.Proof.Math.Live.LiftCert
/-! Written by tools/gen/lift_certs.py. -/
namespace Sylvanite.Live.Lift
open PrimeCert

theorem cross256_96 : crossSum Cat3.p y256 T256 96 8 = some 67240 := by
  decide +kernel
theorem cross256_104 : crossSum Cat3.p y256 T256 104 8 = some 67244 := by
  decide +kernel
theorem cross256_112 : crossSum Cat3.p y256 T256 112 8 = some 67240 := by
  decide +kernel
theorem cross256_120 : crossSum Cat3.p y256 T256 120 8 = some 67244 := by
  decide +kernel

end Sylvanite.Live.Lift
