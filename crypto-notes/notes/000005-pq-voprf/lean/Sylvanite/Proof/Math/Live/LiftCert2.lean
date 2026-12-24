import Sylvanite.Proof.Math.Live.LiftCert
/-! Written by tools/gen/lift_certs.py. -/
namespace Sylvanite.Live.Lift
open PrimeCert

theorem cross256_64 : crossSum Cat3.p y256 T256 64 8 = some 67240 := by
  decide +kernel
theorem cross256_72 : crossSum Cat3.p y256 T256 72 8 = some 67244 := by
  decide +kernel
theorem cross256_80 : crossSum Cat3.p y256 T256 80 8 = some 67388 := by
  decide +kernel
theorem cross256_88 : crossSum Cat3.p y256 T256 88 8 = some 67240 := by
  decide +kernel

end Sylvanite.Live.Lift
