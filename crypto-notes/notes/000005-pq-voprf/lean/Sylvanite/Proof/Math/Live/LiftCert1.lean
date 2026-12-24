import Sylvanite.Proof.Math.Live.LiftCert
/-! Written by tools/gen/lift_certs.py. -/
namespace Sylvanite.Live.Lift
open PrimeCert

theorem cross256_32 : crossSum Cat3.p y256 T256 32 8 = some 67372 := by
  decide +kernel
theorem cross256_40 : crossSum Cat3.p y256 T256 40 8 = some 67240 := by
  decide +kernel
theorem cross256_48 : crossSum Cat3.p y256 T256 48 8 = some 67244 := by
  decide +kernel
theorem cross256_56 : crossSum Cat3.p y256 T256 56 8 = some 67240 := by
  decide +kernel

end Sylvanite.Live.Lift
