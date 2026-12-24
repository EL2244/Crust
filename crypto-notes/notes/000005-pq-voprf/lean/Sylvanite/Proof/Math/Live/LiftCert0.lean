import Sylvanite.Proof.Math.Live.LiftCert
/-! Written by tools/gen/lift_certs.py. -/
namespace Sylvanite.Live.Lift
open PrimeCert

theorem cross256_0 : crossSum Cat3.p y256 T256 0 8 = some 76388 := by
  decide +kernel
theorem cross256_8 : crossSum Cat3.p y256 T256 8 8 = some 67372 := by
  decide +kernel
theorem cross256_16 : crossSum Cat3.p y256 T256 16 8 = some 67384 := by
  decide +kernel
theorem cross256_24 : crossSum Cat3.p y256 T256 24 8 = some 67244 := by
  decide +kernel

end Sylvanite.Live.Lift
