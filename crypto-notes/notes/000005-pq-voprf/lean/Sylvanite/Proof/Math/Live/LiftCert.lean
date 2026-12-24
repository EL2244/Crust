import Sylvanite.Proof.Math.Live.LiftSearch
import Sylvanite.Proof.Math.Primes.Cat3
/-! The constants of the lift certificate. Written by tools/gen/lift_certs.py. -/
namespace Sylvanite.Live.Lift
open PrimeCert

def y256 : ℕ := 5607268380398603563692998728682827187689449042171585206362771577282639829668190420105123846467229022911606127167240307415523270585641896730387363898812489274114541262577569343495421411535977055650005
/-- The nonzero coefficients of `t_256` with their exponents. -/
def T256 : List (ℤ × ℕ) := [(6, 0), (1, 1), (-1, 13), (-1, 85), (-1, 221), (-1, 233)]

theorem mean256 : mean Cat3.p y256 T256 = some 41 := by decide +kernel
theorem cross256_zero : crossSum Cat3.p y256 T256 0 1 = some 17409 := by decide +kernel
theorem cross256_128 : crossSum Cat3.p y256 T256 128 1 = some 8405 := by decide +kernel

end Sylvanite.Live.Lift
