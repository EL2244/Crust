import Sylvanite.Proof.Impl.FpPow
import Sylvanite.Proof.Impl.FpNew
import Sylvanite.Proof.Math.Primes.Cat3
import Meta.Num
/-! The hypotheses of fp_new_spec hold for the prime in use. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

theorem pok3 : POk num(limbs) PrimeCert.Cat3.p := by constructor <;> decide +kernel
end Sylvanite.Impl
