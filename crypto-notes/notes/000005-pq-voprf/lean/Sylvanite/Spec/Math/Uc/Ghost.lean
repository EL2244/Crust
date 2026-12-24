import Sylvanite.Spec.Uc.Forger
import Sylvanite.Spec.Lemmas.Math.Uc.DefsMore
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Lemmas.Math.Sampler.BasicMore
/-!
Helpers for the worlds between the first hybrid and the forger: the tools of an `Aux` and the count `nTest` of tests
of candidates.
-/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O]
  [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} (U : Aux P)
def Aux.tools : Tools Q A F Leak := ⟨U.again, U.ratio, U.okLens, U.relen, U.relenFin⟩

variable (n m : ℕ)
/-- The tests of candidates. -/
def nTest (n qH qF m : ℕ) : ℕ := qH * (2 * m + 1) + qF * n

end Sylvanite.Final.Uc
