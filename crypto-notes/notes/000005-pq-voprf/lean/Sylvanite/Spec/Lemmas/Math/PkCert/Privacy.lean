import Sylvanite.Spec.Lemmas.Math.PkCert.KeyMore
import Sylvanite.Spec.Math.Privacy.Ideal
/-!
Defines `Good`, the key condition certified by a `KeyCert`'s constants, and derives it from `K1star` and, when `C.Fits
P`, from `Test`.
-/
namespace Sylvanite.Math.PkCert.KeyCert
variable {C : KeyCert} {P : Params}

/-- The key condition that the constants `C` certify. -/
def Good (C : KeyCert) (w : P.PkWit) : Prop :=
  Privacy.K1s C.g₀.F2 C.g₁.F2 C.g₂.F2 √C.σ₁sq C.σv w

theorem K1star.good {w : P.PkWit} (H : C.K1star w) : C.Good w := by
  refine ⟨?_, ?_, by exact_mod_cast H.normK, fun ω hω => ⟨?_, H.embV ω hω⟩⟩
  · have := H.normP
    rw [Neg.nsqV, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at this
    exact_mod_cast this
  · have := H.normV
    rw [Neg.nsqV, Fintype.sum_prod_type] at this
    exact_mod_cast this
  · have := H.embP ω hω
    rwa [Real.sq_sqrt (le_trans (by positivity) this)]

theorem Test.good (hC : C.Fits P) {w : P.PkWit} (H : C.Test w) : C.Good w := (H.k1star hC).good

end Sylvanite.Math.PkCert.KeyCert
