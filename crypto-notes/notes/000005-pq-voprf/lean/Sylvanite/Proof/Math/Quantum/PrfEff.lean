import Sylvanite.Spec.Math.Quantum.PrfEffDefs
import Sylvanite.Proof.Math.Quantum.TableLaw
import Sylvanite.Proof.Math.Quantum.PrfKeysExp
/-!
Lemma for the experiments that read their table by calls: an expectation over uniform outputs and then uniform η
equals one over the whole uniform table τ.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type}
  (K : Keys S u) [DecidableEq QR] (G : Syms S u) (i : Fin u) (τ : ∀ x, EntR S u x)

variable [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)]

theorem ex_tables (f : Outs S u → Eta S u → ℝ≥0∞) :
    Ex (PMF.uniformOfFintype _) (fun Z => Ex (PMF.uniformOfFintype _) (f Z)) =
      Ex (PMF.uniformOfFintype (∀ x, EntR S u x)) fun τ => f (outsOf τ) (etaOf τ) := by
  let e : (∀ x, EntR S u x) ≃ Outs S u × Eta S u :=
    ⟨fun τ => (outsOf τ, etaOf τ), fun p => joinH p.2.1 (joinH p.2.2 p.1),
      fun τ => funext (by rintro (_ | _ | _) <;> rfl), fun p => rfl⟩
  simp only [Ex, PMF.uniformOfFintype_apply, tsum_fintype, Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type', ← ENNReal.mul_inv (by simp) (by simp), ← Nat.cast_mul,
    ← Fintype.card_prod, ← Fintype.card_congr e]
  exact (e.sum_comp fun p => (Fintype.card (∀ x, EntR S u x) : ℝ≥0∞)⁻¹ * f p.1 p.2).symm

end Sylvanite.Suite.QPrf
