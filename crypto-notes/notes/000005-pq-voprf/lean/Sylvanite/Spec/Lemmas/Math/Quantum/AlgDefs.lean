import Sylvanite.Spec.Lemmas.Math.Quantum.Block
import Sylvanite.Spec.Math.Quantum.Split
import Sylvanite.Spec.Lemmas.Eqns.Spec.Quantum
/-!
Norm-preserving families satisfy ∑ K†K = 1; the start state is a unit vector; work-register instructions and
measurements preserve total squared norm.
-/
open ENNReal Matrix
namespace Sylvanite
set_option linter.unusedSectionVars false

namespace Quantum

theorem sum_conj_mul_of_nsq {B β : Type} [Fintype B] [DecidableEq B] [Fintype β] (K : β → Lin B)
    (h : ∀ ψ, ∑ b, nsq (K b ψ) = nsq ψ) :
    ∑ b, (LinearMap.toMatrix' (K b))ᴴ * LinearMap.toMatrix' (K b) = 1 := by
  have hn : ∀ φ : B → ℂ, ((∑ w, ‖φ w‖ ^ 2 : ℝ) : ℂ) = star φ ⬝ᵥ φ := fun φ => by
    simp [dotProduct, Complex.conj_mul']
  set A := ∑ b, (LinearMap.toMatrix' (K b))ᴴ * LinearMap.toMatrix' (K b) - 1 with hA
  have h0 : ∀ ψ : B → ℂ, star ψ ⬝ᵥ A *ᵥ ψ = 0 := fun ψ => by
    have := h ψ
    simp only [nsq_eq_ofReal] at this
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at this
    have := congrArg (fun x : ℝ => (x : ℂ)) this
    simp only [Complex.ofReal_sum (s := Finset.univ) (f := fun b => ∑ w, ‖K b ψ w‖ ^ 2), hn] at this
    rw [hA, sub_mulVec, one_mulVec, dotProduct_sub, ← this, sum_mulVec, dotProduct_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, LinearMap.toMatrix'_mulVec]
  have hd : ∀ i, A i i = 0 := fun i => by
    simpa [dotProduct, Pi.single_apply] using h0 (Pi.single i 1)
  rw [← sub_eq_zero, ← hA]
  ext i j
  have e₁ := h0 (Pi.single i 1 + Pi.single j 1)
  have e₂ := h0 (Pi.single i 1 + Pi.single j Complex.I)
  simp [mulVec_add, Pi.star_single, hd] at e₁ e₂
  simp only [Matrix.zero_apply]
  linear_combination (1 / 2 : ℂ) * e₁ - Complex.I / 2 * e₂ + (A i j - A j i) / 2 * Complex.I_mul_I

variable {Q β : Type} {R : Q → Type}
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
theorem sum_sq_start (M : Reg Q) : ∑ b, ‖start R M b‖ ^ 2 = 1 := by
  classical
  rw [Fintype.sum_prod_type, ← M.init.2]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single fun _ => none] <;> simp +contextual [start]

variable {M : Reg Q}
theorem nsq_onW (I : Instr M.W) (ψ : Vec (Bas R M)) : ∑ j, nsq (onW (I.K j) ψ) = nsq ψ := by
  simp only [nsq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  congr 1
  simp only [Fintype.sum_prod_type_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun db _ => I.sum_sq fun w => ψ (w, db)

open Classical in
theorem nsq_meas (g : Part R → β) (L : Log Q R) (ψ : Vec (Bas R M)) :
    ∑ i : (Finset.univ.image fun db : Db R M => g (view L db)),
      nsq (proj (fun b => g (view L b.2) = i.1) ψ) = nsq ψ := by
  simp only [nsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single ⟨g (view L b.2), by simp⟩]
  · simp [proj]
  · intro i _ hi
    have : g (view L b.2) ≠ i.1 := fun e => hi (Subtype.ext e.symm)
    simp [proj, this]
  · simp

end Quantum
end Sylvanite
