import Sylvanite.Spec.Lemmas.Math.Quantum.Wp
import Sylvanite.Spec.Lemmas.Math.Oracle.Bets
/-!
The basis sign flip `flip`, and `dephase`: for `Eff f`, summing `f` over a measurement's outcome projections equals
its average over uniformly random per-outcome sign flips.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {B : Type} {β : Type}

/-- Multiplies basis state `b` by the sign `θ b`. -/
noncomputable def flip (θ : B → Bool) : Lin B where
  toFun ψ b := if θ b then -ψ b else ψ b
  map_add' ψ φ := by funext b; cases h : θ b <;> simp [h, add_comm]
  map_smul' c ψ := by funext b; cases h : θ b <;> simp [h]

theorem flip_apply (θ : B → Bool) (ψ : Vec B) (b) : flip θ ψ b = if θ b then -ψ b else ψ b := rfl

variable [Fintype B]

theorem Eff.half {f : Vec B → ℝ≥0∞} (hf : Eff f) (u v : Vec B) :
    (Sylvanite.Ex (PMF.uniformOfFintype Bool) fun t => f (if t then u - v else u + v)) = f u + f v := by
  simp only [Sylvanite.Ex, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool,
    if_true, Bool.false_eq_true, if_false, ← mul_add, Nat.cast_ofNat]
  rw [add_comm, hf.par, ← mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem dephase_aux [Fintype β] [DecidableEq β] (g : B → β) {f : Vec B → ℝ≥0∞} (hf : Eff f) (ψ)
    (s : Finset β) :
    ∑ b ∈ s, f (proj (fun x => g x = b) ψ) = Ex (PMF.uniformOfFintype (β → Bool)) fun θ =>
      f (flip (fun x => θ (g x)) (proj (fun x => g x ∈ s) ψ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : proj (fun x => g x ∈ (∅ : Finset β)) ψ = 0 := by funext x; simp [proj_apply]
    simp only [this, map_zero, hf.zero, ex_const, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Bets.Ex_uniform_update (M := fun _ => Bool) a
      (fun θ => f (flip (fun x => θ (g x)) (proj (fun x => g x ∈ insert a s) ψ))), Bets.Ex_comm,
      add_comm, ← ex_const (PMF.uniformOfFintype (β → Bool)) (f _), ← ex_add]
    refine ex_congr _ fun θ _ => ?_
    rw [← hf.half]
    refine ex_congr _ fun t _ => congrArg f ?_
    funext x
    by_cases e : g x = a
    · cases t <;> simp [flip_apply, proj_apply, e, ha]
    · by_cases e' : g x ∈ s <;> cases t <;> simp [flip_apply, proj_apply, e, e']

/-- A measurement whose outcome is dropped is a random sign for each outcome. -/
theorem dephase [Fintype β] [DecidableEq β] (g : B → β) {f : Vec B → ℝ≥0∞} (hf : Eff f) (ψ) :
    ∑ b, f (proj (fun x => g x = b) ψ) =
      Ex (PMF.uniformOfFintype (β → Bool)) fun θ => f (flip (fun x => θ (g x)) ψ) := by
  have : proj (fun x => g x ∈ Finset.univ) ψ = ψ := by funext x; simp [proj_apply]
  rw [dephase_aux g hf, this]

end Sylvanite.Quantum
