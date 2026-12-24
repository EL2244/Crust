import LowerBounds.Joint.Witness.Stock

/-! # The premises of the mean pair and of induced parts can be met

* `pair_equality`: the conversion from XOR shares has `ν = n b` calls for its one pair and meets the box form with equality.
* `sign_leans`: a fair sign that passes on `-1` has the induced part 1, and `1 ≤ 2 ln 2`. At the key 1 its response
  on a pass is 0, so it also meets the two premises under which the parts sum to the key. -/

open Finset Matrix

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Witness

theorem allCalls_cot {n b q : ℕ} : ∀ l : List (Fin n × Fin b), allCalls (cotSteps n b q l) = l.length
  | [] => rfl
  | j :: l => by
    have := allCalls_cot (q := q) l
    simp only [cotSteps] at this
    simp [cotSteps, allCalls, this, add_comm]

theorem pair_equality (n b q : ℕ) [NeZero q] (hn : 0 < n) :
    ∑ κ, (convert n b q).key κ * allCalls ((convert n b q).steps κ) = (n * b : ℝ) * ((2 : ℕ) * ((2 : ℕ) - 1) / 2) ∧
    ∑ p : Fin 2, (2 : ℝ) ^ (((n * b : ℝ) - p * (n * b) * Real.logb 2 (2 : ℕ)) / n) = (2 ^ b - 1) + 2 := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨by simp [convert, allCalls_cot]; norm_num, ?_⟩
  simp [Fin.sum_univ_two, mul_div_cancel_left₀ _ n0]; ring

theorem sign_leans : let x : Bool → Fin 1 → ℝ := fun v _ => if v then 1 else -1
    let acc : (Unit → Bool) → ℝ := fun ω => if ω () then 0 else 1
    (uniformInputs Unit Bool).mean acc = 1 / 2 ∧
    (∀ θ, ∑ v, (uniformInputs Unit Bool).p () v * Real.exp (θ ⬝ᵥ x v) ≤ Real.exp (θ ⬝ᵥ (1 : Matrix _ _ ℝ) *ᵥ θ / 2)) ∧
    (∀ u : Fin 1 → ℝ, (uniformInputs Unit Bool).mean (fun ω => acc ω * (u ⬝ᵥ (x (ω ()) + fun _ => 1))) = 0) ∧
    ∀ u : Fin 1 → ℝ, (uniformInputs Unit Bool).mean (fun ω => acc ω * (u ⬝ᵥ u)) = 0 → u = 0 := by
  have e : ∀ f : (Unit → Bool) → ℝ, (uniformInputs Unit Bool).mean f = (f (fun _ => true) + f fun _ => false) / 2 := fun f => by
    rw [Inputs.mean, ← (Equiv.funUnique Unit Bool).symm.sum_comp]
    simp only [Fintype.sum_bool, Inputs.wt, uniformInputs, univ_unique, prod_singleton, Fintype.card_bool]
    show _ * f (fun _ => true) + _ * f (fun _ => false) = _
    push_cast; ring
  refine ⟨by simp [e], fun θ => ?_, fun u => by simp [e, dotProduct], fun u => by simp [e]⟩
  have := Real.cosh_le_exp_half_sq (θ 0)
  rw [Real.cosh_eq] at this
  simp [uniformInputs, dotProduct, sq] at this ⊢
  linarith

end LowerBounds.Joint.Witness
