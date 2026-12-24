import Gyre.Online.Proof.Plan
/-! # The first value that fails a test, among many draws -/
noncomputable section
namespace DealtWrap
open Classical
open Common hiding law
open Gyre.Online (Closed law_pure law_bind law_map law_sample)
open LowerBounds.Exact (law)
open scoped ENNReal
variable {α β : Type} (p : PMF α) (P : α → Prop) (g : α → β) (z : β) {φ : β → ℝ≥0∞}

/-- The image of the first draw that fails `P`, among `n`, or `z`. -/
def firstFail (n : ℕ) : Closed β := (·.getD z) <$> firstSome (sample p >>= fun v => pure (if P v then none else some (g v))) n

theorem first_succ (φ : β → ℝ≥0∞) (n : ℕ) : mean (law (firstFail p P g z (n + 1))) φ =
    mean p fun v => if P v then mean (law (firstFail p P g z n)) φ else φ (g v) := by
  rw [firstFail, firstFail, firstSome, law_map, law_map, law_bind, law_bind, law_sample, PMF.bind_bind, mean_map, mean_bind]
  refine congrArg _ (funext fun v => ?_)
  simp only [law_pure, PMF.pure_bind]
  split_ifs
  · rw [mean_map]; rfl
  · simp only [Option.elim_some, law_pure, mean_pure, Option.getD_some]

theorem first_near (hφ : ∀ v, φ v ≤ 1) (n : ℕ) : mean (law (firstFail p P g z (n + 1))) φ ≤
    mean (law (firstFail p P g z n)) φ + mean p (fun v => ind (P v)) ^ n := by
  induction n with
  | zero => exact (mean_le_one _ hφ).trans (by rw [pow_zero]; exact le_add_self)
  | succ n ih =>
    rw [pow_succ']
    generalize mean p (fun v => ind (P v)) ^ n = e at ih ⊢
    rw [first_succ p P g z φ (n + 1)]
    conv_rhs => rw [first_succ p P g z φ n, ← mean_mul_const, ← mean_add]
    refine mean_mono _ fun v _ => ?_
    split_ifs with h
    · rw [ind_pos h, one_mul]; exact ih
    · exact le_self_add

/-- The failing part of one draw, against the loop. -/
theorem failing_part (hφ : ∀ v, φ v ≤ 1) (n : ℕ) : (mean p fun v => if P v then 0 else φ (g v)) ≤
    (1 - mean p fun v => ind (P v)) * mean (law (firstFail p P g z n)) φ + mean p (fun v => ind (P v)) ^ n := by
  set U := mean p fun v => if P v then 0 else φ (g v) with hU
  set a := mean p fun v => ind (P v) with ha
  have a1 : a ≤ 1 := mean_ind_le_one _ _
  have U1 : U ≤ 1 := mean_le_one _ fun v => by split_ifs <;> simp [hφ]
  suffices h : U ≤ (1 - a) * mean (law (firstFail p P g z n)) φ + a ^ n * U from
    h.trans (add_le_add le_rfl (mul_le_of_le_one_right' U1))
  induction n with
  | zero => simp
  | succ n ih =>
    have e : mean (law (firstFail p P g z (n + 1))) φ = a * mean (law (firstFail p P g z n)) φ + U := by
      rw [first_succ, ha, hU, ← mean_mul_const, ← mean_add]
      exact congrArg _ (funext fun v => by split_ifs with h <;> simp [ind, h])
    rw [e, pow_succ]
    calc U = a * U + (1 - a) * U := by rw [← add_mul, add_tsub_cancel_of_le a1, one_mul]
      _ ≤ a * ((1 - a) * mean (law (firstFail p P g z n)) φ + a ^ n * U) + (1 - a) * U :=
          add_le_add (mul_le_mul' le_rfl ih) le_rfl
      _ = _ := by ring
end DealtWrap
