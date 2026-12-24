import Glaze.Families.Proof.Cells

/-! # The mass of a history -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Families

open Finset Glaze.Lasting
open scoped Classical

variable {Pair Col Digit : Type} [Fintype Pair] [Fintype Col] [Fintype Digit] [Fintype (Pair → Col → Digit)]
  (J : Pair → Finset Col)
  (σ : List Bool → Test Pair Col Digit)

theorem marked_play (Δ : Pair → Col → Digit) (t : ℕ) (s : State Pair Col Digit) : s.marked ⊆ (play σ Δ s t).marked := by
  induction t generalizing s with
  | zero => exact subset_rfl
  | succ t ih => exact (marked_step σ Δ s).trans (ih _)

theorem sum_play (Δ : Pair → Col → Digit) (u : State Pair Col Digit) (hu : ∀ p, (J p).Nonempty → p ∉ u.marked) (t : ℕ)
    (s : State Pair Col Digit) : ∑ δ ∈ cell J s.fits, ind (play σ (mix J δ Δ) s t = u) =
      ind ((stepOff J σ Δ)^[t] s = u) * #(cell J u.fits) := by
  induction t generalizing s with
  | zero =>
    by_cases e : s = u
    · subst e; simp [play, ind]
    · simp [play, ind, e]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ← ih]
    exact sum_test J σ (fun δ s' => ind (play σ (mix J δ Δ) s' t = u)) fun e δ => ind_neg fun h =>
      hu _ e (h ▸ marked_play σ _ t _ (Set.mem_insert _ _))

theorem off_congr {Δ Δ' : Pair → Col → Digit} (h : ∀ p, ∀ c ∉ J p, Δ p c = Δ' p c) : stepOff J σ Δ = stepOff J σ Δ' := by
  funext s
  by_cases hp : (σ s.verdicts).pair ∈ s.marked
  · rw [off_marked J σ _ hp, off_marked J σ _ hp]
  have e : Fits J (σ s.verdicts) Δ s ↔ Fits J (σ s.verdicts) Δ' s := forall_congr' fun c => by
    split_ifs with hc
    · rfl
    · rw [h _ c hc]
  by_cases ho : Fits J (σ s.verdicts) Δ s
  · rw [off_pass J σ hp ho, off_pass J σ hp (e.1 ho)]
  · rw [off_fail J σ hp ho, off_fail J σ hp (mt e.2 ho)]

/-- The share of a cell among all values. -/
theorem card_cell_real [Nonempty Digit] (G : Pair → Col → Finset Digit) : (#(cell J G) : ℝ) =
    Fintype.card (Pair → Col → Digit) * ∏ p, ∏ c ∈ J p, (#(G p c) / Fintype.card Digit : ℝ) := by
  have hD : (Fintype.card Digit : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [card_cell, ← card_univ (α := Pair → Col → Digit), ← cell_univ J, card_cell]
  push_cast
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [← prod_ite_mem_eq (s := J p), ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  split_ifs
  · rw [card_univ]; field_simp
  · rw [mul_one]

theorem massClaim : MassClaim := by
  intro V f n b t σ J off
  refine ⟨fun Δ Δ' h => by simp only [off, off_congr J σ h], fun s hs => ?_⟩
  have hC : (0 : ℝ) < Fintype.card (Digits V f n b) := by exact_mod_cast Fintype.card_pos
  have main : chance (fun Δ : Digits V f n b => play σ Δ start t = s) =
      chance (off · = s) * ∏ p, ∏ c ∈ J p, (#(s.fits p c) / 2 ^ b : ℝ) := by
    have h := sum_mix J fun Δ : Digits V f n b => ind (play σ Δ start t = s)
    have e : ∀ Δ : Digits V f n b, ∑ δ, ind (play σ (mix J δ Δ) start t = s) = ind (off Δ = s) * #(cell J s.fits) := fun Δ => by
      rw [← sum_play J σ Δ s hs t start]
      exact sum_congr (cell_univ J).symm fun _ _ => rfl
    rw [sum_congr rfl fun Δ _ => e Δ, ← sum_mul, card_cell_real, nsmul_eq_mul] at h
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [chance_eq, chance_eq, div_mul_eq_mul_div, div_left_inj' hC.ne']
    refine mul_left_cancel₀ hC.ne' ?_
    rw [← h]
    ring
  refine ⟨main, fun hk => ?_⟩
  rw [main, div_eq_mul_inv, mul_comm b, pow_mul', ← inv_pow, ← prod_pow_eq_pow_sum]
  congr 1
  refine prod_congr rfl fun p _ => ?_
  rw [← prod_const]
  refine prod_congr rfl fun c hc => ?_
  rw [(mem_filter.1 (hk p hc)).2, Nat.cast_one, one_div]

end Glaze.Families

end
