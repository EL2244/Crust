import RimeCapped.Proof.Any.Rows.LevelsCheckA
import RimeCapped.Proof.Any.Rows.LevelsCheckB
import RimeCapped.Proof.Any.Rows.LevelsCheckC
/-! # The levels and rates of the check on rests -/
namespace RimeCapped.Any.Rows
open Real Finset RimeCapped.Num RimeCapped.Rows

theorem levels_ok : ∀ r ∈ rows, levelsOk r = true := fun r hr => by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
  have e' : rows[i]? = some r := by rw [List.getElem?_eq_getElem hi, e]
  have all : ∀ i < 19, rows[i]?.all levelsOk = true := fun i hi => by
    interval_cases i
    exacts [levelsOk_1, levelsOk_2, levelsOk_3, levelsOk_4, levelsOk_5, levelsOk_6, levelsOk_7, levelsOk_8, levelsOk_9, levelsOk_10,
      levelsOk_11, levelsOk_12, levelsOk_13, levelsOk_14, levelsOk_15, levelsOk_16, levelsOk_17, levelsOk_18, levelsOk_19]
  have := all i hi
  rwa [e'] at this
/-- A lower bound on the last level. -/
def topDown (r : Ints) : ℚ := levelBy sqrtDown (sqrtDown r.rounding) r 40
theorem top_ok : ∀ r ∈ rows, (r.nc < 2 ^ 32 ∧ 0 < r.fm ∧ r.nr < 2 ^ 64) ∧ 0 ≤ topDown r ∧
    (r.shape.N - r.T + 1 : ℕ) * (2 ^ r.shape.ℓ * (8 * r.Qa * (2 ^ 130 * meanUp r (topDown r)))) ≤ 1 / 2 ^ 126 := by decide +kernel

theorem levels : Levels := by
  intro r hr t n f ρ κ z hz
  have k := levels_ok r hr
  simp only [levelsOk, fix_eq, List.all_eq_true, List.mem_range] at k
  replace k := k z hz
  simp only [levelOk, fix_eq, decide_eq_true_eq] at k
  obtain ⟨h1, p0, p1, hc, x0, h⟩ := k
  obtain ⟨⟨hn, hf, hs⟩, -⟩ := top_ok r hr
  have m := meanRate_le t x0 (level_mem t z).1 hf hs
  have b := binomial_le_tailUp hc hn p0.le p1
  have h' := (Rat.cast_le (K := ℝ)).2 h
  have p0' : (0 : ℝ) < (r.picked.rates.getD z 0 : ℚ) := by exact_mod_cast p0
  have p1' : ((r.picked.rates.getD z 0 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast p1
  refine ⟨(level_mem t z).2.trans (((Rat.cast_le (K := ℝ)).2 h1).trans (level_mem t (z + 1)).1), p0', p1', ?_⟩
  push_cast at h'
  refine le_trans (mul_le_mul b (min_le_min_left _ (div_le_div_of_nonneg_right m p0'.le)) (le_min zero_le_one ?_) ?_) h'
  · exact div_nonneg (by unfold meanRate; positivity) p0'.le
  · exact (binomial_nonneg _ _ p0'.le p1').trans b

theorem top : Top := by
  intro r hr t
  obtain ⟨⟨-, hf, hs⟩, x0, h⟩ := top_ok r hr
  have m := meanRate_le t x0 (level_mem t 40).1 hf hs
  have h' := (Rat.cast_le (K := ℝ)).2 h
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] at h'
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left m (pow_pos two_pos 130).le) ?_) (pow_pos two_pos _).le) (Nat.cast_nonneg _)) h'
  exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
end RimeCapped.Any.Rows
