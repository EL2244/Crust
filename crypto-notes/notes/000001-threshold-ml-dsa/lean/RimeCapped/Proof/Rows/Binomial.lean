import RimeCapped.Proof.Rows.BinomialBound
/-! # The levels and rates of the key check -/
namespace RimeCapped.Rows
open Real Finset Num

/-- The exponent and an upper bound for the mean rate above level z. -/
def slack (r : Ints) (z : ℕ) : ℚ := r.nr / 2 ^ 16 - r.chi * (r.square z / 2 ^ 24)
def meanUp (r : Ints) (z : ℕ) : ℚ := 2 * expUp (slack r z) / (r.fm / 2 ^ r.fe)
theorem meanRate_le {r : Ints} (t : Tests r) (z : ℕ) (hf : 0 < r.fm) (h : slack r z < 2 ^ 64) :
    meanRate (r.row t) ((r.row t).level z) ≤ meanUp r z := by
  have f0 : (0 : ℝ) < r.fm / 2 ^ r.fe := by positivity
  have e : (r.nr / 2 ^ 16 - log (r.fm / 2 ^ r.fe) - r.chi * √(r.square z / 2 ^ 24) ^ 2 : ℝ) = slack r z - log (r.fm / 2 ^ r.fe) := by
    rw [sq_sqrt (by positivity), slack]; push_cast; ring
  have k := exp_le_expUp h
  show 2 * exp (r.nr / 2 ^ 16 - log (r.fm / 2 ^ r.fe) - r.chi * √(r.square z / 2 ^ 24) ^ 2) ≤ _
  rw [e, exp_sub, exp_log f0, meanUp]
  push_cast
  rw [mul_div_assoc]
  gcongr

/-- The test of one level. -/
def LevelOk (r : Ints) (z : ℕ) : Prop := let p := r.picked.rates.getD z 0; let c := r.counts.getD z 0
  r.square z ≤ r.square (z + 1) ∧ 0 < p ∧ p ≤ 1 ∧ c < 2 ^ 32 ∧ r.nc < 2 ^ 32 ∧ 0 < r.fm ∧ slack r z < 2 ^ 64 ∧
    tailUp r.nc c p * min 1 (meanUp r z / p) ≤ 1 / 2 ^ 130
instance (r : Ints) (z : ℕ) : Decidable (LevelOk r z) := by unfold LevelOk; infer_instance
theorem levels_ok : ∀ r ∈ rows, ∀ z < 40, LevelOk r z := by decide +kernel
theorem top_ok : ∀ r ∈ rows, 0 < r.fm ∧ slack r 40 < 2 ^ 64 ∧ 8 * r.Qa * (2 ^ 130 * meanUp r 40) ≤ 1 / 2 ^ 126 := by decide +kernel

theorem levels : Levels := by
  intro r hr t n f ρ κ z hz
  obtain ⟨h1, p0, p1, hc, hn, hf, hs, h⟩ := levels_ok r hr z hz
  have m := meanRate_le t z hf hs
  have b := binomial_le_tailUp hc hn p0.le p1
  have h' := (Rat.cast_le (K := ℝ)).2 h
  have p0' : (0 : ℝ) < (r.picked.rates.getD z 0 : ℚ) := by exact_mod_cast p0
  have p1' : ((r.picked.rates.getD z 0 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast p1
  refine ⟨sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast h1) (by positivity)), p0', p1', ?_⟩
  push_cast at h'
  refine le_trans (mul_le_mul b (min_le_min_left _ (div_le_div_of_nonneg_right m p0'.le)) (le_min zero_le_one ?_) ?_) h'
  · exact div_nonneg (by unfold meanRate; positivity) p0'.le
  · exact (binomial_nonneg _ _ p0'.le p1').trans b

theorem top : Top := by
  intro r hr t
  obtain ⟨hf, hs, h⟩ := top_ok r hr
  have m := meanRate_le t 40 hf hs
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  refine le_trans ?_ h'
  show 8 * (r.Qa : ℝ) * (2 ^ 130 * meanRate (r.row t) ((r.row t).level 40)) ≤ _
  gcongr
end RimeCapped.Rows
