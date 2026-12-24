import Moulin.Live.Proof.Gap
import Moulin.Live.Proof.Figure
/-! # The gap's figures -/
noncomputable section
namespace Moulin.Live
open Common Finset Real
open scoped ENNReal

/-- The figure at one scale, from a bound on the sum of the exponents. -/
theorem gap_at (g : ℕ) (hg : 0 < g) (μ : ℝ) (hμ : 0 ≤ μ) (E T W₀ : ℝ) (k : ℕ)
    (hl : ∀ n ∈ range 8, (μ * ((1 + 1 / P) / (2 * g))) ^ 2 * spreadAt n / 2 ≤ 1)
    (hε : (∑ n ∈ range 8, (Nat.choose 7 n : ℝ) * ((μ * ((1 + 1 / P) / (2 * g))) ^ 2 * spreadAt n / 2 +
      3 / 4 * ((μ * ((1 + 1 / P) / (2 * g))) ^ 2 * spreadAt n / 2) ^ 2)) / 128 ≤ E)
    (hsum : -(μ * (T - 100)) + (11264 * E + W₀ ^ 2 * μ ^ 2 / 2 + 49 * 4100 ^ 2 * μ ^ 2 / 2) ≤ -(k * 0.6931471808))
    {D : PMF (Vec 6 ℤ)} {S slack : ℝ} {u : Vec 6 ℤ} (j : Fin 4) (hS : S ^ 2 ≤ (W₀ * P) ^ 2) (hs : slack ≤ 100)
    (hD : ProxiedSecond D S) (hu : ∀ k, |(u k : ℝ)| ≤ 4100) : gapChance g D slack T u j ≤ .ofReal (12288 / 2 ^ k) := by
  refine (gapTail g D S slack T μ 4100 u j hg hμ hD hu).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold gapBound
  generalize μ * ((1 + 1 / P) / (2 * g)) = l at hl hε ⊢
  have hb := (sourceBound_le hl).trans (add_le_add le_rfl hε)
  have h1 : sourceBound l ^ 11264 ≤ exp (11264 * E) := by
    calc sourceBound l ^ 11264 ≤ exp E ^ 11264 := pow_le_pow_left₀ (sourceBound_nonneg l) (by linarith [add_one_le_exp E]) _
      _ = exp (11264 * E) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hP : (0 : ℝ) < P := by unfold P; positivity
  have h2 : S ^ 2 * (μ / P) ^ 2 / 2 ≤ W₀ ^ 2 * μ ^ 2 / 2 := by
    calc _ ≤ (W₀ * P) ^ 2 * (μ / P) ^ 2 / 2 := by gcongr
      _ = _ := by field_simp
  have h0 : -(μ * (T - slack)) ≤ -(μ * (T - 100)) := by nlinarith
  have hk : exp (-(k * 0.6931471808)) ≤ 1 / 2 ^ k := by
    rw [show (1 : ℝ) / 2 ^ k = exp (-(k * Real.log 2)) by
      rw [exp_neg, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]; simp]
    exact exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.log_two_lt_d9])
  have hn := pow_nonneg (sourceBound_nonneg l) 11264
  generalize sourceBound l ^ 11264 = W at h1 hn ⊢
  calc _ ≤ 12288 * exp (-(μ * (T - 100))) * (exp (11264 * E) * exp (W₀ ^ 2 * μ ^ 2 / 2) * exp (49 * 4100 ^ 2 * μ ^ 2 / 2)) := by
        gcongr
    _ = 12288 * exp (-(μ * (T - 100)) + (11264 * E + W₀ ^ 2 * μ ^ 2 / 2 + 49 * 4100 ^ 2 * μ ^ 2 / 2)) := by
        rw [exp_add, exp_add, exp_add]; ring
    _ ≤ 12288 * exp (-(k * 0.6931471808)) := by gcongr
    _ ≤ 12288 * (1 / 2 ^ k) := by gcongr
    _ = 12288 / 2 ^ k := by ring
theorem picked_le {x y : ℝ≥0∞} {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hx : x ≤ 16 * (y + 1 / 2 ^ 400)) (hy : y ≤ .ofReal a)
    (h : 16 * (a + 1 / 2 ^ 60) ≤ 1 / 2 ^ n) : x ≤ 1 / 2 ^ n := by
  have e (m : ℕ) : (1 / 2 ^ m : ℝ≥0∞) = .ofReal (1 / 2 ^ m) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have t : (1 / 2 ^ 400 : ℝ≥0∞) ≤ 1 / 2 ^ 60 := ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) _
  refine hx.trans ((mul_le_mul' le_rfl (add_le_add hy t)).trans ?_)
  rw [e, e, ← ENNReal.ofReal_add ha (by positivity), ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h

theorem P_real : (P : ℝ) = 16476570255361 := by norm_num [P, q]

theorem gapFigure : GapFigure := fun D S slack u j hS hs hD hu =>
  ⟨picked_le (by positivity) (gapPicked _ _ _ _ _ _)
      (gap_at 20 (by norm_num) (23 / 100000) (by norm_num) (6938 / 10 ^ 7) 261118 2600 43
        (by obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
            intro n hn; rw [P_real]; simp only [mem_range] at hn
            interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num)
        (by obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
            simp only [P_real, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]; norm_num [Nat.choose])
        (by norm_num) j hS hs hD hu) (by norm_num),
    picked_le (by positivity) (gapPicked _ _ _ _ _ _)
      (gap_at 24 (by norm_num) (27 / 100000) (by norm_num) (6640 / 10 ^ 7) 261118 2600 47
        (by obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
            intro n hn; rw [P_real]; simp only [mem_range] at hn
            interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num)
        (by obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
            simp only [P_real, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]; norm_num [Nat.choose])
        (by norm_num) j hS hs hD hu) (by norm_num)⟩
theorem gapFigureUnaided : GapFigureUnaided := fun D S slack u j hs hD hu =>
  ⟨fun hS => picked_le (by positivity) (gapPicked _ _ _ _ _ _)
      (gap_at 20 (by norm_num) (18 / 100000) (by norm_num) (4249 / 10 ^ 7) 228350 11450 30
        (by obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
            intro n hn; rw [P_real]; simp only [mem_range] at hn
            interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num)
        (by obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
            simp only [P_real, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]; norm_num [Nat.choose])
        (by norm_num) j hS hs hD hu) (by norm_num),
    fun hS => picked_le (by positivity) (gapPicked _ _ _ _ _ _)
      (gap_at 24 (by norm_num) (17 / 100000) (by norm_num) (2632 / 10 ^ 7) 228350 17500 28
        (by obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
            intro n hn; rw [P_real]; simp only [mem_range] at hn
            interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num)
        (by obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
            simp only [P_real, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]; norm_num [Nat.choose])
        (by norm_num) j hS hs hD hu) (by norm_num)⟩
end Moulin.Live
