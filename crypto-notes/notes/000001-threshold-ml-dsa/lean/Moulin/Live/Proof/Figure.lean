import Moulin.Live.Proof.Sampled
/-! # The figures for the small row -/
noncomputable section
namespace Moulin.Live
open Common Finset Real
open scoped ENNReal

theorem exp_le_quad {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : exp u ≤ 1 + u + 3 / 4 * u ^ 2 := by
  have := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at this
  norm_num at this
  linarith
theorem spreadAt_eq (n : ℕ) : spreadAt n = ((∑ k, (weightA k + n * weightB k) ^ 2 : ℤ) : ℝ) / 4 := by
  unfold spreadAt coef; push_cast; rw [sum_div]; exact sum_congr rfl fun k _ => by ring
theorem spreadAt_values : spreadAt 0 = 273702067 / 2 ∧ spreadAt 1 = 90174100 ∧ spreadAt 2 = 113074393 / 2 ∧
    spreadAt 3 = 35940323 ∧ spreadAt 4 = 56766959 / 2 ∧ spreadAt 5 = 33866666 ∧ spreadAt 6 = 104779765 / 2 ∧
    spreadAt 7 = 83953129 := by
  have s0 : (∑ k, (weightA k + (0 : ℕ) * weightB k) ^ 2 : ℤ) = 547404134 := by decide
  have s1 : (∑ k, (weightA k + (1 : ℕ) * weightB k) ^ 2 : ℤ) = 360696400 := by decide
  have s2 : (∑ k, (weightA k + (2 : ℕ) * weightB k) ^ 2 : ℤ) = 226148786 := by decide
  have s3 : (∑ k, (weightA k + (3 : ℕ) * weightB k) ^ 2 : ℤ) = 143761292 := by decide
  have s4 : (∑ k, (weightA k + (4 : ℕ) * weightB k) ^ 2 : ℤ) = 113533918 := by decide
  have s5 : (∑ k, (weightA k + (5 : ℕ) * weightB k) ^ 2 : ℤ) = 135466664 := by decide
  have s6 : (∑ k, (weightA k + (6 : ℕ) * weightB k) ^ 2 : ℤ) = 209559530 := by decide
  have s7 : (∑ k, (weightA k + (7 : ℕ) * weightB k) ^ 2 : ℤ) = 335812516 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [spreadAt_eq] <;>
    first | (rw [s0]; norm_num) | (rw [s1]; norm_num) | (rw [s2]; norm_num) | (rw [s3]; norm_num) | (rw [s4]; norm_num) |
      (rw [s5]; norm_num) | (rw [s6]; norm_num) | (rw [s7]; norm_num)
theorem spreadAt_nonneg (n : ℕ) : 0 ≤ spreadAt n := sum_nonneg fun _ _ => sq_nonneg _
theorem sourceBound_le {l : ℝ} (h : ∀ n ∈ range 8, l ^ 2 * spreadAt n / 2 ≤ 1) :
    sourceBound l ≤ 1 + (∑ n ∈ range 8, (Nat.choose 7 n : ℝ) * (l ^ 2 * spreadAt n / 2 + 3 / 4 * (l ^ 2 * spreadAt n / 2) ^ 2)) / 128 := by
  unfold sourceBound
  have hc : ∑ n ∈ range 8, (Nat.choose 7 n : ℝ) = 128 := by
    have : ∑ n ∈ range 8, Nat.choose 7 n = 128 := by decide
    exact_mod_cast this
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 128), add_mul, div_mul_cancel₀ _ (by norm_num : (128 : ℝ) ≠ 0), one_mul, ← hc,
    ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  rw [show ∀ c x : ℝ, c + c * x = c * (1 + x) from fun c x => by ring]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have := exp_le_quad (u := l ^ 2 * spreadAt n / 2) (by have := spreadAt_nonneg n; positivity) (h n hn)
  linarith
theorem weights_sq : ((Sampler.weights 20 (715 * 2 ^ 44)).map fun k : ℕ => (k : ℝ) ^ 2).sum =
    203628792493850032499573406542345 := by
  have : (Sampler.weights 20 (715 * 2 ^ 44)).map (fun k : ℕ => (k : ℝ) ^ 2) =
      ((Sampler.weights 20 (715 * 2 ^ 44)).map fun k : ℕ => k ^ 2).map (fun k : ℕ => (k : ℝ)) := by
    rw [List.map_map]; congr 1; funext k; simp
  rw [this, ← Nat.cast_list_sum]
  have h : ((Sampler.weights 20 (715 * 2 ^ 44)).map fun k : ℕ => k ^ 2).sum = 203628792493850032499573406542345 := by
    decide
  rw [h]; norm_num
theorem deviation_sq : Dither.deviation (20, 715 * 2 ^ 44) ^ 2 = (132 / 10) ^ 2 * 203628792493850032499573406542345 := by
  unfold Dither.deviation Sampler.spread
  rw [mul_pow, Real.sq_sqrt (by rw [weights_sq]; norm_num), weights_sq]
  norm_num
theorem deviation_pos : 0 < Dither.deviation (20, 715 * 2 ^ 44) := by
  unfold Dither.deviation Sampler.spread
  exact mul_pos (by norm_num) (Real.sqrt_pos.2 (by rw [weights_sq]; norm_num))
/-- Chernoff's bound from a bound e on the source's generating function. -/
theorem tailBound_le {μ e B s₀ S slack : ℝ} (k : ℕ) (hμ : 0 ≤ μ) (h0 : 0 ≤ S) (hS : S ≤ B * P) (hs : slack ≤ s₀)
    (hb : sourceBound (μ * (1 + 1 / P) / (2 * (5 : ℕ))) ≤ 1 + e)
    (hE : -(μ * (524092 - s₀)) + 11264 * e + μ ^ 2 * B ^ 2 / 2 ≤ -((k + 12) * Real.log 2) - 1 / 4) :
    tailBound 5 S slack 524092 μ ≤ 1 / 2 ^ k := by
  unfold tailBound
  have hP0 : (0 : ℝ) < P := by norm_num [P, q]
  have h1 : sourceBound (μ * (1 + 1 / P) / (2 * (5 : ℕ))) ^ 11264 ≤ exp (11264 * e) :=
    (pow_le_pow_left₀ (sourceBound_nonneg _) (hb.trans (by linarith [add_one_le_exp e] : 1 + e ≤ exp e)) _).trans_eq (by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf)
  have h2 : μ ^ 2 * S ^ 2 / (2 * P ^ 2) ≤ μ ^ 2 * B ^ 2 / 2 := by
    have : S ^ 2 ≤ (B * P) ^ 2 := pow_le_pow_left₀ h0 hS 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg μ)]
  have h3 : -(μ * (524092 - slack)) ≤ -(μ * (524092 - s₀)) := by nlinarith
  have h4 : exp (-((k + 12) * Real.log 2)) = 1 / 2 ^ (k + 12) := by
    rw [exp_neg, show ((k : ℝ) + 12) * Real.log 2 = Real.log (2 ^ (k + 12)) by rw [Real.log_pow]; push_cast; ring,
      exp_log (by positivity), one_div]
  have h5 : exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith [add_one_le_exp (1 / 4 : ℝ)]
  calc _ ≤ 5120 * exp (-(μ * (524092 - s₀))) * exp (11264 * e) * exp (μ ^ 2 * B ^ 2 / 2) := by gcongr
    _ = 5120 * exp (-(μ * (524092 - s₀)) + 11264 * e + μ ^ 2 * B ^ 2 / 2) := by rw [exp_add, exp_add]; ring
    _ ≤ 5120 * exp (-((k + 12) * Real.log 2) - 1 / 4) := by gcongr
    _ = 5120 * (1 / 2 ^ (k + 12) * exp (-(1 / 4))) := by rw [sub_eq_add_neg, exp_add, h4]
    _ ≤ 5120 * (1 / 2 ^ (k + 12) * (4 / 5)) := by gcongr
    _ = 1 / 2 ^ k := by rw [pow_add]; field_simp; norm_num
theorem tail_twice {S slack : ℝ} (h0 : 0 ≤ S) (hS : S ≤ 16210 * P) (hs : slack ≤ 262) : tailBound 5 S slack 524092 (105 / 1000000) ≤ 1 / 2 ^ 27 := by
  have hP : (P : ℝ) = 16476570255361 := by norm_num [P, q]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
  refine tailBound_le (e := 23170 / 10 ^ 7) 27 (by norm_num) h0 hS hs ((sourceBound_le fun n hn => ?_).trans ?_) ?_
  · rw [hP]; simp only [mem_range] at hn; interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
  · simp only [hP, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]
    norm_num [Nat.choose]
  · have := Real.log_two_lt_d9; norm_num; linarith
theorem tail_17 {S slack : ℝ} (h0 : 0 ≤ S) (hS : S ≤ 47140 * P) (hs : slack ≤ 206) : tailBound 5 S slack 524092 (75 / 1000000) ≤ 1 / 2 ^ 16 := by
  have hP : (P : ℝ) = 16476570255361 := by norm_num [P, q]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
  refine tailBound_le (e := 11810 / 10 ^ 7) 16 (by norm_num) h0 hS hs ((sourceBound_le fun n hn => ?_).trans ?_) ?_
  · rw [hP]; simp only [mem_range] at hn; interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
  · simp only [hP, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]
    norm_num [Nat.choose]
  · have := Real.log_two_lt_d9; norm_num; linarith
theorem tail_40 {S slack : ℝ} (h0 : 0 ≤ S) (hS : S ≤ 72310 * P) (hs : slack ≤ 218) : tailBound 5 S slack 524092 (53 / 1000000) ≤ 1 / 2 ^ 7 := by
  have hP : (P : ℝ) = 16476570255361 := by norm_num [P, q]
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := spreadAt_values
  refine tailBound_le (e := 5895 / 10 ^ 7) 7 (by norm_num) h0 hS hs ((sourceBound_le fun n hn => ?_).trans ?_) ?_
  · rw [hP]; simp only [mem_range] at hn; interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
  · simp only [hP, Finset.sum_range_succ, Finset.sum_range_zero, v0, v1, v2, v3, v4, v5, v6, v7]
    norm_num [Nat.choose]
  · have := Real.log_two_lt_d9; norm_num; linarith
theorem figureWith : FigureWith := fun D S slack j h0 hS hs hD =>
  (longTailWith 5 D S slack 524092 (105 / 1000000) j (by norm_num) (by norm_num) hD).trans (ENNReal.ofReal_le_ofReal (tail_twice h0 hS hs))
theorem factor_le : (1 : ℝ) + 2 ^ (-104.04 : ℝ) ≤ 1 + 1 / 2 ^ 20 :=
  add_le_add le_rfl ((rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (-104.04 : ℝ) ≤ -(20 : ℕ))).trans_eq (by
    rw [rpow_neg zero_le_two, rpow_natCast, one_div]))
theorem summed_le {n : ℕ} {N B : ℝ} (h : (n : ℝ) ≤ N) (hB : 0 ≤ B)
    (num : N * (1 + 1 / 2 ^ 20) * ((132 / 10) ^ 2 * 203628792493850032499573406542345) ≤ (B * 16476570255361) ^ 2) :
    √(n * (1 + 2 ^ (-104.04 : ℝ))) * Dither.deviation (20, 715 * 2 ^ 44) ≤ B * P := by
  have hP : (P : ℝ) = 16476570255361 := by norm_num [P, q]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by rw [hP]; positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), deviation_sq, hP]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h factor_le (by positivity) ((Nat.cast_nonneg n).trans h)) (by norm_num)).trans num
theorem figureSummed : FigureSummed := fun n j => by
  have h0 : 0 ≤ √(n * (1 + 2 ^ (-104.04 : ℝ))) * Dither.deviation (20, 715 * 2 ^ 44) := mul_nonneg (sqrt_nonneg _) deviation_pos.le
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (n : ℝ) ≤ 17 := by exact_mod_cast h
    exact (longTailWith 5 _ _ _ 524092 (75 / 1000000) j (by norm_num) (by norm_num) (sampledProxy n _)).trans
      (ENNReal.ofReal_le_ofReal (tail_17 h0 (summed_le h' (by norm_num) (by norm_num)) (by linarith)))
  · have h' : (n : ℝ) ≤ 40 := by exact_mod_cast h
    exact (longTailWith 5 _ _ _ 524092 (53 / 1000000) j (by norm_num) (by norm_num) (sampledProxy n _)).trans
      (ENNReal.ofReal_le_ofReal (tail_40 h0 (summed_le h' (by norm_num) (by norm_num)) (by linarith)))
theorem deviation_le : Dither.deviation (20, 715 * 2 ^ 44) ≤ 16210 * P := by
  have hP : (P : ℝ) = 16476570255361 := by norm_num [P, q]
  have h := deviation_sq
  have h0 := deviation_pos
  rw [hP]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
  rw [h]; norm_num
theorem figure : Figure := fun j => by
  have e : longChance 5 (Dither.deviation (20, 715 * 2 ^ 44)) 198 524092 j =
      longChanceWith 5 (each (5 * 256) fun _ => gauss (Dither.deviation (20, 715 * 2 ^ 44))) 198 524092 j := rfl
  rw [e]
  exact figureWith _ _ _ j deviation_pos.le deviation_le (by norm_num) (proxied_gauss deviation_pos)
end Moulin.Live
