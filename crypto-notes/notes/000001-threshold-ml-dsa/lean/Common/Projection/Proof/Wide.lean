import Common.Projection.Proof.Far

/-! # The third case of one coordinate, s >= 2 with s u^2 = b^2, closed. -/

open scoped BigOperators Real ENNReal

namespace Common.Projection

lemma expHalf_le : Real.exp (-(1 / 2)) ≤ 60665 / 100000 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma exp55_le : Real.exp (-(11 / 2)) ≤ 42 / 10000 := by
  have : Real.exp (-(11 / 2)) = Real.exp (-(5 / 2)) ^ 2 * Real.exp (-(1 / 2)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [this]
  calc Real.exp (-(5 / 2)) ^ 2 * Real.exp (-(1 / 2)) ≤ (82105 / 1000000 : ℝ) ^ 2 * (60665 / 100000) :=
        mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le exp25_le 2) expHalf_le (Real.exp_pos _).le
          (by norm_num)
    _ ≤ 42 / 10000 := by norm_num

lemma exp11_le : Real.exp (-11) ≤ 2 / 100000 := by
  have : Real.exp (-11) = Real.exp (-(11 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp (-(11 / 2)) ^ 2 ≤ (42 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp55_le 2
    _ ≤ 2 / 100000 := by norm_num

lemma sqrt27_le : Real.sqrt (2 / 7) ≤ 5346 / 10000 := by
  rw [show (5346 / 10000 : ℝ) = Real.sqrt ((5346 / 10000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- Hop 3c. -/
theorem caseC_holds : CaseC := by
  intro Q b hb h4 u s hs2 hsu
  have hQ : 0 < Q := by linarith
  have hs : 0 < s := by linarith
  set J := ∑' j : ℤ, Real.exp (-(5 * Q ^ 2 / (7 * b ^ 2)) * (j : ℝ) ^ 2) with hJ
  set c := 2 / 7 * π ^ 2 * s with hc
  set h : ℤ → ℤ → ℝ := fun n k => cf (sc b) Q n * Real.exp (-s * (π * n * u / Q + k * π) ^ 2) with hh
  set f : ℤ → ℝ := fun n => cf (sc b) Q n * (Real.cos (π * n * u / Q) ^ 2) ^ s with hf
  have hh0 : ∀ n k, 0 ≤ h n k := fun n k => mul_nonneg (cf_nonneg _ _ hQ n) (Real.exp_pos _).le
  have hf0 : ∀ n, 0 ≤ f n := fun n => mul_nonneg (cf_nonneg _ _ hQ n) (Real.rpow_nonneg (sq_nonneg _) _)
  have hk : ∀ n, Summable (fun k => h n k) := fun n =>
    (summable_theta_terms hs Real.pi_pos (π * n * u / Q)).mul_left _
  have hpt : ∀ n, f n ≤ ∑' k, h n k := by
    intro n; simp only [hf, hh]; rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (cos_rpow_le_tsum hs _) (cf_nonneg _ _ hQ n)
  have hsk := fun k => shift_sum hb hQ hs hsu k
  have hG := gsum_le (c := c) (c0 := 11 / 2) (by norm_num) (by
    rw [hc]; have := Real.pi_gt_d2; nlinarith)
  have hJb := gsum_le (c := 5 * Q ^ 2 / (7 * b ^ 2)) (c0 := 11) (by norm_num) (by
    rw [le_div_iff₀ (by positivity)]; nlinarith)
  set G := ∑' k : ℤ, Real.exp (-c * (k : ℝ) ^ 2) with hGdef
  have hJ0 : 0 ≤ J := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  have hG0 : 0 ≤ G := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  have hE : ∑' n, ENNReal.ofReal (f n) ≤ ENNReal.ofReal (Real.sqrt (2 / 7) * J * G) := by
    calc ∑' n, ENNReal.ofReal (f n) ≤ ∑' n, ENNReal.ofReal (∑' k, h n k) :=
          ENNReal.tsum_le_tsum (fun n => ENNReal.ofReal_le_ofReal (hpt n))
      _ = ∑' n, ∑' k, ENNReal.ofReal (h n k) := by
          congr 1; funext n; exact ENNReal.ofReal_tsum_of_nonneg (hh0 n) (hk n)
      _ = ∑' k, ∑' n, ENNReal.ofReal (h n k) := ENNReal.tsum_comm
      _ = ∑' k, ENNReal.ofReal (∑' n, h n k) := by
          congr 1; funext k; exact (ENNReal.ofReal_tsum_of_nonneg (fun n => hh0 n k) (hsk k).1).symm
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (Real.sqrt (2 / 7) * J * Real.exp (-c * (k : ℝ) ^ 2)) := by
          refine ENNReal.tsum_le_tsum (fun k => ENNReal.ofReal_le_ofReal ?_)
          have := (hsk k).2
          calc _ ≤ _ := this
            _ = _ := by rw [hc, hJ]; ring
      _ = ENNReal.ofReal (∑' k : ℤ, Real.sqrt (2 / 7) * J * Real.exp (-c * (k : ℝ) ^ 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hG.1.mul_left _)).symm
      _ = ENNReal.ofReal (Real.sqrt (2 / 7) * J * G) := by rw [tsum_mul_left]
  have hne : ∑' n, ENNReal.ofReal (f n) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hsum : Summable f := (ENNReal.summable_toReal hne).congr (fun n => ENNReal.toReal_ofReal (hf0 n))
  refine ⟨hsum, ?_⟩
  have htsum : ∑' n, f n = (∑' n, ENNReal.ofReal (f n)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.ofReal_ne_top)]
    congr 1; funext n; rw [ENNReal.toReal_ofReal (hf0 n)]
  rw [htsum]
  have h1 : (∑' n, ENNReal.ofReal (f n)).toReal ≤ Real.sqrt (2 / 7) * J * G :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hJ0) hG0) hE
  refine h1.trans ?_
  have x11 := exp11_le
  have x55 := exp55_le
  have hx0 := Real.exp_pos (-11)
  have hy0 := Real.exp_pos (-(11 / 2))
  have hJ1 : J ≤ 1 + 2 * (201 / 10000000) := by
    have : Real.exp (-11) / (1 - Real.exp (-11)) ≤ 201 / 10000000 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith [hJb.2]
  have hG1 : G ≤ 1 + 2 * (4218 / 1000000) := by
    have : Real.exp (-(11 / 2)) / (1 - Real.exp (-(11 / 2))) ≤ 4218 / 1000000 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith [hG.2]
  calc Real.sqrt (2 / 7) * J * G ≤ 5346 / 10000 * (1 + 2 * (201 / 10000000)) * (1 + 2 * (4218 / 1000000)) :=
        mul_le_mul (mul_le_mul sqrt27_le hJ1 hJ0 (by norm_num)) hG1 hG0 (by norm_num)
    _ ≤ rho := by unfold rho; norm_num

end Common.Projection
