import Common.Tools.GaussTheta
open Common.Gauss
noncomputable section
namespace Graupel.Proof.Keep.Noise
open Classical Finset Real

theorem theta_neg (s y : ℝ) : theta s (-y) = theta s y := by
  rw [theta, theta, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun j => by simp only [rho, Equiv.neg_apply, Int.cast_neg]; congr 2; ring
theorem rho_far {s y x : ℝ} (hs : 0 < s) (small : 2 * s ^ 2 ≤ 1 / 5) (n : ℕ) (far : y ^ 2 + n ≤ x ^ 2) :
    rho s x ≤ rho s y * (1 / 100) ^ n := by
  have r : exp (-5) ≤ 1 / 100 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) (le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7))
    simp [sum_range_succ, Nat.factorial]; norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le r n) (rho_pos ..).le)
  rw [rho, rho, ← exp_nat_mul, ← exp_add, exp_le_exp, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  have := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) n)
  linarith
theorem theta_near {s y : ℝ} (hs : 0 < s) (small : 2 * s ^ 2 ≤ 1 / 5) (h : |y| ≤ 1 / 2) : theta s y ≤ 2.03 * rho s y := by
  wlog y0 : 0 ≤ y generalizing y
  · have := this (y := -y) (by rwa [abs_neg]) (by linarith)
    rwa [theta_neg, rho, neg_sq] at this
  have y1 : y ≤ 1 / 2 := (abs_le.1 h).2
  have geo := (hasSum_geometric_of_lt_one (r := 1 / 100) (by norm_num) (by norm_num)).mul_left (rho s y)
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, ∀ j, f j = rho s (j - y) := ⟨_, fun _ => rfl⟩
  have sum : Summable f := (funext hf).symm ▸ summable_rho hs y
  have up : Summable fun n : ℕ => f n := sum.comp_injective Nat.cast_injective
  have down : Summable fun n : ℕ => f (-(n + 1)) := sum.comp_injective fun a b e => by simpa using e
  have a : ∑' n : ℕ, f (n + 1 : ℕ) ≤ _ := ((summable_nat_add_iff 1).2 up).tsum_le_tsum (fun n => (hf _).trans_le
    (rho_far hs small n (by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.2 y1)
      have := mul_self_nonneg (n : ℝ)
      push_cast; linarith))) geo.summable
  have b : ∑' n : ℕ, f (-(n + 1)) ≤ _ := down.tsum_le_tsum (fun n => (hf _).trans_le ((rho_far (y := y) hs small (n + 1) (by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) y0
      have := mul_self_nonneg (n : ℝ)
      have := Nat.cast_nonneg (α := ℝ) n
      push_cast; linarith)).trans_eq (by rw [pow_succ, ← mul_assoc]))) (geo.mul_right (1 / 100)).summable
  rw [geo.tsum_eq] at a
  rw [(geo.mul_right _).tsum_eq] at b
  have c : f (0 : ℕ) = rho s y := by simp [hf, rho]
  have := rho_pos s y
  rw [theta, ← funext hf, tsum_of_nat_of_neg_add_one up down, up.tsum_eq_zero_add, c]
  norm_num at a b ⊢; linarith
theorem one_le_theta {s : ℝ} (hs : 0 < s) : 1 ≤ theta s 0 := by
  simpa [rho, theta] using (summable_rho hs 0).le_tsum 0 fun _ _ => (rho_pos ..).le

end Graupel.Proof.Keep.Noise
