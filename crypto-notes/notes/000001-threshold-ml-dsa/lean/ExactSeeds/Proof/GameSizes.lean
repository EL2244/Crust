import ExactSeeds.Statement.Online
import LowerBounds.Exact.Main
/-! # The sizes of the factor and of the middle term -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common Common.Regularity Online
open scoped BigOperators

/-- The factor of `N` attempts, for a small `δ`. -/
theorem theta_pow_le (S : Setting) (N : ℕ) {x : ℝ} (h0 : 0 ≤ S.σ.delta) (h1 : S.σ.delta ≤ 1 / 10 ^ 5)
    (hx : N * S.σ.delta ≤ x) : S.theta ^ N ≤ Real.exp (1.2501 * x) := by
  have a : S.theta ≤ 1 + 1.2501 * S.σ.delta := by
    rw [Setting.theta, div_le_iff₀ (by linarith)]
    nlinarith
  have b : 0 ≤ S.theta := div_nonneg (by linarith) (by linarith)
  calc S.theta ^ N ≤ Real.exp (1.2501 * S.σ.delta) ^ N :=
        pow_le_pow_left₀ b (a.trans ((add_comm _ _).le.trans (Real.add_one_le_exp _))) N
    _ = Real.exp (1.2501 * (N * S.σ.delta)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (1.2501 * x) := Real.exp_le_exp.2 (by linarith)

theorem exp_small : Real.exp 0.067 ≤ 1.07 := by
  have := Real.exp_bound' (x := 0.067) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  refine this.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The mean of the middle term over a uniform ExpandA, from the means of its parts over a uniform matrix. -/
theorem mean_term_le (S : Setting) (N : ℕ) {a b c : ℝ} (ha : 𝔼 A, fine A ≤ a) (hb : 𝔼 A, wide S.B A ≤ b)
    (hc : 𝔼 A, kept A ≤ c) : (𝔼 e : Rho → Mat, 𝔼 rho, min 1 (N * S.term (e rho))) ≤
      N * (a / 2 + 3 * b + if S.carry then 2 * c else 0) := by
  rw [expect_comm]
  rw [show (fun rho : Rho => 𝔼 e : Rho → Mat, min 1 ((N : ℝ) * S.term (e rho))) =
    fun _ => 𝔼 A, min 1 ((N : ℝ) * S.term A) from
      funext fun rho => LowerBounds.Exact.expect_coord rho fun A => min 1 ((N : ℝ) * S.term A), expect_const univ_nonempty]
  refine (expect_le_expect fun A _ => min_le_right _ _).trans ?_
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have e : ∀ A, S.term A = 1 / 2 * fine A + 3 * wide S.B A + (if S.carry then 2 else 0) * kept A := fun A => by
    unfold Setting.term; split_ifs <;> ring
  simp only [e, expect_add_distrib, ← mul_expect]
  split_ifs <;> linarith

/-- **Sizes,** from the bound on `δ` and the two means. -/
theorem sizes_of (hd : DesignDelta) (hw : MeanWide) (hk : MeanKept) : Sizes := by
  intro f N carry hf hN S
  have d0 : 0 ≤ S.σ.delta := hd.1
  have d1 : S.σ.delta ≤ 2 / 3 / 2 ^ 70 := hd.2
  refine ⟨d1.trans_lt (by norm_num), ?_, ?_⟩
  · refine (theta_pow_le S N (x := 5.14 * 2 ^ 64 * (2 / 3 / 2 ^ 70)) d0 (d1.trans (by norm_num))
      (mul_le_mul hN d1 d0 (by norm_num))).trans (le_trans (Real.exp_le_exp.2 (by norm_num)) exp_small)
  · have hfine : 𝔼 A, fine A ≤ 1 / 2 ^ 250 := Common.Regularity.Main.meanFine.2.trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))
    refine (mean_term_le S N hfine (hw S.B (by show (f + 1) * 1023 ≤ _; omega)) hk).trans ?_
    show (N : ℝ) * (_ + if carry = true then _ else _) ≤ _
    cases carry
    · exact (mul_le_mul_of_nonneg_right hN (by positivity)).trans (by norm_num)
    · exact (mul_le_mul_of_nonneg_right hN (by positivity)).trans (by norm_num)
end ExactSeeds.Proof
