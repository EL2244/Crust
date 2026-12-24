import ExactSeeds.Proof.WideFew
/-! # The mean of the bound over a uniform matrix is at most `2^-220` -/
noncomputable section
set_option exponentiation.threshold 6000
namespace ExactSeeds.Proof.Wide
open Classical Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators
attribute [local irreducible] ideal slots total power

theorem mean_squares : 𝔼 A, many A ≤ 1 / 2 ^ 280 := by
  have t1 : (0 : ℝ) ≤ 1 / 2 ^ 22 := by positivity
  have t2 : (0 : ℝ) ≤ 1 / 2 ^ 10 := by positivity
  have sg := shape_lift t1 shape_far
  have sf := shape_lift t2 shape_gate
  have lg := lift_powers shape_far t1 sumsFar.1 sumsFar.2.1
  have lf := lift_powers shape_gate t2 sumsGate.1 sumsGate.2.1
  exact expect_sqrt_le (zero_le_part sg sf) (k := 2 ^ 2786) (by positivity) (by positivity)
    (mean_many runs partMean sg sf (m := 1) (a := 129) (b := 256) (u := 160) (v := 86) (u' := 261889) (v' := 87681)
      (E := 3620) (by norm_num) (by norm_num) (by norm_num) (lg.1.trans (by norm_num)) (lg.2.1.trans (by norm_num))
      (lf.1.trans (by norm_num)) (lf.2.1.trans (by norm_num)) (by decide +kernel)) (by norm_num)

theorem few_nonneg (A : Mat) : 0 ≤ few A := zero_le_part shape_envY shape_envW A
theorem many_nonneg (A : Mat) : 0 ≤ many A := Real.sqrt_nonneg _

theorem meanBound : MeanBound := by
  simp only [MeanBound, bound, expect_add_distrib, Fintype.expect_const]
  exact (add_le_add (add_le_add mean_few mean_squares) le_rfl).trans (by norm_num)
end ExactSeeds.Proof.Wide
