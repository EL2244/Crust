import Pingo.Game.Ramp.Slots
import Common.Ladder.Statement.Convolve
import Common.Tools.GaussFraction
import Common.Tools.GaussBand
/-! The change to normal form: from MLWE with continuous errors to MLWE with a rounded secret. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical MeasureTheory ProbabilityTheory Real Function Matrix Common Common.Gauss Common.Slots JointTest
open Finset hiding image
open scoped ENNReal
variable {n : ℕ}

/-! ## The cube covers the fraction of a normal value -/
instance : IsProbabilityMeasure (cube n) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) := ⟨by simp; norm_num⟩
  unfold cube; infer_instance
theorem le_cube {a : ℝ} (a0 : 0 < a) {G : Common.Vec n ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G (fun i => e i - round (e i)) ∂normal n a ≤ .ofReal (1 + delta a) ^ (n * 256) * ∫⁻ f, G f ∂cube n := by
  have hi : Measurable fun e : Common.Vec n ℝ => ind (OneHint.rnd e = 0) :=
    (measurable_of_countable fun s : Common.Vec n ℤ => ind (s = 0)).comp OneHint.measurable_rnd
  have hφ (j : Common.Vec n ℤ) : Measurable fun f : Common.Vec n ℝ => ENNReal.ofReal (phi (fun _ => a) ((fun i => (j i : ℝ)) + f)) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  rw [normal_eq_Gd]
  refine le_of_eq_of_le (lintegral_cells (fun _ => a0) (fun f _ => G f) fun _ => hG) ?_
  rw [← lintegral_tsum fun j => (hi.fun_mul ((hφ j).fun_mul hG)).aemeasurable, cube, ← Measure.restrict_pi_pi, ← volume_pi,
    ← lintegral_indicator (.univ_pi fun _ => measurableSet_Ico), ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun f => ?_
  by_cases r : OneHint.rnd f = 0
  swap; · simp only [ind_neg r, zero_mul, tsum_zero]; exact zero_le
  have hf : f ∈ Set.univ.pi fun _ => Set.Ico (-1 / 2 : ℝ) (1 / 2) := fun i _ => by
    simpa only [neg_div] using round_eq_zero_iff.1 (congrFun r i)
  have := isProbabilityMeasure_D (s := fun _ : Fin (n * 256) => a) (fun _ => a0) (-f)
  have h1 : ∑' j, D (fun _ => a) (-f) {j} = 1 := by
    rw [← measure_univ (μ := D (fun _ => a) (-f)), ← lintegral_one, lintegral_countable']; simp
  simp only [Set.indicator_of_mem hf, ind_pos r, one_mul, ENNReal.tsum_mul_right, phi_eq_mass fun _ => a0, ENNReal.tsum_mul_left, h1,
    mul_one]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_pow (one_add_delta_pos a).le]
  refine ENNReal.ofReal_le_ofReal (le_of_le_of_eq (prod_le_prod₀ (g := fun _ => 1 + delta a)
    (fun _ _ => div_nonneg (theta_nonneg ..) (by positivity)) fun i _ => ?_) (by rw [prod_const, card_univ, Fintype.card_fin]))
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (theta_mem a0 le_rfl _).2
theorem le_cubes {a : ℝ × ℝ} (h1 : 0 < a.1) (h2 : 0 < a.2) {G : Common.Vec 5 ℝ × Common.Vec 6 ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G (fun i => e.1 i - round (e.1 i), fun i => e.2 i - round (e.2 i)) ∂(normal 5 a.1).prod (normal 6 a.2) ≤
      .ofReal (1 + delta a.1) ^ (5 * 256) * .ofReal (1 + delta a.2) ^ (6 * 256) * ∫⁻ f, G f ∂(cube 5).prod (cube 6) := by
  have p {n : ℕ} (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold Common.normal; infer_instance
  have := @p 5; have := @p 6
  have m : Measurable fun e : Common.Vec 5 ℝ × Common.Vec 6 ℝ => (OneHint.frac e.1, OneHint.frac e.2) :=
    (OneHint.measurable_frac.comp measurable_fst).prodMk (OneHint.measurable_frac.comp measurable_snd)
  rw [lintegral_prod _ hG.aemeasurable]
  refine le_of_eq_of_le (lintegral_prod _ (hG.comp m).aemeasurable) ?_
  rw [mul_comm (_ ^ _), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (le_cube h1 hG.lintegral_prod_right') _)
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono fun e => le_cube h2 (G := fun y => G (OneHint.frac e, y)) (hG.comp measurable_prodMk_left)

/-! ## The two runs -/
variable {D : Mat → RealPair → Common.Vec 6 Fq → ℝ≥0∞}
theorem normalForm_fit (m : ∀ A b, Measurable (D A · b)) (one : ∀ A f b, D A f b ≤ 1) :
    (∀ A b, Measurable (normalForm D A · b)) ∧ ∀ A f b, normalForm D A f b ≤ 1 := by
  refine ⟨fun A b => ?_, fun A f b => ?_⟩ <;> unfold normalForm <;> split_ifs
  exacts [m _ _, measurable_const, one .., zero_le]
/-- The run on a uniform fraction. -/
def flat (D : Mat → RealPair → Common.Vec 6 Fq → ℝ≥0∞) : ℝ :=
  (∫⁻ f, mean (Common.unif Mat) fun A => mean (Common.unif _) (D A f) ∂(cube 5).prod (cube 6)).toReal
theorem mlweC_eq (a : ℝ × ℝ) : mlweC a (normalForm D) = regular.toReal * mlweR a.1 a.2 D := by
  have top : regular ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top regular_ge.2
  have real (f) (r : Pair) : (mean (Common.unif (Square × Mat)) fun A => mean (Common.unif (Common.Vec 5 Fq)) fun x =>
      normalForm D A f (A.1.app x + modq r.1, A.2.app x + modq r.2)) =
      regular * mean (Common.unif Mat) fun B => mean (pure (image B r)) (D B f) := by
    refine Eq.trans (mean_congr _ fun A _ => (mean_map _ _ _).symm) (mean_normalForm D f
      (fun A => (Common.unif _).map fun x => (A.1.app x + modq r.1, A.2.app x + modq r.2)) _ fun A B => ?_)
    rw [mean_map, mean_pure']
    refine (mean_congr _ fun x _ => congrArg (D B f) ?_).trans (mean_const _ _)
    show (lower A B).app x + modq r.2 + B.app (A.app x + modq r.1) = B.app (modq r.1) + modq r.2
    rw [app_add, app_lower]; abel
  have ideal (f) (r : Pair) : (mean (Common.unif (Square × Mat)) fun A => mean (Common.unif (Common.Vec 5 Fq × Common.Vec 6 Fq)) fun u =>
      normalForm D A f (u.1 + modq r.1, u.2 + modq r.2)) = regular * mean (Common.unif Mat) fun B => mean (Common.unif _) (D B f) :=
    (mean_congr _ fun A _ => mean_unif_equiv (Equiv.addRight (modq r.1, modq r.2)) (normalForm D A f)).trans
      (mean_normalForm D f (fun _ => Common.unif _) _ fun A B => by
        rw [mean_unif_prod]
        exact (mean_congr _ fun x _ => mean_unif_equiv (Equiv.addRight (B.app x)) (D B f)).trans (mean_const _ _))
  have join {x y x' y' : ℝ≥0∞} (h : x = regular * x') (h' : y = regular * y') :
      |x.toReal - y.toReal| = regular.toReal * |x'.toReal - y'.toReal| := by
    rw [h, h', ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact join ((lintegral_congr fun e : Common.Vec 5 ℝ × Common.Vec 6 ℝ =>
    real _ (fun i => round (e.1 i), fun i => round (e.2 i))).trans (lintegral_const_mul' _ _ top))
    ((lintegral_congr fun e : Common.Vec 5 ℝ × Common.Vec 6 ℝ =>
      ideal _ (fun i => round (e.1 i), fun i => round (e.2 i))).trans (lintegral_const_mul' _ _ top))
theorem le_flat {a : ℝ × ℝ} (h1 : 0 < a.1) (h2 : 0 < a.2) (m : ∀ A b, Measurable (D A · b)) (one : ∀ A f b, D A f b ≤ 1) :
    Ladder.uniformR a.1 a.2 D ≤ (1 + delta a.1) ^ 1280 * (1 + delta a.2) ^ 1536 * flat D := by
  have mG : Measurable fun f => mean (Common.unif Mat) fun A => mean (Common.unif _) (D A f) :=
    Measurable.tsum fun A => (Measurable.tsum fun b => (m A b).const_mul _).const_mul _
  have t := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono fun e => mean_le_one _ fun A => mean_le_one _ (one A _)).trans_eq (by simp)))) (le_cubes h1 h2 mG)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (one_add_delta_pos _).le, ENNReal.toReal_ofReal (one_add_delta_pos _).le] at t
/-- The run on real samples is bounded by the problem with continuous errors and the run on a uniform vector. -/
theorem real_le (a : ℝ × ℝ) : Ladder.realR a.1 a.2 D ≤ (1 - 256 / 8380416)⁻¹ * mlweC a (normalForm D) + Ladder.uniformR a.1 a.2 D := by
  rw [mlweC_eq, ← mul_assoc, ← sub_le_iff_le_add]
  refine (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) ?_)
  rw [← div_eq_inv_mul, one_le_div (by norm_num)]; exact regular_ge.1
theorem delta_small {x : ℝ} (h : 1 ≤ x) : delta x ≤ 2⁻¹ ^ 27 := by
  have h1 := pi_sq_gt; have h2 := log_two_lt_d9
  refine (delta_antitone one_pos h).trans ((delta_le_rpow (k := (27 : ℕ)) one_pos (by nlinarith)
    (by push_cast; nlinarith)).trans_eq ?_)
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
/-- From the width 1 on, a uniform fraction covers that of a normal value. -/
theorem uniform_le {a : ℝ × ℝ} (h1 : 1 ≤ a.1) (h2 : 1 ≤ a.2) (m : ∀ A b, Measurable (D A · b)) (one : ∀ A f b, D A f b ≤ 1) :
    Ladder.uniformR a.1 a.2 D ≤ (1 + 2⁻¹ ^ 15) * flat D := by
  refine (le_flat (one_pos.trans_le h1) (one_pos.trans_le h2) m one).trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have up {x : ℝ} (h : 1 ≤ x) (k : ℕ) : (1 + delta x) ^ k ≤ exp (k * 2⁻¹ ^ 27) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (one_add_delta_pos x).le (le_trans (by linarith [delta_small h]) (add_one_le_exp _)) k
  refine (mul_le_mul (up h1 _) (up h2 _) (pow_nonneg (one_add_delta_pos _).le _) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
theorem normal (a : ℝ × ℝ) (D : Mat → RealPair → Common.Vec 6 Fq → ℝ≥0∞) :
    Ladder.realR a.1 a.2 D ≤ (1 + 2⁻¹ ^ 14 * 0.9) * (mlweC a (normalForm D) + Ladder.uniformR a.1 a.2 D) := by
  have u0 : 0 ≤ Ladder.uniformR a.1 a.2 D := ENNReal.toReal_nonneg
  have m0 : 0 ≤ mlweC a (normalForm D) := abs_nonneg _
  have r := real_le (D := D) a
  generalize mlweC a (normalForm D) = y at *
  generalize Ladder.uniformR a.1 a.2 D = z at *; generalize Ladder.realR a.1 a.2 D = w at *
  norm_num at r ⊢
  linarith
end Pingo.Game.Ramp
