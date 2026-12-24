import Ml87.Pingo.Proof.Base.Common.HardnessSpec
import Ml87.Pingo.Proof.Base.Common.Ladder.ConvolveSpec
import Ml87.Pingo.Proof.Base.Game.Ramp.Slots
-- A copy of `Pingo.Game.Ramp.Normal`, cut to what is used here.
/-! The change to normal form: from MLWE with continuous errors to MLWE with a rounded secret. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical MeasureTheory ProbabilityTheory Real Function Matrix Common Common.Gauss Common.Slots JointTest
open Finset hiding image
open scoped ENNReal
variable {n : ℕ}

variable {D : Mat → RealPair → Common.Vec 8 Fq → ℝ≥0∞}
theorem normalForm_fit (m : ∀ A b, Measurable (D A · b)) (one : ∀ A f b, D A f b ≤ 1) :
    (∀ A b, Measurable (normalForm D A · b)) ∧ ∀ A f b, normalForm D A f b ≤ 1 := by
  refine ⟨fun A b => ?_, fun A f b => ?_⟩ <;> unfold normalForm <;> split_ifs
  exacts [m _ _, measurable_const, one .., zero_le]
theorem mlweC_eq (a : ℝ × ℝ) : mlweC a (normalForm D) = regular.toReal * mlweR a.1 a.2 D := by
  have top : regular ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top regular_ge.2
  have real (f) (r : Pair) : (mean (Common.unif (Square × Mat)) fun A => mean (Common.unif (Common.Vec 7 Fq)) fun x =>
      normalForm D A f (A.1.app x + modq r.1, A.2.app x + modq r.2)) =
      regular * mean (Common.unif Mat) fun B => mean (pure (image B r)) (D B f) := by
    refine Eq.trans (mean_congr _ fun A _ => (mean_map _ _ _).symm) (mean_normalForm D f
      (fun A => (Common.unif _).map fun x => (A.1.app x + modq r.1, A.2.app x + modq r.2)) _ fun A B => ?_)
    rw [mean_map, mean_pure']
    refine (mean_congr _ fun x _ => congrArg (D B f) ?_).trans (mean_const _ _)
    show (lower A B).app x + modq r.2 + B.app (A.app x + modq r.1) = B.app (modq r.1) + modq r.2
    rw [app_add, app_lower]; abel
  have ideal (f) (r : Pair) : (mean (Common.unif (Square × Mat)) fun A => mean (Common.unif (Common.Vec 7 Fq × Common.Vec 8 Fq)) fun u =>
      normalForm D A f (u.1 + modq r.1, u.2 + modq r.2)) = regular * mean (Common.unif Mat) fun B => mean (Common.unif _) (D B f) :=
    (mean_congr _ fun A _ => mean_unif_equiv (Equiv.addRight (modq r.1, modq r.2)) (normalForm D A f)).trans
      (mean_normalForm D f (fun _ => Common.unif _) _ fun A B => by
        rw [mean_unif_prod]
        exact (mean_congr _ fun x _ => mean_unif_equiv (Equiv.addRight (B.app x)) (D B f)).trans (mean_const _ _))
  have join {x y x' y' : ℝ≥0∞} (h : x = regular * x') (h' : y = regular * y') :
      |x.toReal - y.toReal| = regular.toReal * |x'.toReal - y'.toReal| := by
    rw [h, h', ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact join ((lintegral_congr fun e : Common.Vec 7 ℝ × Common.Vec 8 ℝ =>
    real _ (fun i => round (e.1 i), fun i => round (e.2 i))).trans (lintegral_const_mul' _ _ top))
    ((lintegral_congr fun e : Common.Vec 7 ℝ × Common.Vec 8 ℝ =>
      ideal _ (fun i => round (e.1 i), fun i => round (e.2 i))).trans (lintegral_const_mul' _ _ top))
/-- The run on real samples is bounded by the problem with continuous errors and the run on a uniform vector. -/
theorem real_le (a : ℝ × ℝ) : Ladder.realR a.1 a.2 D ≤ (1 - 256 / 8380416)⁻¹ * mlweC a (normalForm D) + Ladder.uniformR a.1 a.2 D := by
  rw [mlweC_eq, ← mul_assoc, ← sub_le_iff_le_add]
  refine (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) ?_)
  rw [← div_eq_inv_mul, one_le_div (by norm_num)]; exact regular_ge.1
end Pingo.Game.Ramp
