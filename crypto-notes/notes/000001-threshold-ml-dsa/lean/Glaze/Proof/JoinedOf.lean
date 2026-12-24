import Glaze.Statement.Joined
import Glaze.Proof.KeyCheck
import Glaze.Proof.Release
import Glaze.Proof.Moment

/-! # One attempt on the comb in use, given the figures of the comb -/
noncomputable section
namespace Glaze.Proof
open MeasureTheory ProbabilityTheory Real Glaze

lemma rippleBound_sq : ((2 : ℝ) ^ (-40.5 : ℝ)) ^ 2 = (2 : ℝ)⁻¹ ^ 81 := by
  rw [← rpow_natCast, ← rpow_mul two_pos.le, inv_pow, ← rpow_natCast, ← rpow_neg two_pos.le]
  norm_num

lemma rippleBound_le : (2 : ℝ) ^ (-40.5 : ℝ) ≤ 1 / 10 ^ 4 := by
  refine (rpow_le_rpow_of_exponent_le one_le_two (show (-40.5 : ℝ) ≤ -(40 : ℕ) by norm_num)).trans ?_
  rw [rpow_neg two_pos.le, rpow_natCast]
  norm_num

theorem checkedRelease_of (fig : CombFigures) : CheckedRelease := by
  intro h r R c τ A r₁ h0 hR
  have hS : Signers (fun i => (R i).party (c i)) 0.016 := ⟨h0, by norm_num, fun i =>
    have k := keyCheck r (R i) τ A 0.016 (c i) (hR i).1 (hR i).2.1 (hR i).2.2
    ⟨k.1, k.2.1⟩⟩
  obtain ⟨f, Ξ, mf, mΞ, e1, e2, e3⟩ := oneAttempt h (r * 256) 256 128 combTable _ r₁ 0.016 _ (by norm_num) hS fig.2.2.2
    rippleBound_le
  have small := rippleBound_le
  have near : ∀ p, 0 ≤ Ξ p ∧ Ξ p ≤ 2 := fun p => by
    have := abs_le.1 ((e3 p.2).2.2.1 p.1)
    constructor <;> nlinarith [this.1, this.2]
  haveI : IsProbabilityMeasure (ideal fun i => (R i).party (c i)) := by unfold ideal; infer_instance
  refine ⟨f, Ξ, mf, mΞ, fun p => (near p).1, e1, e2, fun v α a2 a28 => ⟨?_, ?_⟩⟩
  · have m : Measurable fun y => Ξ (y, v) ^ α := (mΞ.comp (measurable_id.prodMk measurable_const)).pow_const α
    refine Integrable.of_bound m.aestronglyMeasurable (2 ^ α) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (rpow_nonneg (near _).1 _)]
    exact rpow_le_rpow (near _).1 (near _).2 (by linarith)
  · have := moment _ (ideal fun i => (R i).party (c i)) (fun y => Ξ (y, v)) (fun _ => 0) α _ 0
      (mΞ.comp (measurable_id.prodMk measurable_const)) measurable_const a2 a28 (by positivity) le_rfl (by norm_num)
      (e3 v).2 (fun _ => by simp) (by simp)
    simp only [add_zero, mul_one, releasePrice, Nat.cast_zero, mul_zero, zero_mul, rippleBound_sq] at this
    convert this using 2
    ring

theorem combConvex_of (fig : CombFigures) (convex : LackConvex) : CombConvex := by
  intro s Λ hs
  refine convex 128 combTable s Λ 0.016 (by norm_num) fig.2.1 (by norm_num) (by linarith) ?_
  have h1 : (0.016 : ℝ) ≤ √(s ^ 2 - 0.016 ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have h2 : 1 / √(s ^ 2 - 0.016 ^ 2) ≤ 1 / 0.016 := one_div_le_one_div_of_le (by norm_num) h1
  have h3 : 0 ≤ 1 / √(s ^ 2 - 0.016 ^ 2) := by positivity
  have h4 := fig.2.2.2.trans rippleBound_le
  calc ripple combTable 0.016 * (1 + 1 / √(s ^ 2 - 0.016 ^ 2)) ≤ 1 / 10 ^ 4 * (1 + 1 / √(s ^ 2 - 0.016 ^ 2)) :=
        mul_le_mul_of_nonneg_right h4 (by linarith)
    _ ≤ 1 := by norm_num at h2 ⊢; linarith

end Glaze.Proof
