import Nunatak.Band.Proof.Rate.Attempt
import Nunatak.Band.Proof.Small
/-! # The bound on the chance of a pass is not empty -/
noncomputable section
namespace Nunatak.Band.Witness
open Classical Common Common.Regularity
open Finset hiding image
open LowerBounds.Exact (fixedHash)
open scoped BigOperators

/-- If `t₀ = 0`, every challenge is calm. -/
theorem calm_zero (H : Bytes → Out) (mu : Bytes) : calmShare H 0 mu = 1 := by
  have e : (fun w1 : Vec 6 (ZMod 16) => Calm 0 (cOf H mu w1)) = fun _ => True := funext fun w1 => eq_true (by
    have z : low (0 : Vec 6 Fq) = 0 := by funext k; rfl
    have z' : scale (cOf H mu w1) (0 : Vec 6 ℤ) = 0 := by funext k; simp [scale, ringMul]
    unfold Calm
    rw [z, z']
    simp)
  unfold calmShare
  rw [e]
  change (LowerBounds.Exact.law _ True).toReal = 1
  rw [LowerBounds.Exact.law_map, show (fun _ : Vec 6 (ZMod 16) => True) = Function.const _ True from rfl, PMF.map_const,
    PMF.pure_apply, if_pos rfl, ENNReal.toReal_one]

/-- Under some matrix and the zero key, every attempt passes with chance at least `9/100`. -/
theorem often : ∃ A : Mat, ∀ (H : Bytes → Out) (n : Named) (mu : Bytes),
    9 / 100 ≤ Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) A 0 n mu) := by
  have hs : 𝔼 A, min 1 (lossOf A) ≤ 1 / 2 ^ 199 := small
  obtain ⟨A, -, hA⟩ := Finset.exists_le_of_expect_le univ_nonempty hs
  have h1 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 100 := by norm_num
  have hl : lossOf A ≤ 1 / 100 := by
    rcases le_total 1 (lossOf A) with l | l
    · rw [min_eq_left l] at hA; linarith
    · rw [min_eq_right l] at hA; linarith
  refine ⟨A, fun H n mu => ?_⟩
  have h := attemptPasses H A 0 n mu (by simp [size]) (by simp [size])
  have z : image A (0 : Pair) = 0 := by funext k; simp [image, Mat.app, modq, ringMul]
  rw [z, calm_zero] at h
  linarith
end Nunatak.Band.Witness
