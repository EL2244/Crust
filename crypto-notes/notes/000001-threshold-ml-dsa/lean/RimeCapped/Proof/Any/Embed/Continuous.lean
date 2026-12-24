import RimeCapped.Statement.Any.Continuous
import Pingo.Game.Ramp.Normal
/-! # Any T of N: the link to MLWE with continuous errors -/
noncomputable section
namespace RimeCapped.Any
open Common Real

theorem continuousKey_of (h : Embedding) : ContinuousKey := by
  intro G κ ℓ fit grid D w B
  obtain ⟨-, m, one⟩ := h G κ ℓ fit grid D w B
  refine ⟨?_, Pingo.Game.Ramp.normalForm_fit m one⟩
  rw [keyTerm, if_neg grid, continuousTerm, toContinuous, Pingo.Game.Ramp.mlweC_eq, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left Pingo.Game.Ramp.regular_ge.1 (by norm_num)))

/-- The bound does not fall when the term for the key rises. -/
theorem bound_key {G κ ℓ} (fit : Fit G κ ℓ) (w : Win) (q n : ℕ) {key key' target : ℝ} (k0 : 0 ≤ key) (hk : key ≤ key') (t0 : 0 ≤ target) :
    bound (G := G) κ ℓ w q n key target ≤ bound (G := G) κ ℓ w q n key' target := by
  obtain ⟨M1, -, -, a0, -⟩ := fit.row.1.orders
  have δ0 := fit.row.1.smoothing.2.2.2.2.1
  have f0 : 0 ≤ flip G.ρ w := by
    cases w
    exacts [zero_le_one, div_nonneg (by linarith) (by linarith)]
  have s0 : 0 ≤ stopTerm G := by unfold stopTerm; positivity
  have o0 : 0 ≤ overTerm ℓ G := by unfold overTerm RimeCapped.overTerm offers topRate meanRate; positivity
  have e0 : 0 ≤ 1 - 1 / κ.a0 := sub_nonneg.2 ((div_le_one (by linarith)).2 a0.le)
  unfold bound coreBound coreTerm oldTerm
  dsimp only
  gcongr

theorem unforgeableContinuous_of (h : Unforgeable) (h' : ContinuousKey) : UnforgeableContinuous :=
  fun G κ ℓ fit grid D near w 𝒜 q n c => (h G κ ℓ fit D near w 𝒜 q n c).trans (bound_key fit w q n
    (by rw [keyTerm, if_neg grid]; exact abs_nonneg _) (h' G κ ℓ fit grid D w _).1 ENNReal.toReal_nonneg)
end RimeCapped.Any
