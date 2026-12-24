import RimeCapped.Statement.Continuous
import RimeCapped.Proof.Top.Join
import Pingo.Game.Ramp.Normal
/-! # The link to MLWE with continuous errors -/
noncomputable section
namespace RimeCapped
open Common

theorem continuousKey_of (h : Embedding) : ContinuousKey := by
  intro ρ κ fit grid D w B
  obtain ⟨-, m, one⟩ := h ρ κ fit grid D w B
  refine ⟨?_, Pingo.Game.Ramp.normalForm_fit m one⟩
  rw [keyTerm, if_neg grid, continuousTerm, toContinuous, Pingo.Game.Ramp.mlweC_eq, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left Pingo.Game.Ramp.regular_ge.1 (by norm_num)))

theorem unforgeableContinuous_of (h : Unforgeable) (h' : ContinuousKey) : UnforgeableContinuous :=
  fun ρ κ fit grid D near i w 𝒜 q n c => (h ρ κ fit D near i w 𝒜 q n c).trans (bound_mono fit D w le_rfl le_rfl
    (by rw [keyTerm, if_neg grid]; exact abs_nonneg _) (h' ρ κ fit grid D w _).1 ENNReal.toReal_nonneg le_rfl)
end RimeCapped
