import RimeCapped.Levers.Proof.Top.Join
import Pingo.Game.Ramp.Normal
/-! # The link to MLWE with continuous errors -/
noncomputable section
namespace RimeCapped.Levers
open Common

theorem unforgeableContinuous_of (h : Unforgeable) (h' : Embedding) : UnforgeableContinuous := by
  intro ρ κ fit grid D near i w 𝒜 q n c
  obtain ⟨-, m, one⟩ := h' ρ κ fit grid D w (front D i 𝒜)
  refine ⟨(h ρ κ fit D near i w 𝒜 q n c).trans (bound_mono fit D w le_rfl le_rfl
    (by rw [keyTerm, if_neg grid]; exact abs_nonneg _) ?_ ENNReal.toReal_nonneg le_rfl), Pingo.Game.Ramp.normalForm_fit m one⟩
  rw [keyTerm, if_neg grid, continuousTerm, toContinuous, Pingo.Game.Ramp.mlweC_eq, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _)
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left Pingo.Game.Ramp.regular_ge.1 (by norm_num)))
end RimeCapped.Levers
