import MoulinHelped.Adaptive.Proof.PatchPlan
/-! # The patch of a session keeps the draws for rounds of four -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
variable {G : Setup}

theorem coins_round (D : Finset (Party G)) (j : Party G) (S : SessionView G) (d : Transcript G) (κ : PrepResult G) (y : Moved G) (ω : Coins G) :
    (coins D j S d κ y ω).round = ω.round := by
  unfold coins
  dsimp only
  generalize (d.task.holders \ insert j D).min = h
  cases h <;> rfl
end MoulinHelped.Adaptive.Patch
