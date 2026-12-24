import MoulinMajority.Witness.Runs.CorruptQuad
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem quad_old : (Task.keygen 0 : Task quad).parties = univ := quad_on0

theorem quad_hon_card : #(hon (Task.keygen 0 : Task quad)) = 3 := by
  simp only [hon, quad_old, Finset.card_univ_sdiff]
  show Fintype.card (Fin 4) - #quad.corrupt = 3
  simp [quad]

end MoulinMajority.Witness
