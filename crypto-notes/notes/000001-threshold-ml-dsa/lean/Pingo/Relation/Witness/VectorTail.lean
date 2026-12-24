import Pingo.Relation.Witness.VectorInputs

/-! # A test vector of the claim: the places of `Y` after the direction -/
noncomputable section
namespace Pingo.Relation.Witness.Vector

theorem tail : read ((ys pub shared weights).drop 257) = 27393136367978770899694991594728336586996347488199565906840947711150099799848 := by
  unfold ys Shared.key Shared.form
  rw [kc_eq]
  decide +kernel

end Pingo.Relation.Witness.Vector
