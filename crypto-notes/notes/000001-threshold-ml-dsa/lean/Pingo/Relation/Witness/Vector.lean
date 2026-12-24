import Pingo.Relation.Witness.VectorTail

/-! # A test vector of the claim: the values -/
noncomputable section
namespace Pingo.Relation.Witness.Vector

/-- `X`, `Y` and `Z` take the three values of the test vector. -/
theorem vector : read (xs pub shared 77) = 55814694627427189923113608006024698810783640919614193774319264576649068224143 ∧
    read (ys pub shared weights) = 33296940588281336358958445825446434115872996869848476117025759958857509241036 ∧
    Z row pub shared weights % (2 ^ 255 - 19) = 2598546093569281875240897997145690160702024078505834255710350448591431073861 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  rw [← List.take_append_drop 257 (ys pub shared weights), read, List.foldr_append, ← read, tail]
  unfold ys Shared.key Shared.form
  rw [kc_eq]
  decide +kernel

end Pingo.Relation.Witness.Vector
