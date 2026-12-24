import Refine.Graupel.Witness.Stored
/-! # The tops of the tie of records at rest -/
namespace Refine.Graupel.Main
theorem atRest : Stored.AtRest := ⟨Stored.seals, Stored.shares, Stored.damage⟩
theorem marked : Stored.Marked := ⟨Stored.marks, Stored.retires, Stored.apart⟩
theorem atRestOpens : Stored.Opens := Stored.opens
end Refine.Graupel.Main
