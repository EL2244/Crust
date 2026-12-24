import Refine.GlazeLevers.Statement.Chain
/-! # The chains that pool and coordinator reach -/
namespace Refine.GlazeLevers

/-- The chain is one of this layout, and each of its rounds has moved a block or opened one. -/
def Chain.Fits (c : Chain) (L : Layout) : Prop := c.blocks = L.blocks ∧ c.ready = L.rounds + 2 ∧ c.steps.length ≤ L.blocks ∧
  (∀ s ∈ c.steps, s ≤ c.ready ∧ s ≤ c.round) ∧ c.round ≤ c.steps.sum + c.steps.length

end Refine.GlazeLevers
