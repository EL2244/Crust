import ExactSeeds.SlotBatch.Proof.Joined.WholeCells
import ExactSeeds.SlotBatch.Proof.Joined.WholeStore
import ExactSeeds.SlotBatch.Proof.Joined.WholeBackShared
/-! # From the ideal world of set-up and engine to worlds in query form -/
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole

theorem grounded : Grounded := grounded_of storeStep
theorem toCells : ToCells := toCells_of grounded
end ExactSeeds.SlotBatch.Joined.Proof.Whole
