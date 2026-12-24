import ExactSeeds.Joined.Proof.WholeCells
import ExactSeeds.Joined.Proof.WholeStore
import ExactSeeds.Joined.Proof.WholeBackShared
/-! # From the ideal world of set-up and engine to worlds in query form -/
namespace ExactSeeds.Joined.Proof.Whole

theorem grounded : Grounded := grounded_of storeStep
theorem toCells : ToCells := toCells_of grounded
end ExactSeeds.Joined.Proof.Whole
