import ExactSeeds.SlotBatch.Proof.Prep.Top
import ExactSeeds.SlotBatch.Statement.Matching
import ExactSeeds.SlotBatch.Statement.KeyEngine
import ExactSeeds.SlotBatch.Proof.Prep.KeyTop
/-! # The facts on batches and key generation that the join reads -/
namespace ExactSeeds.SlotBatch.Prep

theorem realizes : Realizes := Proof.realizes
theorem prepares : Design.Computed := Proof.computed
theorem matched : Design.Matched := Proof.matched
theorem keyRealizes : ExactSeeds.Prep.Key.Realizes := ExactSeeds.Prep.Proof.keyRealizes
theorem keyMatched : Key.Design.Matched := Proof.keyMatched
theorem keyComputed : Key.Design.Computed := Proof.keyComputed
theorem keyRealized : Key.Design.Realized := Proof.keyRealized
theorem keyExact : Key.Design.Exact := Proof.keyExact
end ExactSeeds.SlotBatch.Prep
