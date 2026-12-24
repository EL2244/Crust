import ExactSeeds.SlotSpecified.Proof.TopClaims
import ExactSeeds.SlotSpecified.Proof.CountWhole
import ExactSeeds.SlotSpecified.Proof.CountOne
/-! # The counts put together -/
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof

theorem counted : Counted := fun H _ _ _ _ _ _ _ C _ _ _ _ K =>
  ⟨fun cap strong β h => wholeCounted K cap strong β h, fun cap strong _ _ f => ownReads cap strong f,
    fun T F opens V r pk => oneKeeps H C K T F opens V r pk⟩
theorem relayed : Relayed := fun _ _ _ _ _ _ _ _ _ _ o _ cap strong h => whole_looks o h cap strong
theorem setupCalls : SetupCalls := fun _ _ _ _ _ _ _ _ _ _ o _ cap strong h => whole_setup o h cap strong
end ExactSeeds.SlotBatch.Joined.Specified.Proof
