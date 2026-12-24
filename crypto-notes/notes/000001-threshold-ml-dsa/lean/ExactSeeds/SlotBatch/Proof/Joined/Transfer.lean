import ExactSeeds.SlotBatch.Proof.Joined.TransferFrom
import ExactSeeds.SlotBatch.Proof.Joined.TransferKey
import ExactSeeds.SlotBatch.Proof.Joined.TransferRaw
/-! # The whole game plays as the game with many keys -/
namespace ExactSeeds.SlotBatch.Joined.Proof

theorem transfers : Transfers := Transfer.transfers_of Transfer.toRaw (Transfer.fromRaw_of Transfer.oneKey)
end ExactSeeds.SlotBatch.Joined.Proof
