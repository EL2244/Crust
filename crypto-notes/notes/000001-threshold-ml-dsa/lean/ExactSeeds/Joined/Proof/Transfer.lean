import ExactSeeds.Joined.Proof.TransferFrom
import ExactSeeds.Joined.Proof.TransferKey
import ExactSeeds.Joined.Proof.TransferRaw
/-! # The whole game plays as the game with many keys -/
namespace ExactSeeds.Joined.Proof

theorem transfers : Transfers := Transfer.transfers_of Transfer.toRaw (Transfer.fromRaw_of Transfer.oneKey)
end ExactSeeds.Joined.Proof
