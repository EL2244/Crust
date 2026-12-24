import ExactSeeds.SlotBatch.Main
import ExactSeeds.SlotBatch.Proof.Joined.Transfer
import ExactSeeds.SlotBatch.Witness.PlayedWholeWins
/-! # The claims on runs beside corrupt holders, and on one run of the game with many keys and of the whole game, on slots -/
namespace ExactSeeds.SlotBatch

theorem signsBeside : Joined.SignsBeside := Joined.Proof.signsBeside
theorem canSignBeside : Joined.CanSignBeside := Joined.Witness.canSignBeside
theorem transfers : Joined.Transfers := Joined.Proof.transfers
theorem keySigns : Joined.KeySigns := Joined.Witness.keySigns
theorem keysWin : Joined.KeysWin := Joined.Witness.keysWin
theorem wholeSigns : Joined.WholeSigns := Joined.Witness.wholeSigns_of transfers
theorem wholeWins : Joined.WholeWins := Joined.Witness.wholeWins_of transfers
theorem wholeIssues : Joined.WholeIssues := Joined.Witness.wholeIssues_of transfers
theorem neverOdd : Joined.NeverOdd := Joined.Witness.Signing.neverOdd
end ExactSeeds.SlotBatch
