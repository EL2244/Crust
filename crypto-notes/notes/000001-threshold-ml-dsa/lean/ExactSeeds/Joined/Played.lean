import ExactSeeds.Joined.Main
import ExactSeeds.Joined.Proof.Transfer
import ExactSeeds.Joined.Witness.WholeWins
/-! # The claims on one run of the game with many keys and of the whole game -/
namespace ExactSeeds.Joined

theorem transfers : Transfers := Proof.transfers
theorem key_signs : KeySigns := Witness.keySigns
theorem whole_signs : WholeSigns := Witness.wholeSigns_of transfers
theorem whole_wins : WholeWins := Witness.wholeWins_of transfers
theorem never_odd : NeverOdd := Witness.Signing.neverOdd
end ExactSeeds.Joined
