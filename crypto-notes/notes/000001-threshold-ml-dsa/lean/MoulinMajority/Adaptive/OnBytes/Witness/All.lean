import MoulinMajority.Adaptive.OnBytes.Witness.Always
import MoulinMajority.Adaptive.OnBytes.Witness.Coins
import MoulinMajority.Adaptive.OnBytes.Witness.Kem
import MoulinMajority.Adaptive.OnBytes.Witness.Passes
import MoulinMajority.Adaptive.OnBytes.Witness.Quiet
import MoulinMajority.Adaptive.OnBytes.Witness.Won
import MoulinMajority.Adaptive.OnBytes.Witness.Run.Top
/-! # The witnesses for the game on bytes with falls -/
namespace MoulinMajority.Adaptive.OnBytes.Witness.Top
theorem premises : Premises := Witness.premises
theorem served : Served := Witness.served
theorem refused : Refused := Witness.refused
theorem changed_ends : ChangedEnds := changedEnds
theorem unchanged_passes : UnchangedPasses := unchangedPasses
theorem keys_from_coins : KeysFromCoins := keysFromCoins
theorem keys_owned : KeysOwned := keysOwned
theorem on_each_path : OnEachPath := onEachPath
theorem kem_term_needed : KemTermNeeded := kemTermNeeded
theorem falls_alone : FallsAloneCostNothing := fallsAlone
theorem fall_after_key : FallAfterKey := Run.fallAfterKey
theorem can_be_won : CanBeWon := canBeWon_of fall_after_key
end MoulinMajority.Adaptive.OnBytes.Witness.Top
