import MoulinHelped.Adaptive.OnBytes.Witness.Always
import MoulinHelped.Adaptive.OnBytes.Witness.Coins
import MoulinHelped.Adaptive.OnBytes.Witness.Kem
import MoulinHelped.Adaptive.OnBytes.Witness.Pads
import MoulinHelped.Adaptive.OnBytes.Witness.Passes
import MoulinHelped.Adaptive.OnBytes.Witness.Quiet
import MoulinHelped.Adaptive.OnBytes.Witness.Won
import MoulinHelped.Adaptive.OnBytes.Witness.Run.Top
/-! # The witnesses for the game on bytes with falls -/
namespace MoulinHelped.Adaptive.OnBytes.Witness.Top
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
theorem fields_unread : FieldsUnread := fieldsUnread
theorem dry_run_agrees : DryRunAgrees := dryRunAgrees
theorem shift_once : ShiftOnce := shiftOnce
theorem start_refused : StartRefused := startRefused
end MoulinHelped.Adaptive.OnBytes.Witness.Top
