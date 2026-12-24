import Common.Threshold.Proof.Schnorr
import Common.Threshold.Proof.Machines
/-! # Controls on faults of machines and on ideal resources

In a toy form of Schnorr signatures, a written-out adversary of at most three moves forges with chance 1 under a restore
if the nonce comes from the run number, under coins that a clone repeats, under a leak of the key, and, with mobile
corruption, under an erasure that did not happen or that a restore of a snapshot undoes. The first two need challenges
on the messages 0 and 1 that always differ. A key that one of two parties holds whole is lost to one adaptive corruption.

The store of backups and coins answers honest machines alone, which departs from the rule on ideal resources. The premise
of the faults on coins bars a list whose signer draws for itself, and so the list over ML-DSA-65. Restores and repeated
coins call the store, so the adaptive lifts do not reach them. From each state the channels, the log and the computation
answer an honest caller without regard to who is corrupt, and they hold nothing back from a corrupt one. -/
namespace Common.Threshold.Witness
theorem schnorr_loses_to_restore : RestoreBreaks := restore_breaks
theorem schnorr_loses_to_repeated_coins : RepeatBreaks := repeat_breaks
theorem schnorr_loses_to_leak : LeakBreaks := leak_breaks
theorem schnorr_loses_without_erasure : KeepingBreaks := keeping_breaks
theorem schnorr_loses_to_backup : BackupBreaks := backup_breaks
theorem whole_key_is_seized : SeizureBreaks := seizure_breaks
theorem store_is_hidden : StoreStaysHidden := store_stays_hidden
theorem tossed_list_has_plain_signer : TossedListDrawsNothing := tossed_list_draws_nothing
theorem resources_fair : ResourcesAreFair := resources_are_fair
theorem list_over_mldsa_is_not_tossed : ListOverMldsaNotTossed := list_over_mldsa_not_tossed
theorem faults_call_the_store : FaultsCallTheStore := call_the_store
end Common.Threshold.Witness
