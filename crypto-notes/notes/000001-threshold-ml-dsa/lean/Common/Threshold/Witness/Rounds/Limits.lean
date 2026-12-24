import Common.Threshold.Proof.Rounds.Vouching
/-! # What the form of a claim adds, and what the goals still leave out: the theorems -/
namespace Common.Threshold.Rounds.Witness
theorem prober_is_refused : ProberIsRefused := proberIsRefused
theorem form_is_cheap : FormIsCheap := formIsCheap
theorem copier_passes : CopierPasses := copierPasses
theorem law_binds : LawBinds := lawBinds
theorem thin_move_misleads : ThinMoveMisleads := thinMoveMisleads
theorem late_holder_counts : LateHolderCounts := lateHolderCounts
theorem unerased_passes : UnerasedPasses := unerasedPasses
theorem refusals_excused : RefusalsExcused := refusalsExcused
theorem picks_bind : PicksBind := picksBind
theorem move_back_fails : MoveBackFails := moveBackFails
theorem spent_key_fails : SpentKeyFails := spentKeyFails
theorem spent_elsewhere_fails : SpentElsewhereFails := spentElsewhereFails
theorem long_range_is_due : LongRangeIsDue := longRangeIsDue
end Common.Threshold.Rounds.Witness
