import Common.Threshold.Proof.Rounds.Joint
/-! # The order of the goals of a session, and the controls

The general claims relate the goals to each other, to public blame and to forgery. The controls are the schemes and
coordinators that break weaker forms of the goals. Each loses, or is caught by the bound on forgery. -/
namespace Common.Threshold.Rounds.Witness
theorem goals_in_order : Order := order
theorem heard_is_shown : HeardIsShown := heardIsShown
theorem signs_or_forges : SignsOrForges := signsOrForges
theorem session_counts : SessionCounts := sessionCounts
theorem idle_loses : IdleLoses := idleLoses
theorem rule_binds : RuleBinds := ruleBinds
theorem needing_all_stalls : NeedingAllStalls := needingAllStalls
theorem scapegoats_lose : ScapegoatsLose := scapegoatsLose
theorem keyless_fails : KeylessFails := keylessFails
theorem false_key_misleads : FalseKeyMisleads := falseKeyMisleads
theorem flush_is_a_clock : FlushIsAClock := flushIsAClock
theorem nothing_served : NothingServed := nothingServed
theorem padding_serves_nothing : PaddingServesNothing := paddingServesNothing
theorem never_adopts : NeverAdopts := neverAdopts
theorem credulous_judges_lose : CredulousJudgesLose := credulousJudgesLose
theorem guard_passes : GuardPasses := guardPasses
theorem readings_hold : Readings := readings
theorem bad_vote : BadVote := badVote
theorem inverter_forges : InverterForges := inverterForges
theorem thief_fails : ThiefFails := thiefFails
theorem marks_are_uneven : MarksAreUneven := marksAreUneven
theorem shown_abort_gives_blame : ShownAbortGivesBlame := shownAbortGivesBlame
theorem controls_apply : ControlsApply := controlsApply
end Common.Threshold.Rounds.Witness
