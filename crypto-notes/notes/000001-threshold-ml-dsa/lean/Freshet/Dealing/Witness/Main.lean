import Freshet.Dealing.Witness.Design
import Freshet.Dealing.Witness.Run
import Freshet.Dealing.Witness.Controls
import Freshet.Dealing.Witness.FalseRows
import Freshet.Dealing.Witness.CommitteeFit
import Freshet.Dealing.Witness.FiguresLate
import Freshet.Dealing.Witness.Sizes
import Freshet.Dealing.Witness.Wins
import Freshet.Dealing.Witness.SplitKey
import Freshet.Dealing.Witness.Coordinator.Claims
import Freshet.Dealing.Witness.Coordinator.TwoBlocks
import Freshet.Dealing.Witness.UnnumberedTwice
import Freshet.Dealing.Joint
/-! # Freshet, the preparation: the witnesses and controls

The claims are stated in `Witness.Statement`, `Witness.Committee`, `Witness.Coordinator` and `Witness.TwoSessions`, and at the
heads of `Witness.Wins`, `Witness.SplitKey`, `Witness.Unnumbered` and `Witness.UnnumberedTwice`, all under `Freshet.Dealing`. -/
namespace Freshet.Dealing.Witness

/-- The design's setting meets the premise of the seven claims on the preparation. -/
theorem designFit : DesignFit := design_fit
/-- It meets the premises of the joined claims. -/
theorem joinedFit : JoinedFit := joined_fit
/-- Two sessions may serve the same views, and the views game tells their blocks apart. -/
theorem sharedViews : SharedViews := shared_views
/-- At four parties, each kind of request is answered on the way to finalize votes, by moves chosen after the oracles. -/
theorem honestRun : HonestRun := honest_run
/-- One nonce for two views is refused. -/
theorem refusesRepeat : RefusesRepeat := refuses_repeat
/-- A rising table passes at the design. -/
theorem risingPasses : RisingPasses := rising_passes'
/-- A place of a nonce beyond the supply can repeat a place of a nonce within it. -/
theorem beyondSupply : BeyondSupply := beyond_supply
/-- Values off one row fit two rows on two sets of f + 1 parties. -/
theorem twoFits : TwoFits := two_fits'
/-- A party can be shown scores of its own that pass on any holding. -/
theorem ownScores : OwnScores := own_scores
/-- False rows under a held deal occur with positive chance, by guessing digests. -/
theorem falseRowsOccur : FalseRowsOccur := false_rows_occur
/-- Each committee from 4 to 128 parties meets the premises of the joined claims. -/
theorem committeeFit : CommitteeFit := committee_fit
/-- The joined bound in figures, at each committee. -/
theorem joinedFigures : JoinedFigures := joined_figures committee_fit Joint.unforgeable
/-- The same for 2^30 views, with up to 256 attempts at each session. -/
theorem joinedAttempts : JoinedAttempts := joined_attempts committee_fit Joint.unforgeable
/-- The same with leaves and their showing. -/
theorem showingAttempts : ShowingAttempts := showing_attempts committee_fit Joint.showingUnforgeable
/-- The second form of the joined bound in figures, at each committee. -/
theorem lateFigures : LateFigures := late_figures committee_fit Joint.unforgeableLate
/-- The same for 2^30 views, with up to 256 attempts at each session, without and with leaves. -/
theorem lateAttempts : LateAttempts := late_attempts committee_fit Joint.unforgeableLate Joint.showingUnforgeableLate
/-- The printed figure for the locks is the value of their term within a bit. -/
theorem locksValue : LocksValue := locks_value
/-- The sizes that the statements print. -/
theorem sizes : Sizes := sizes'
/-- With an identity scheme that accepts everything, the game is won for sure. -/
theorem laxWins : LaxWins := lax_wins
/-- At the design a forger wins with positive chance by guessing. -/
theorem guessWins : GuessWins := guess_wins
/-- Fit holds with no cover, and the small setting is no setting of the joined bound. -/
theorem limitsOfFit : Unfit := unfit
/-- Two honest parties can hold different keys, by two openings of one digest. -/
theorem splitKeyOccurs : SplitKeyOccurs := split_key_occurs
/-- A plan for the coordinator's run exists in each valid setting with room for its lots. -/
theorem outlineExists : Coordinator.OutlineExists := Coordinator.outline_exists committee_fit
/-- A coordinator's program leads all honest parties to one key and to finalize votes. -/
theorem coordinatorRuns : Coordinator.CoordinatorRuns := Coordinator.coordinator_runs
/-- The shares in these votes give the response of the summed lots. -/
theorem responseAssembles : Coordinator.ResponseAssembles := Coordinator.response_assembles
/-- A known key is forged through an honest vouch, and the reduction carries the win. -/
theorem knownKeyWins : Coordinator.KnownKeyWins := Coordinator.known_key_wins Joint.simulates
/-- The same forger with no vouch loses. -/
theorem noVouchLoses : Coordinator.NoVouchLoses := Coordinator.no_vouch_loses
/-- With lots that are 0, the finalization from honest votes passes the verifier's tests. -/
theorem finalizationPasses : Coordinator.FinalizationPasses := Coordinator.finalization_passes
/-- A coordinator's program leads two sessions to finalize votes, on any two blocks. -/
theorem twoSessions : Coordinator.TwoSessions := Coordinator.two_sessions
/-- Finalizations lose the views game in one session, or in two on one block. -/
theorem votesLose : Coordinator.VotesLose := Coordinator.votes_lose Joint.votesCarry
/-- With lots that are 0, two sessions vote to finalize on one view, and votes on one block make the views game lost. -/
theorem sharedView : Coordinator.SharedView := Coordinator.shared_view Joint.votesCarry Joint.passCarries
/-- Votes on different blocks of one view lose the views game too, unless the two sessions hold one key. -/
theorem twoBlocks : Coordinator.TwoBlocks := Coordinator.two_blocks Joint.votesCarry Joint.restCarries
/-- The rule of one vote holds on runs of two sessions exactly if their blocks are equal or share no record. -/
theorem recordKept : Coordinator.RecordKept := Coordinator.record_kept
/-- Both forms of the bound in figures, on tables whose entries name no session. -/
theorem unnumberedAttempts : UnnumberedAttempts := unnumbered_attempts showingAttempts lateAttempts
/-- There the digest of plan and keys alone parts the tables of two sessions. -/
theorem oneInput : OneInput := one_input
/-- With one session the numbers change nothing. -/
theorem oneSession : OneSession := one_session
/-- That game can be won, and it runs to a finalization. -/
theorem unnumberedRuns : UnnumberedRuns := unnumbered_runs knownKeyWins finalizationPasses
/-- Two sessions run in it on equal entries. -/
theorem unnumberedTwice : UnnumberedTwice := unnumbered_twice

end Freshet.Dealing.Witness
