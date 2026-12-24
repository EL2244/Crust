import RobustTables.Proof.PassesJoined.Watch
import RobustTables.Proof.PassesJoined.WatchRecord
import RobustTables.Proof.PassesJoined.Signed
import RobustTables.Proof.PassesJoined.Chains
import RobustTables.Proof.PassesJoined.Clashes
import RobustTables.Proof.PassesJoined.Knots
import RobustTables.Proof.PassesJoined.Unsworn
import RobustTables.Proof.PassesJoined.Blanked
import RobustTables.Proof.PassesJoined.SmallMoves
import RobustTables.Proof.PassesJoined.SmallCalls
import RobustTables.Proof.PassesJoined.SmallPair
import RobustTables.Proof.PassesJoined.KeepsRest
import RobustTables.Proof.PassesJoined.KeepsTurn
import RobustTables.Proof.PassesJoined.Prove
import RobustTables.Proof.PassesJoined.Answer
import RobustTables.Proof.PassesJoined.Converse
import RobustTables.Proof.PassesJoined.Summed
import RobustTables.Proof.PassesJoined.Inside
import RobustTables.Proof.PassesJoined.Outer
import RobustTables.Proof.PassesJoined.OrdersPlain
import RobustTables.Proof.PassesJoined.Owns
import RobustTables.Proof.PassesJoined.Verdicts
import RobustTables.Proof.PassesJoined.Account
import RobustTables.Proof.PassesJoined.Apart
import RobustTables.Proof.PassesJoined.Stages
import RobustTables.Proof.PassesJoined.Lists
import RobustTables.Proof.PassesJoined.Opening
import RobustTables.Proof.PassesJoined.Settle
import RobustTables.Proof.PassesJoined.Opens
import RobustTables.Proof.PassesJoined.Walk
import RobustTables.Proof.PassesJoined.Join
import RobustTables.Proof.PassesJoined.Signs

/-! # Blame with joined accounts and the run on messages: the claims -/
namespace RobustTables
namespace Passes.Onward
theorem keeps : Keeps := keeps_of (keepsProve_of recorded) (keepsAnswer_of marginal recorded) (keepsTurn_of marginal recorded) (keepsRest_of marginal recorded)
theorem inward : Inside := inside_of marginal recorded keeps
theorem onMoves : OnMoves := onMoves_of marginal
theorem onSmall : OnSmall := onSmall_of marginal
theorem onTurn : OnTurn := onTurn_of marginal
theorem outer : Outer := outer_of marginal recorded keeps onMoves
theorem along : Along := along_of inward
theorem verdicts : Verdicts := verdicts_of along tells keeps recorded Blame.quorum' onMoves onSmall onProve (onAnswer_of marginal)
theorem stages : Stages := stages_of marginal tells
theorem settled : Settle := settle_of inward (takesList_of marginal) tells owns keeps recorded onTurn (quietly_of marginal) (openingFits tells)
  (opening_of onTurn keeps recorded (quietly_of marginal) tells along) (lists_of onTurn) (accountsFit tells) verdicts summed
theorem walk : Walk := walk_of (plain_of outer inward tells owns keeps recorded onMoves onSmall onTurn marginal)
  (requests_of outer inward tells owns keeps recorded onMoves onSmall onTurn) (account_of verdicts (accountsFit tells) converse inward owns)
  (apart_of inward recorded keeps onSmall (onPair_of marginal) along tells owns) stages settled
  (opens_of outer inward tells owns keeps recorded onMoves onSmall onTurn) recorded
theorem steps : Joining.Steps := ⟨unsworn_holds, blanked_holds, clashes, knots, rarely, signed, forget, counted, recorded,
  first_of outer inward tells owns keeps recorded onMoves onSmall onTurn along starts, stages, walk⟩
end Passes.Onward

theorem joinedProgress : JoinedProgress := joinedProgress_of Passes.Onward.steps
theorem joinedFoul : JoinedFoul := joinedFoul_of Passes.Onward.steps

end RobustTables
