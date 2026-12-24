import RobustTables.Proof.Passes.Watch
import RobustTables.Proof.Passes.WatchRecord
import RobustTables.Proof.Passes.Signed
import RobustTables.Proof.Passes.Chains
import RobustTables.Proof.Passes.Clashes
import RobustTables.Proof.Passes.Knots
import RobustTables.Proof.Passes.Unsworn
import RobustTables.Proof.Passes.Blanked
import RobustTables.Proof.Passes.SmallMoves
import RobustTables.Proof.Passes.SmallCalls
import RobustTables.Proof.Passes.SmallPair
import RobustTables.Proof.Passes.KeepsRest
import RobustTables.Proof.Passes.KeepsTurn
import RobustTables.Proof.Passes.Prove
import RobustTables.Proof.Passes.Answer
import RobustTables.Proof.Passes.Converse
import RobustTables.Proof.Passes.Summed
import RobustTables.Proof.Passes.Inside
import RobustTables.Proof.Passes.Outer
import RobustTables.Proof.Passes.OrdersPlain
import RobustTables.Proof.Passes.Owns
import RobustTables.Proof.Passes.Verdicts
import RobustTables.Proof.Passes.Account
import RobustTables.Proof.Passes.Apart
import RobustTables.Proof.Passes.Stages
import RobustTables.Proof.Passes.Lists
import RobustTables.Proof.Passes.Opening
import RobustTables.Proof.Passes.Settle
import RobustTables.Proof.Passes.Opens
import RobustTables.Proof.Passes.Walk
import RobustTables.Proof.Passes.Join
import RobustTables.Proof.Passes.Foul.Sworn

/-! # Blame with the run on messages: the claims -/
namespace RobustTables
namespace Passes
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
end Passes

theorem bothProgress : BothProgress := bothProgress_of Passes.steps
theorem bothFoul : BothFoul := bothFoul_of Passes.steps
theorem swornFoul : SwornFoul := swornFoul_of Passes.foulBudget Passes.givenFew

end RobustTables
