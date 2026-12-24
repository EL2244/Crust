import RobustTables.Proof.Blame.Join
import RobustTables.Proof.Blame.Budget
import RobustTables.Proof.Blame.WatchRun
import RobustTables.Proof.Blame.WatchRecord
import RobustTables.Proof.Blame.Chains
import RobustTables.Proof.Blame.Signed
import RobustTables.Proof.Blame.SmallKeeps
import RobustTables.Proof.Blame.Prove
import RobustTables.Proof.Blame.Answer
import RobustTables.Proof.Blame.Quorum
import RobustTables.Proof.Blame.Inside
import RobustTables.Proof.Blame.Outer
import RobustTables.Proof.Blame.Owns
import RobustTables.Proof.Blame.Orders
import RobustTables.Proof.Blame.Verdicts
import RobustTables.Proof.Blame.Converse
import RobustTables.Proof.Blame.Account
import RobustTables.Proof.Blame.Apart
import RobustTables.Proof.Blame.Walk
import RobustTables.Proof.Sworn

/-! # Blame with accounts as messages: the claim -/
namespace RobustTables
namespace Blame
theorem keeps : Keeps := keeps_of (keepsProve_of recorded) (keepsAnswer_of marginal recorded) (keepsRest_of marginal recorded)
theorem inner : Inside := inside_of marginal recorded keeps
theorem outer : Outer := outer_of marginal recorded keeps
theorem account : Account := account_of (verdicts_of (along_of inner) tells keeps recorded quorum' converse (onMoves_of marginal) (onSmall_of marginal) onProve
  (onAnswer_of marginal)) inner tells owns
theorem walk : Walk := walk_of (plain_of outer inner tells owns keeps recorded (onMoves_of marginal) (onSmall_of marginal))
  (requests_of outer inner tells owns keeps recorded (onMoves_of marginal) (onSmall_of marginal)) account
  (apart_of inner recorded keeps (onSmall_of marginal) (onPair_of marginal) (along_of inner) tells owns quorum') recorded
theorem first : First := first_of outer inner tells owns keeps recorded (onMoves_of marginal) (onSmall_of marginal) starts
end Blame
open Blame

theorem swornProgress : SwornProgress := swornProgress_of swornSim Sworn.feigned Sworn.clashes budget Blame.recorded forget counted rarely signed first walk

end RobustTables
