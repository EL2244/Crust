import Sylvanite.Witness.TokDesk.RunsB
import Sylvanite.Witness.TokDesk.RunsC
/-! A late token, a control, and what the last step of each attack is. -/
namespace Sylvanite.Tok.Desk.Weak
open Aeneas Aeneas.Std
set_option maxRecDepth 100000

/-- The visit goes on an hour after its challenge. -/
def tardyRun := join 0 :: noon 0 :: fill 0 1 0#u8 0 (some 3) ++ noon 1 :: knock 0 2 111 ++ tick (day + 46800) :: next 2 2
theorem tardy_run : holds (last (.header [])) (direct tardy (bare tardyRun)) = true := by decide +kernel
theorem tardy_plain : holds (last (.fail .store)) (direct plain (bare tardyRun).dropLast) = true := by decide +kernel

/-- With the lease hidden from `look` but no flaw, the attack on `sticky` fails. -/
theorem sticky_control : shapeCheck noLease stickyRun = false := by decide +kernel

def attacks : List (Kind' × List (Swap lists)) := [(demanding, demandingRun), (keyGated, keyGatedRun), (countGated, countGatedRun),
  (tagged, taggedRun), (repeating, repeatingRun), (oneShelf, oneShelfRun), (keeping, keepingRun), (hasty, hastyRun), (locked, lockedRun),
  (sticky, stickyRun), (timeless, timelessRun), (opening, openingRun), (thrifty, thriftyRun), (punctual, punctualRun), (loyal, loyalRun),
  (dateless, datelessRun), (unleased, unleasedRun), (eager, eagerRun), (clocked, clockedRun), (cramped, crampedRun),
  (telling, tellingRun), (twice, twiceRun), (bare', bareRun)]

/-- The last step is a token, a request or a fetch. -/
def outward (t : List View) : Bool := match t.getLast? with
  | some (some (.header _), _) | some (some (.post ..), _) | some (some (.get ..), _) => true
  | _ => false

set_option maxHeartbeats 1000000 in
theorem attacks_outward : ∀ x ∈ attacks, (holds outward (swapped x.1 false x.2) || holds outward (swapped x.1 true x.2)) = true := by
  simp only [attacks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Sylvanite.Tok.Desk.Weak
