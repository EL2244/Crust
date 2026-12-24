import Sylvanite.Witness.TokDesk.Moves
import Sylvanite.Witness.TokDesk.Checks
/-! The client itself: runs with exchanges, and objects that overlap. -/
namespace Sylvanite.Tok.Desk.Weak
open Aeneas Aeneas.Std
set_option maxRecDepth 100000

def steps (t : List View) : List (Option Out) := t.map (·.1)
/-- After `past`, both exchanges are granted, a token is shown, and a refill brings two. -/
def after := past ++ [.visits 0 1 2, .rest 0 1] ++ visit 0 9 111 ++ fill 0 10 0#u8 (2 * day) none
def granted (t : List View) : Bool := ((steps t).drop past.length).take 6 =
  [some (.count 1), some (.count 1), some (.count 1), some (.read 2), some (.swap 2), some (.header [])] ∧ (steps t).getLast? = some (some (.count 2))
theorem after_run : ∀ b, holds granted (swapped plain b after) = true := by decide +kernel
def alone : List (Pick lists) := picks past ++ .inr (0, 1, 9, 0) :: picks (fill 0 9 0#u8 (2 * day) none).tail
def picked' (t : List View) : Bool := (steps t)[past.length]? = some (some (.count 1)) ∧ (steps t).getLast? = some (some (.count 2))
theorem alone_run : ∀ b, holds picked' (singled plain b alone) = true := by decide +kernel
def ends (o : Option Out) (t : List View) : Bool := (steps t).getLast? = some o
/-- The run, and its last step if the overlapping object is the client's own or another's. -/
def overlaps : List ((ℕ → List (Swap lists)) × Out × Out) := [(takeRun, .fail .store, .header []), (clearRun, .fail .store, .count 0),
  (peekRun, .fail .store, .swap 4), (holdRun, .fail .store, .put 5), (markRun, .put 4, .read 1), (barRun, .read 3, .swap 2),
  (addRun, .fail .store, .count 2)]
theorem overlap_run : ∀ x ∈ overlaps, holds (ends x.2.1) (direct plain (bare (x.1 0))) = true ∧ holds (ends x.2.2) (direct plain (bare (x.1 1))) = true := by
  simp only [overlaps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel
theorem forget_run : holds (ends (some (.fail .empty))) (direct plain (bare (forgetRun 3).dropLast)) = true := by decide +kernel

end Sylvanite.Tok.Desk.Weak
