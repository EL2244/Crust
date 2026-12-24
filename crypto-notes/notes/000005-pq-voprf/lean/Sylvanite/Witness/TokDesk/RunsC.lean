import Sylvanite.Witness.TokDesk.Moves
import Sylvanite.Witness.TokDesk.Checks
/-! The client itself: each part of its state and each bit shows. -/
namespace Sylvanite.Tok.Desk.Weak
open Aeneas Aeneas.Std
set_option maxRecDepth 100000

def noTried := masked fun m => { m with tried := fun _ => false }
def noKept := masked fun m => { m with kept := false }
def noLease := masked fun m => { m with lease := 0 }
def noNext := masked fun m => { m with purse := fun b => if b then 0 else m.purse b }
def noNow := masked fun m => { m with purse := fun b => if b then m.purse b else 0 }
def noLead := masked fun m => { m with lead := 0 }
theorem tried_run : shapeCheck noTried triedRun = true := by decide +kernel
theorem kept_run : shapeCheck noKept keptRun = true := by decide +kernel
theorem lease_run : shapeCheck noLease leaseRun = true := by decide +kernel
theorem next_run : shapeCheck noNext nextRun = true := by decide +kernel
theorem now_run : shapeCheck noNow nowRun = true := by decide +kernel
theorem open_run : shapeCheck noLead openRun = true := by decide +kernel
theorem close_run : shapeCheck noLead closeRun = true := by decide +kernel
theorem turn_run : shapeCheck noLead turnRun = true := by decide +kernel
/-- After `l`, the first `n` moves of a refill of cell 0, on one of two clients. -/
def pick (l : List (Swap lists)) (h date n : ℕ) : List (Pick lists) := picks l ++ .inr (0, 1, h, 0) :: picks (((begins 0 h 0#u8 date none).take n).tail)
theorem tried_one : oneCheck noTried (pick (triedRun.take 37) 3 0 11) = true := by decide +kernel
theorem kept_one : oneCheck noKept (pick (keptRun.take 21) 2 day 9) = true := by decide +kernel
theorem telling_one : oneCheck telling (pick (both ++ noon 0 :: wrong 0 1 1#u8 0 (some 3) ++ denied 1 2 1#u8 0 (some 3)) 3 0 11) = true := by decide +kernel

end Sylvanite.Tok.Desk.Weak
