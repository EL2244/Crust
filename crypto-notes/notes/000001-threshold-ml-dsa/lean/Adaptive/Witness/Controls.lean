import Adaptive.Statement.ZeroSum
import Adaptive.Statement.Survivor

/-! Small cases that show that the hypotheses of the claims are needed and can be met. -/

namespace Adaptive.Witness

open ZeroSum

/-- Two parties, one label, masks in the group of two elements. -/
def both : Unit → Finset (Fin 2) := fun _ => Finset.univ

/-- Party 0 sends zero and is then corrupted. -/
def sendThenCorrupt : Env (Act 2 Unit (ZMod 2)) (Out 2 Unit (ZMod 2))
  | [] => .send 0 () 0
  | _ => .corrupt 0

/-- The masks that are shown explain the message by the value zero. -/
def Explained : List (Act 2 Unit (ZMod 2) × Out 2 Unit (ZMod 2)) → Prop
  | [(_, .masks e), (_, .message m)] => m = (e () 1).1 - (e () 1).2
  | _ => False

/-- The ideal system with the offset 1 explains the message of a corrupted party. -/
theorem ideal_explains (t : Tape 2 Unit (ZMod 2)) :
    Explained (view (ideal both fun _ => 1) sendThenCorrupt t 2) := by
  show _ = _
  revert t
  decide

/-- The system in which party 0 holds the offset does not, so that party must stay honest. -/
theorem offset_shows (t : Tape 2 Unit (ZMod 2)) :
    ¬ Explained (view (real both fun _ i => if i = 0 then 1 else 0) sendThenCorrupt t 2) := by
  show ¬ (_ = _)
  revert t
  decide

/-- One session with one run, in which the adversary wins exactly if nothing is redrawn. -/
def tight : Survivor.Game Unit Unit Unit where
  weight := fun _ => 1
  next := fun _ tr => if tr = [] then some () else none
  part := fun _ _ => true
  win := fun _ tr => tr.all fun e => !e.2
  survivor := fun _ _ _ => ()

/-- In this game the two ends of the hybrid differ by 1, which is the bound at error 1. -/
theorem tight_ends :
    tight.chance 1 (Survivor.first 0) (fun ω tr => tight.win ω tr = true) = 1 ∧
      tight.chance 1 (Survivor.first 1) (fun ω tr => tight.win ω tr = true) = 0 := by
  constructor <;> simp [Survivor.Game.chance, Survivor.Game.trace, tight, Survivor.first]

end Adaptive.Witness
