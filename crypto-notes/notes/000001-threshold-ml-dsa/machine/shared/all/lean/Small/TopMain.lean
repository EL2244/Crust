import Small.TopLink
import Small.TopArgs
import Small.GlueIn
import Small.GlueOut
import Small.GlueStub
import Small.GlueHook
/-! An entire call, for any relations of steps that have the instructions, the calls of the calling program and the hooks. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

variable {D : Data}
def Data.failed (D : Data) (base : Nat) : Nat → List (List Nat) :=
  match D.piece 1 with
  | some (a, L) => Small.failed D.T base a L
  | none => fun _ => []
theorem no_marks (l : List (List Nat)) : noLeak (l.map .leak) = [] := by simp [noLeak, Ev.isLeak]
theorem turns_puts (ls : List (List Nat)) (k : Unit → Tr) : Turns (puts ls k) [] (ls.map .leak) (k ()) := by
  induction ls with
  | nil => exact .refl _
  | cons l ls ih => exact ih.put l

end Small
