import Adaptive.Side
import Adaptive.Model
import Moulin.PtRedDef
import Model.AS.Stmt
/-! The reductions for shares and parts in phases, under adaptive corruption. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.AX E2E.AS Spec Classical
noncomputable section
/-- The named processes of parties that are not corrupted, read off the shadow. -/
def Shade.stand {α : Type} (x : Shade) (h : α → Nat) (l : List α) : List α := State.stand (x.W, x.s.w, ()) h l
def Shade.replies (x : Shade) (l : List (Nat × Octets × Octets)) : Replies := l.filterMap (replyOf (setupOf x.W0) x.s)
def rpartA : EndA K Played := fun E o U s => rpart U E o (muted U s)
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com)
/-- The play, then the last calls as replies in the model. -/
def advAl (A : AdvA (Cmd XQ) (List (Nat × Octets × Octets))) : RAdvA K (List (Nat × Nat × Vec)) :=
  advLate code room W A fun _ _ o x => upA (replay (x.replies (x.stand (·.1) o)))
def advPt (A : AdvA (Cmd XQ) (List Try)) : RAdvA K Played := advLate code room W A fun _ _ o x => let l := x.stand (·.1) o
  (upA (replay2 (x.replies (l.map Try.call)))).map (·, l, x.s)
def Adaptive.reduceA (A : AdvA (Cmd XQ) (List (Nat × Octets × Octets))) (z : Size) : KemA := kemOf W z (advAl code room W A)
def Adaptive.reduceP (A : AdvA (Cmd XQ) (List Try)) (z : Size) : KemA := kemOf W z (advPt code room W A)
end
end Threshold.Moulin
