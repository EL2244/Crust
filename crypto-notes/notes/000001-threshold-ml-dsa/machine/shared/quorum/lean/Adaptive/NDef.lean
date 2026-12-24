import Adaptive.Model
import Adaptive.Side
import Moulin.NRedDef
import Model.AC.Plea
/-! The reduction for the statement on disputes, under adaptive corruption. -/
namespace Threshold.Moulin.Adaptive
open Skel E2E E2E.AX Spec
noncomputable section
variable (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : AdvA (Cmd XQ) Plea)
def advN : RAdvA K (AC.Heard3 K) := advLate code room W A fun _ _ o x => upA (AC.pleadA (cmtOf (x.W o.1.1) o.1.1) (pleaOf x.W0 o))
def reduceN (z : Size) : KemA := kemOf W z (advN code room W A)
end
end Threshold.Moulin.Adaptive
