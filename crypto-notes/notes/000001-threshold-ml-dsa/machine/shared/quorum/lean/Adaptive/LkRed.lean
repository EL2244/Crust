import Adaptive.Model
import Adaptive.Side
/-! The reduction for the statement on encrypted shares of responses. -/
namespace Threshold.Moulin.Adaptive
open Skel E2E

noncomputable def reduceL (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : AdvA (Cmd XQ) (List Try))
    (z : Size) : KemA := kemOf W z (advLate code room W A fun _ _ _ _ => .ret ())
end Threshold.Moulin.Adaptive
