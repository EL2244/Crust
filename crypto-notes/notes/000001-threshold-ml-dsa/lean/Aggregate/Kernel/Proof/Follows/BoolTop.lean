import Aggregate.Kernel.Proof.Fast.BoolTop
import Aggregate.Kernel.Proof.Follows.BoolHalf
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Fast.BoolHalf

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem sim_BoolHalf_boolean {O : Ops R} {x4 : R → Nat → R} {x5 : Cn R} {x6 : Nat} {x7 : Nat} {x8 : Bool} {x9 : Top.Session R} {x10 : List (Top.Link R)} {x11 : Lc R} {x12 : Nat → List (Lc R) → List (Lc R) → M R (Lc R)} {x12' : Nat → List (Lc R) → List (Lc R) → M R (Lc R)} (hx12 : ∀ y0 y1 y2, Sim (x12 y0 y1 y2) (x12' y0 y1 y2)) :
    SimT (@BoolHalf.boolean R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) (@Fast.BoolHalf.boolean R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12') := by
  unfold BoolHalf.boolean Fast.BoolHalf.boolean
  match x10 with
  | [_, _] => exact SimT.bind (SimT.lift sim_need) fun _ => SimT.bind (sim_BoolHalf_finish (hx12 0) (hx12 1)) fun _ => SimT.pure _
  | [] | [_] | _ :: _ :: _ :: _ => exact SimT.bind (SimT.lift sim_need) fun _ => SimT.pure _

end Aggregate.Iop.Fidelity.Kernel
