import Aggregate.Circuit.Statement.Fidelity.Value
import Refine.Aggregate.Proof.Field.Eq
import Refine.Aggregate.Proof.Field.Two
import Refine.Aggregate.Proof.Table.Loop
import Refine.Aggregate.Proof.Table.MathPoints

namespace Refine.Aggregate.Table
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.KeyLists aggregate_verify
open Aggregate.Iop.Fields (K E2 E4)

def Decides {ε : Type} (P : Prop) : core.result.Result Unit ε → Prop
  | .Ok _ => P
  | .Err _ => ¬ P

end Refine.Aggregate.Table
