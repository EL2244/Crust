import Aeneas
import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Proof.Reader.RefPure

namespace Aggregate.Reader
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (K E2 E4)

open Aeneas.Std in
def _root_.Refine.Aggregate.Meets {α ε σ A : Type} (Rep : σ → Tx → Prop) (R : α → A → Prop) (r : core.result.Result α ε) (s : σ)
    (o : Option (A × Tx)) : Prop :=
  match r, o with
  | .Ok x, some y => R x y.1 ∧ Rep s y.2
  | .Err _, none => True
  | _, _ => False

end Aggregate.Reader
