import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Fidelity.Value
import Refine.Aggregate.Proof.Std
import Refine.Aggregate.Proof.Table.MathPoints
import Rust.AggregateVerify.Funs.Systems
open aggregate_verify aggregate_verify.pins

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Fidelity aggregate_verify

abbrev There : Type := systems.system.System 4#usize × alloc.vec.Vec (Option Usize)

def Siblings [X : aggregate_verify.Ext] (p q : SystemPin) : Prop :=
  (X.files q.pin.files).2.1 = (X.files p.pin.files).2.1 ∧ q.pin.ln = p.pin.ln

inductive Made [aggregate_verify.Ext] (ok : SystemPin → Prop) : SystemPin → There → Prop
  | alone {p t} : ok p → systems.decode p = .ok (some t) → Made ok p t
  | shared {p q w t} : ok p → Made ok q w → Siblings p q → systems.decode_sharing p w.1 = .ok (some t) →
      Made ok p t

end Refine.Aggregate.Load
