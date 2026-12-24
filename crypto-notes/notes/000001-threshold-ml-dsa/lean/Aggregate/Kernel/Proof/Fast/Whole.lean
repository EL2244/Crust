import Aggregate.Circuit.Statement.Fidelity.Whole
import Aggregate.Kernel.Proof.Fast.BoolTop
import Aggregate.Kernel.Proof.Fast.Fold
import Aggregate.Kernel.Proof.Fast.Link
import Aggregate.Kernel.Proof.Fast.Opening
import Aggregate.Kernel.Proof.Fast.Rows
import Aggregate.Kernel.Proof.Schedule
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.All

open Aggregate.Iop.Fidelity.Pins

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (lb : R → Nat → R)

def parts (c : Cls) (each : Bool) : Top.Parts R (Link.Point R) (Opening.Out R) where
  draw := Rows.draw O c.rows
  r1 := Rows.r1 O c.rows
  link := Link.verify O c.n
  rows := Rows.rows O c.rows
  pushLinks := Link.pushLinks O c.n
  linkEval := Link.linkEval O
  boolean := BoolHalf.boolean O lb (BoolHalf.words O) c.n 7 each
  opening := Opening.verify O (salt O) (sched c)

export Aggregate.Iop.Fidelity.All (Circuit)

export Aggregate.Iop.Fidelity.All (circuits)

export Aggregate.Iop.Fidelity.All (oneMessageBytes)

export Aggregate.Iop.Fidelity.All (ringBytes)

export Aggregate.Iop.Fidelity.All (circuitOf)

end Aggregate.Iop.Fidelity.Fast.All
