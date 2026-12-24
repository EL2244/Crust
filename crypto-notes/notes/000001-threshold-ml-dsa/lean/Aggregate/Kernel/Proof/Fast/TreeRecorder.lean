import Aggregate.Kernel.Proof.Fast.RingRecorder
import Aggregate.Kernel.Proof.Fast.TreeCore
import Aggregate.Kernel.Proof.Fast.TreeRules
import Aggregate.Trees.Statement.Recorder
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Rules

export Aggregate.Tree.Rec (stack)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (lb : R → Nat → R)

def kind (c : Size) : Core.Kind := { c.kind with basis := fcantor, unfrob := funfrob }

def child (c : Size) (_ : Nat) : M R (Child R (Core.Out R)) := do
  let o ← Core.core O (salt O) (kind c)
  pure ⟨o.stmt, o.fresh, o⟩

def wholeWrap (c : Size) := wrapCircuit O c c.inner.descPre c.inner.coms
  (Near.verify O lb ⟨c.inner, 0, 1, 0, stack⟩) (·.rest.1.clear) (·.rest.2.1) (Core.foldAll O stack)

def wholeJoin (c : Size) := joinCircuit O c (child O c) (Core.foldAll O stack)

def wholeOuter (c : Size) (k : Nat) := outerCircuit O c k (child O c) (Core.foldAll O stack)

end Aggregate.Iop.Fidelity.Fast.Rules
