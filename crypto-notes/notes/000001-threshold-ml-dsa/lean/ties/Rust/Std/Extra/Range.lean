import Aeneas
/-! # Clone of core::ops::Range -/
open Aeneas Aeneas.Std Result
/-- A clone holds clones of both ends. -/
def core.ops.range.Range.Insts.CoreCloneClone.clone {Idx : Type} (inst : core.clone.Clone Idx)
    (r : core.ops.range.Range Idx) : Result (core.ops.range.Range Idx) := do
  let start ← inst.clone r.start
  let «end» ← inst.clone r.«end»
  ok { start, «end» }
