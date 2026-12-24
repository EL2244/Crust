-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Gadgets
import Rust.MoulinMPC.Funs.Program
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::gadgets::long::{moulin_mpc::gadgets::Signs}::values]:
    Source: 'moulin/mpc/src/gadgets/long.rs' -/
def _root_.moulin_mpc.gadgets.long.Signs.values
  (self : gadgets.Signs) (program1 : program.Program) :
  Result (program.Wires × program.Program)
  := do
  let i ← gadgets.Signs.times self moulin_core.field.Fp.ONE
  let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  program.Program.lanes program1 s

/-- [moulin_mpc::gadgets::long::{moulin_mpc::gadgets::Signs}::by]:
    Source: 'moulin/mpc/src/gadgets/long.rs' -/
def _root_.moulin_mpc.gadgets.long.Signs.by
  (self : gadgets.Signs) (program1 : program.Program) (values : program.Wires)
  (masks : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  program.Program.times_sign program1 self.a self.inverses values masks

/-- [moulin_mpc::gadgets::long::{moulin_mpc::gadgets::Noise}::compare_under]: loop body 0:
    Source: 'moulin/mpc/src/gadgets/long.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.long.Noise.compare_under_loop0.body
  (thresholds : Array Std.U64 13#usize) (iter : core.ops.range.Range Std.Usize)
  (self : gadgets.Noise) (program1 : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gadgets.Noise ×
    program.Program) (gadgets.Noise × program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some row =>
    let (u, _, _) ← Array.index_usize moulin_core.dist.THRESHOLDS row
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.numbers u
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.pairs u
    let i ← Array.index_usize thresholds row
    let (c, program2) ←
      gadgets.Comparisons.push self.comparisons program1 w w1 i
    ok (cont (iter1, { self with comparisons := c }, program2))

/-- [moulin_mpc::gadgets::long::{moulin_mpc::gadgets::Noise}::compare_under]: loop 0:
    Source: 'moulin/mpc/src/gadgets/long.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.long.Noise.compare_under_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) (thresholds : Array Std.U64 13#usize) :
  Result (gadgets.Noise × program.Program)
  := do
  loop
    (fun (iter1, self1, program2) =>
      gadgets.long.Noise.compare_under_loop0.body thresholds iter1 self1
      program2)
    (iter, self, program1)

/-- [moulin_mpc::gadgets::long::{moulin_mpc::gadgets::Noise}::compare_under]: loop body 1:
    Source: 'moulin/mpc/src/gadgets/long.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.long.Noise.compare_under_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gadgets.Noise ×
    program.Program) (gadgets.Noise × program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some c =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.numbers c
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.pairs c
    let i ← moulin_core.field.P
    let (c1, program2) ←
      gadgets.Comparisons.push self.comparisons program1 w w1 i
    ok (cont (iter1, { self with comparisons := c1 }, program2))

/-- [moulin_mpc::gadgets::long::{moulin_mpc::gadgets::Noise}::compare_under]: loop 1:
    Source: 'moulin/mpc/src/gadgets/long.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.long.Noise.compare_under_loop1
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) :
  Result (gadgets.Noise × program.Program)
  := do
  loop
    (fun (iter1, self1, program2) =>
      gadgets.long.Noise.compare_under_loop1.body iter1 self1 program2)
    (iter, self, program1)

/-- [moulin_mpc::gadgets::long::{moulin_mpc::gadgets::Noise}::compare_under]:
    Source: 'moulin/mpc/src/gadgets/long.rs' -/
def _root_.moulin_mpc.gadgets.long.Noise.compare_under
  (self : gadgets.Noise) (program1 : program.Program)
  (thresholds : Array Std.U64 13#usize) :
  Result (gadgets.Noise × program.Program)
  := do
  let s ← lift (Array.to_slice moulin_core.dist.THRESHOLDS)
  let i := Slice.len s
  let (self1, program2) ←
    gadgets.long.Noise.compare_under_loop0 { start := 0#usize, «end» := i }
      self program1 thresholds
  let i1 ← moulin_core.dist.NUMBERS + moulin_core.dist.CANDIDATES
  gadgets.long.Noise.compare_under_loop1
    { start := moulin_core.dist.NUMBERS, «end» := i1 } self1 program2

end moulin_mpc
