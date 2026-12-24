-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hadamard
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Program
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::blocks::by_coefficient]: loop body 1:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.blocks.by_coefficient_loop0_loop0.body
  (program1 : program.Program) (x : program.Wires) (k : Std.Usize)
  (c : Std.Usize) (u : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some q =>
    let i ← q % c
    let s ← q / c
    let i1 ← c * u
    let i2 ← i1 + i
    let i3 ← k * i2
    let i4 ← i3 + s
    let w ← program.Program.at program1 x i4
    let wires1 ← alloc.vec.Vec.push wires w
    ok (cont (iter1, wires1))

/-- [moulin_majority_full::packed::blocks::by_coefficient]: loop 1:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.blocks.by_coefficient_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (x : program.Wires) (k : Std.Usize) (c : Std.Usize)
  (wires : alloc.vec.Vec program.Wire) (u : Std.Usize) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, wires1) => packed.blocks.by_coefficient_loop0_loop0.body
      program1 x k c u iter1 wires1)
    (iter, wires)

/-- [moulin_majority_full::packed::blocks::by_coefficient]: loop body 0:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.blocks.by_coefficient_loop0.body
  (program1 : program.Program) (x : program.Wires) (k : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some u =>
    let wires1 ←
      packed.blocks.by_coefficient_loop0_loop0
        { start := 0#usize, «end» := 256#usize } program1 x k c wires u
    ok (cont (iter1, wires1))

/-- [moulin_majority_full::packed::blocks::by_coefficient]: loop 0:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.blocks.by_coefficient_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (x : program.Wires) (k : Std.Usize) (c : Std.Usize)
  (wires : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, wires1) => packed.blocks.by_coefficient_loop0.body program1 x
      k c iter1 wires1)
    (iter, wires)

/-- [moulin_majority_full::packed::blocks::by_coefficient]:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
def _root_.moulin_majority_full.packed.blocks.by_coefficient
  (program1 : program.Program) (x : program.Wires) (k : Std.Usize)
  (c : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len x
  let i1 ← k * c
  let units ← i / i1
  let i2 ← program.Wires.impl.len x
  let i3 ← units * k
  let i4 ← i3 * c
  massert (i2 = i4)
  let i5 ← c * k
  massert (i5 >= 256#usize)
  let i6 ← 256#usize * units
  let wires := alloc.vec.Vec.with_capacity program.Wire i6
  let wires1 ←
    packed.blocks.by_coefficient_loop0 { start := 0#usize, «end» := units }
      program1 x k c wires
  let s := alloc.vec.Vec.deref wires1
  program.Program.list program1 s

/-- [moulin_majority_full::packed::blocks::across_units]: loop body 2:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.blocks.across_units_loop0_loop0_loop0.body
  (program1 : program.Program) (x : program.Wires) (c : Std.Usize)
  (b : Std.Usize) (a : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec program.Wire) (factors : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec field.Fp)) ((alloc.vec.Vec program.Wire) ×
    (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wires, factors))
  | some i =>
    let i1 ← c * b
    let i2 ← i1 + i
    let w ← program.Program.at program1 x i2
    let wires1 ← alloc.vec.Vec.push wires w
    let i3 ← hadamard.pal a b
    let f ← field.Fp.from_i64 i3
    let factors1 ← alloc.vec.Vec.push factors f
    ok (cont (iter1, wires1, factors1))

/-- [moulin_majority_full::packed::blocks::across_units]: loop 2:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.blocks.across_units_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (x : program.Wires) (c : Std.Usize) (b : Std.Usize)
  (wires : alloc.vec.Vec program.Wire) (factors : alloc.vec.Vec field.Fp)
  (a : Std.Usize) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, wires1, factors1) =>
      packed.blocks.across_units_loop0_loop0_loop0.body program1 x c b a iter1
      wires1 factors1)
    (iter, wires, factors)

/-- [moulin_majority_full::packed::blocks::across_units]: loop body 1:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.blocks.across_units_loop0_loop0.body
  (program1 : program.Program) (x : program.Wires) (c : Std.Usize)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec program.Wire) (factors : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec field.Fp)) ((alloc.vec.Vec program.Wire) ×
    (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wires, factors))
  | some a =>
    let (wires1, factors1) ←
      packed.blocks.across_units_loop0_loop0_loop0
        { start := 0#usize, «end» := c } program1 x c b wires factors a
    ok (cont (iter1, wires1, factors1))

/-- [moulin_majority_full::packed::blocks::across_units]: loop 1:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.blocks.across_units_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (x : program.Wires) (c : Std.Usize) (b : Std.Usize)
  (wires : alloc.vec.Vec program.Wire) (factors : alloc.vec.Vec field.Fp) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, wires1, factors1) =>
      packed.blocks.across_units_loop0_loop0.body program1 x c b iter1 wires1
      factors1)
    (iter, wires, factors)

/-- [moulin_majority_full::packed::blocks::across_units]: loop body 0:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.blocks.across_units_loop0.body
  (x : program.Wires) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program)
  (inputs : alloc.vec.Vec (program.Wires × program.By)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (program.Wires × program.By))) (program.Program ×
    (alloc.vec.Vec (program.Wires × program.By))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, inputs))
  | some b =>
    let i ← hadamard.PALEY * c
    let wires := alloc.vec.Vec.with_capacity program.Wire i
    let i1 ← hadamard.PALEY * c
    let factors := alloc.vec.Vec.with_capacity field.Fp i1
    let (wires1, factors1) ←
      packed.blocks.across_units_loop0_loop0
        { start := 0#usize, «end» := hadamard.PALEY } program1 x c b wires
        factors
    let s := alloc.vec.Vec.deref wires1
    let (wires2, program2) ← program.Program.list program1 s
    let s1 := alloc.vec.Vec.deref factors1
    let (factors2, program3) ← program.Program.keep program2 s1
    let b1 ← program.By.kept field.Fp.ONE factors2
    let inputs1 ← alloc.vec.Vec.push inputs (wires2, b1)
    ok (cont (iter1, program3, inputs1))

/-- [moulin_majority_full::packed::blocks::across_units]: loop 0:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.blocks.across_units_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (x : program.Wires) (c : Std.Usize)
  (inputs : alloc.vec.Vec (program.Wires × program.By)) :
  Result (program.Program × (alloc.vec.Vec (program.Wires × program.By)))
  := do
  loop
    (fun (iter1, program2, inputs1) => packed.blocks.across_units_loop0.body x
      c iter1 program2 inputs1)
    (iter, program1, inputs)

/-- [moulin_majority_full::packed::blocks::across_units]:
    Source: 'moulin/majority-full/src/packed/blocks.rs' -/
def _root_.moulin_majority_full.packed.blocks.across_units
  (program1 : program.Program) (x : program.Wires) (c : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len x
  let i1 ← hadamard.PALEY * c
  massert (i = i1)
  let inputs :=
    alloc.vec.Vec.with_capacity (program.Wires × program.By) hadamard.PALEY
  let (program2, inputs1) ←
    packed.blocks.across_units_loop0
      { start := 0#usize, «end» := hadamard.PALEY } program1 x c inputs
  let s := alloc.vec.Vec.deref inputs1
  program.Program.lanes program2 s

end moulin_majority_full
