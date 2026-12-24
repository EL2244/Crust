-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Layout
import Rust.MoulinMPC.Funs.Maps
import Rust.MoulinMPC.Models.Supplied
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::program::{moulin_mpc::program::Source}::times]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Source.times
  (self : program.Source) (x : moulin_core.field.Fp)
  (stored : Slice moulin_core.field.Fp) (opened : Slice moulin_core.field.Fp)
  (i : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  match self with
  | program.Source.Nothing _ _ => ok x
  | program.Source.Opened first step =>
    let i1 ← lift (UScalar.cast .Usize first)
    let i2 ← lift (UScalar.cast .Usize step)
    let i3 ← i2 * i
    let i4 ← i1 + i3
    let f ← Slice.index_usize opened i4
    moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul x f
  | program.Source.Stored first _ =>
    let i1 ← lift (UScalar.cast .Usize first)
    let i2 ← i1 + i
    let f ← Slice.index_usize stored i2
    moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul x f

/-- [moulin_mpc::program::{moulin_mpc::program::Factor}::lane]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Factor.lane
  (self : program.Factor) (stored : Slice moulin_core.field.Fp)
  (opened : Slice moulin_core.field.Fp) (i : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let f ← program.Source.times self.first self.scale stored opened i
  program.Source.times self.second f stored opened i

/-- [moulin_mpc::program::{moulin_mpc::program::Wires}::wire]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.wire
  (self : program.Wires) (lists : Slice program.Wire) (i : Std.Usize) :
  Result Std.Usize
  := do
  if self.listed = 0#u32
  then
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← self.step * i1
    let i3 ← self.at + i2
    ok (UScalar.cast .Usize i3)
  else
    let i1 ← lift (UScalar.cast .Usize self.at)
    let i2 ← i1 + i
    let w ← Slice.index_usize lists i2
    ok (UScalar.cast .Usize w)

/-- [moulin_mpc::program::{moulin_mpc::program::Wires}::len]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.impl.len (self : program.Wires) : Result Std.Usize := do
  ok (UScalar.cast .Usize self.len)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::hand_input]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.hand_input_loop.body
  (self : program.Program) (out : Std.Usize) (w : program.Wires)
  (f : program.Factor) (iter : core.ops.range.Range Std.Usize)
  (weights : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let s := alloc.vec.Vec.deref self.lists
    let wire1 ← program.Wires.wire w s i
    let f1 ← Slice.index_usize weights wire1
    let i1 ← out + i
    let f2 ← Slice.index_usize weights i1
    let s1 := alloc.vec.Vec.deref self.stored
    let s2 := alloc.vec.Vec.deref self.values
    let f3 ← program.Factor.lane f s1 s2 i
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 f3
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f1 f4
    let s3 ← Slice.update weights wire1 f5
    ok (cont (iter1, s3))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::hand_input]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.hand_input_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : Std.Usize) (w : program.Wires) (f : program.Factor)
  (weights : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, weights1) => program.Program.hand_input_loop.body self out w f
      iter1 weights1)
    (iter, weights)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::hand_input]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.hand_input
  (self : program.Program) (out : Std.Usize) (input : program.Input)
  (weights : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← program.Wires.impl.len input.wires
  program.Program.hand_input_loop { start := 0#usize, «end» := i } self out
    input.wires input.factor weights

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::hand_down]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.hand_down_loop0.body
  (self : program.Program) (out : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some j =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Term)
        self.terms j
    let i := t.wire
    let wire1 ← lift (UScalar.cast .Usize i)
    let f ← Slice.index_usize weights wire1
    let f1 ← Slice.index_usize weights out
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Term)
        self.terms j
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 t1.factor
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f2
    let s ← Slice.update weights wire1 f3
    ok (cont (iter1, s))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::hand_down]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.hand_down_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (weights : Slice moulin_core.field.Fp) (out : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, weights1) => program.Program.hand_down_loop0.body self out
      iter1 weights1)
    (iter, weights)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::hand_down]: loop body 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.hand_down_loop1.body
  (self : program.Program) (out : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Input)
        self.inputs j
    let weights1 ← program.Program.hand_input self out i weights
    ok (cont (iter1, weights1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::hand_down]: loop 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.hand_down_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (weights : Slice moulin_core.field.Fp) (out : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, weights1) => program.Program.hand_down_loop1.body self out
      iter1 weights1)
    (iter, weights)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::hand_down]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.hand_down
  (self : program.Program) (node : program.Node)
  (weights : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let out ← lift (UScalar.cast .Usize node.out)
  let len ← lift (UScalar.cast .Usize node.len)
  let first ← lift (UScalar.cast .Usize node.first)
  match node.kind with
  | program.Kind.Terms =>
    let i ← lift (UScalar.cast .Usize node.count)
    let i1 ← first + i
    program.Program.hand_down_loop0 { start := first, «end» := i1 } self
      weights out
  | program.Kind.Lanes =>
    let i ← lift (UScalar.cast .Usize node.count)
    let i1 ← first + i
    program.Program.hand_down_loop1 { start := first, «end» := i1 } self
      weights out
  | program.Kind.Mapped map =>
    let i ← out + len
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp)
        weights { start := out, «end» := i }
    let s1 ← maps.Map.transpose map s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Input)
        self.inputs first
    let weights1 := index_mut_back s1
    program.Program.hand_input self out i1 weights1

/-- [moulin_mpc::program::{moulin_mpc::program::Wire}::slot]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wire.slot (place : Std.Usize) : Result program.Wire := do
  let i ← lift (UScalar.cast .U32 place)
  ok i

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::one]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.one (self : program.Program) : Result program.Wire := do
  let r ← layout.Layout.products self.layout
  program.Wire.slot r.end

/-- [moulin_mpc::program::outside::{moulin_mpc::program::Program}::hand_outside]: loop body 1:
    Source: 'moulin/mpc/src/program/outside.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.outside.Program.hand_outside_loop0_loop0.body
  (v : alloc.vec.Vec program.Wire) (input : program.Wires)
  (back : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let s := alloc.vec.Vec.deref v
    let wire1 ← program.Wires.wire input s i
    let f ← Slice.index_usize weights wire1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) back i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let s1 ← Slice.update weights wire1 f2
    ok (cont (iter1, s1))

/-- [moulin_mpc::program::outside::{moulin_mpc::program::Program}::hand_outside]: loop 1:
    Source: 'moulin/mpc/src/program/outside.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.outside.Program.hand_outside_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Wire)
  (weights : Slice moulin_core.field.Fp) (input : program.Wires)
  (back : alloc.vec.Vec moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, weights1) =>
      program.outside.Program.hand_outside_loop0_loop0.body v input back iter1
      weights1)
    (iter, weights)

/-- [moulin_mpc::program::outside::{moulin_mpc::program::Program}::hand_outside]: loop body 0:
    Source: 'moulin/mpc/src/program/outside.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.outside.Program.hand_outside_loop0.body
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Wire)
  (v2 : alloc.vec.Vec program.outside.Outside) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (weights : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.outside.Outside) v2 k
    if o1.node = n
    then
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) v n
      let out ← lift (UScalar.cast .Usize n1.out)
      let n2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) v n
      let len ← lift (UScalar.cast .Usize n2.len)
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.outside.Outside) v2 k
      let o3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.outside.Outside) v2 k
      let i ← out + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp)
          weights { start := out, «end» := i }
      let back ← program.outside.supplied.Supplied.transpose o3.map s
      let i1 := alloc.vec.Vec.len back
      let i2 ← program.Wires.impl.len o2.input
      massert (i1 = i2)
      let i3 := alloc.vec.Vec.len back
      let weights1 ←
        program.outside.Program.hand_outside_loop0_loop0
          { start := 0#usize, «end» := i3 } v1 weights o2.input back
      ok (cont (iter1, weights1))
    else ok (cont (iter1, weights))

/-- [moulin_mpc::program::outside::{moulin_mpc::program::Program}::hand_outside]: loop 0:
    Source: 'moulin/mpc/src/program/outside.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.outside.Program.hand_outside_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Wire)
  (v2 : alloc.vec.Vec program.outside.Outside) (n : Std.Usize)
  (weights : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, weights1) => program.outside.Program.hand_outside_loop0.body v
      v1 v2 n iter1 weights1)
    (iter, weights)

/-- [moulin_mpc::program::outside::{moulin_mpc::program::Program}::hand_outside]:
    Source: 'moulin/mpc/src/program/outside.rs' -/
def _root_.moulin_mpc.program.outside.Program.hand_outside
  (self : program.Program) (n : Std.Usize)
  (weights : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := alloc.vec.Vec.len self.outside
  program.outside.Program.hand_outside_loop0 { start := 0#usize, «end» := i }
    self.nodes self.lists self.outside n weights

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::weigh]: loop body 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.weigh_loop0_loop0.body
  (v : alloc.vec.Vec program.Wire) (v1 : alloc.vec.Vec moulin_core.field.Fp)
  (drawn : alloc.vec.Vec moulin_core.field.Fp) (wires : program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec moulin_core.field.Fp) (total : moulin_core.field.Fp)
  (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × moulin_core.field.Fp × Std.Usize) ((alloc.vec.Vec
    moulin_core.field.Fp) × moulin_core.field.Fp × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, total, place))
  | some i =>
    let weight ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) drawn place
    let s := alloc.vec.Vec.deref v
    let wire1 ← program.Wires.wire wires s i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) weights wire1
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f weight
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) weights wire1
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 place
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f2
    let total1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add total f3
    let place1 ← place + 1#usize
    let weights1 := index_mut_back f1
    ok (cont (iter1, weights1, total1, place1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::weigh]: loop 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.weigh_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Wire)
  (v1 : alloc.vec.Vec moulin_core.field.Fp)
  (drawn : alloc.vec.Vec moulin_core.field.Fp)
  (weights : alloc.vec.Vec moulin_core.field.Fp) (total : moulin_core.field.Fp)
  (place : Std.Usize) (wires : program.Wires) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × moulin_core.field.Fp ×
    Std.Usize)
  := do
  loop
    (fun (iter1, weights1, total1, place1) =>
      program.Program.weigh_loop0_loop0.body v v1 drawn wires iter1 weights1
      total1 place1)
    (iter, weights, total, place)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::weigh]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.weigh_loop0.body
  (v : alloc.vec.Vec program.Wire) (v1 : alloc.vec.Vec program.Wires)
  (v2 : alloc.vec.Vec moulin_core.field.Fp)
  (drawn : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec moulin_core.field.Fp) (total : moulin_core.field.Fp)
  (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × moulin_core.field.Fp × Std.Usize) ((alloc.vec.Vec
    moulin_core.field.Fp) × moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, total))
  | some v3 =>
    let wires ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        v1 v3
    let i ← program.Wires.impl.len wires
    let (weights1, total1, place1) ←
      program.Program.weigh_loop0_loop0 { start := 0#usize, «end» := i } v v2
        drawn weights total place wires
    ok (cont (iter1, weights1, total1, place1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::weigh]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Wire)
  (v1 : alloc.vec.Vec program.Wires) (v2 : alloc.vec.Vec moulin_core.field.Fp)
  (drawn : alloc.vec.Vec moulin_core.field.Fp)
  (weights : alloc.vec.Vec moulin_core.field.Fp) (total : moulin_core.field.Fp)
  (place : Std.Usize) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, weights1, total1, place1) => program.Program.weigh_loop0.body
      v v1 v2 drawn iter1 weights1 total1 place1)
    (iter, weights, total, place)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::weigh]: loop body 2:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.weigh_loop1.body
  (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term) (v2 : alloc.vec.Vec program.Input)
  (v3 : alloc.vec.Vec program.Wire) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec moulin_core.field.Fp) (v6 : alloc.vec.Vec program.Wires)
  (i1 : Std.Usize) (i2 : Std.Usize) (v7 : alloc.vec.Vec moulin_core.field.Fp)
  (v8 : alloc.vec.Vec Std.U32) (i3 : Std.Usize) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec program.outside.Outside)
  (weights : alloc.vec.Vec moulin_core.field.Fp) (n : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec moulin_core.field.Fp) × Std.Usize)
    (alloc.vec.Vec moulin_core.field.Fp))
  := do
  if n > 0#usize
  then
    let n1 ← n - 1#usize
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v n1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weights)
    let s2 ←
      program.Program.hand_down
        {
          layout := l,
          shares := s,
          holds_shares := b,
          wires := i,
          nodes := v,
          terms := v1,
          inputs := v2,
          lists := v3,
          greatest := v4,
          stored := v5,
          opening := v6,
          returned := i1,
          count := i2,
          values := v7,
          waiting := v8,
          floor := i3,
          used := v9,
          outside := v10
        } n2 s1
    let weights1 := deref_mut_back s2
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut weights1)
    let s4 ←
      program.outside.Program.hand_outside
        {
          layout := l,
          shares := s,
          holds_shares := b,
          wires := i,
          nodes := v,
          terms := v1,
          inputs := v2,
          lists := v3,
          greatest := v4,
          stored := v5,
          opening := v6,
          returned := i1,
          count := i2,
          values := v7,
          waiting := v8,
          floor := i3,
          used := v9,
          outside := v10
        } n1 s3
    let weights2 := deref_mut_back1 s4
    ok (cont (weights2, n1))
  else ok (done weights)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::weigh]: loop 2:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.weigh_loop1
  (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term) (v2 : alloc.vec.Vec program.Input)
  (v3 : alloc.vec.Vec program.Wire) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec moulin_core.field.Fp) (v6 : alloc.vec.Vec program.Wires)
  (i1 : Std.Usize) (i2 : Std.Usize) (v7 : alloc.vec.Vec moulin_core.field.Fp)
  (v8 : alloc.vec.Vec Std.U32) (i3 : Std.Usize) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec program.outside.Outside)
  (weights : alloc.vec.Vec moulin_core.field.Fp) (n : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (weights1, n1) => program.Program.weigh_loop1.body l s b i v v1 v2 v3
      v4 v5 v6 i1 i2 v7 v8 i3 v9 v10 weights1 n1)
    (weights, n)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::weigh]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.weigh
  (self : program.Program) (stream : moulin_core.hash.Stream) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × moulin_core.field.Fp)
  := do
  let i := alloc.vec.Vec.len self.values
  massert (self.count = i)
  let drawn ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO self.count
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ stream ] : Array
      moulin_core.hash.Stream 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut drawn)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 0#usize ]))
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ true ]))
  let s3 ←
    moulin_core.hash.draws_into
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar ret self.count s s1 s2
  let weights ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO self.wires
  let i1 := alloc.vec.Vec.len self.opening
  let drawn1 := deref_mut_back s3
  let (weights1, total) ←
    program.Program.weigh_loop0 { start := 0#usize, «end» := i1 } self.lists
      self.opening self.values drawn1 weights moulin_core.field.Fp.ZERO 0#usize
  let n := alloc.vec.Vec.len self.nodes
  let weights2 ←
    program.Program.weigh_loop1 self.layout self.shares self.holds_shares
      self.wires self.nodes self.terms self.inputs self.lists self.greatest
      self.stored self.opening self.returned self.count self.values
      self.waiting self.floor self.used self.outside weights1 n
  let w ← program.Program.one self
  let one ← lift (UScalar.cast .Usize w)
  let constant ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) weights2 one
  let weights3 ← alloc.vec.Vec.truncate Global weights2 one
  let f ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub total constant
  ok (weights3, f)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::add_input]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.add_input_loop.body
  (v : alloc.vec.Vec program.Wire) (v1 : alloc.vec.Vec moulin_core.field.Fp)
  (v2 : alloc.vec.Vec moulin_core.field.Fp) (out : Std.Usize)
  (w : program.Wires) (f : program.Factor)
  (iter : core.ops.range.Range Std.Usize) (shares : Slice moulin_core.field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some i =>
    let s := alloc.vec.Vec.deref v
    let i1 ← program.Wires.wire w s i
    let f1 ← Slice.index_usize shares i1
    let s1 := alloc.vec.Vec.deref v1
    let s2 := alloc.vec.Vec.deref v2
    let f2 ← program.Factor.lane f s1 s2 i
    let term ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let i2 ← out + i
    let f3 ← Slice.index_usize shares i2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f3 term
    let i3 ← out + i
    let s3 ← Slice.update shares i3 f4
    ok (cont (iter1, s3))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::add_input]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.add_input_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Wire)
  (v1 : alloc.vec.Vec moulin_core.field.Fp)
  (v2 : alloc.vec.Vec moulin_core.field.Fp) (out : Std.Usize)
  (w : program.Wires) (f : program.Factor)
  (shares : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, shares1) => program.Program.add_input_loop.body v v1 v2 out w
      f iter1 shares1)
    (iter, shares)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::add_input]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.add_input
  (self : program.Program) (out : Std.Usize) (input : program.Input) :
  Result program.Program
  := do
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.shares
  let (shares, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let i ← program.Wires.impl.len input.wires
  let shares1 ←
    program.Program.add_input_loop { start := 0#usize, «end» := i } self.lists
      self.stored self.values out input.wires input.factor shares
  let v1 := deref_mut_back1 shares1
  let s := deref_mut_back v1
  ok { self with shares := s }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::evaluate]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.evaluate_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec program.Term) (iter : core.ops.range.Range Std.Usize)
  (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Term)
        v j
    let i := t.wire
    let i1 ← lift (UScalar.cast .Usize i)
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i1
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Term)
        v j
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f t1.factor
    let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum f1
    ok (cont (iter1, sum1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::evaluate]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.evaluate_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (v : alloc.vec.Vec program.Term) (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => program.Program.evaluate_loop0.body s v iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::evaluate]: loop body 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.evaluate_loop1.body
  (out : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Input)
        self.inputs j
    let self1 ← program.Program.add_input self out i
    ok (cont (iter1, self1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::evaluate]: loop 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.evaluate_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (out : Std.Usize) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.evaluate_loop1.body out iter1 self1)
    (iter, self)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::evaluate]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.evaluate
  (self : program.Program) (node : program.Node) : Result program.Program := do
  if self.holds_shares
  then
    let out ← lift (UScalar.cast .Usize node.out)
    let len ← lift (UScalar.cast .Usize node.len)
    let first ← lift (UScalar.cast .Usize node.first)
    match node.kind with
    | program.Kind.Terms =>
      let i ← lift (UScalar.cast .Usize node.count)
      let i1 ← first + i
      let sum ←
        program.Program.evaluate_loop0 { start := first, «end» := i1 }
          self.shares self.terms moulin_core.field.Fp.ZERO
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.shares
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) v out
      let v1 := index_mut_back sum
      let s := deref_mut_back v1
      ok { self with shares := s }
    | program.Kind.Lanes =>
      let i ← lift (UScalar.cast .Usize node.count)
      let i1 ← first + i
      program.Program.evaluate_loop1 { start := first, «end» := i1 } self out
    | program.Kind.Mapped map =>
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Input) self.inputs first
      let self1 ← program.Program.add_input self out i
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self1.shares
      let i1 ← out + len
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) v { start := out, «end» := i1 }
      let s1 ← maps.Map.apply map s
      let v1 := index_mut_back s1
      let s2 := deref_mut_back v1
      ok { self1 with shares := s2 }
  else ok self

/-- [moulin_mpc::program::{moulin_mpc::program::Wires}::run]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.run
  (first : program.Wire) (len : Std.Usize) : Result program.Wires := do
  let i ← lift (UScalar.cast .U32 len)
  ok { «at» := first, len := i, step := 1#u32, listed := 0#u32 }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::node]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.node_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some _ =>
    let s1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes s
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, s1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::node]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.node_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1) => program.Program.node_loop.body iter1 s1)
    (iter, s)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::node]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.node
  (self : program.Program) (len : Std.Usize) (kind : program.Kind)
  (first : Std.Usize) (count : Std.Usize) (waits : Bool) :
  Result (program.Wires × program.Program)
  := do
  let out ← lift (UScalar.cast .U32 self.wires)
  let i ← lift (UScalar.cast .U32 len)
  let i1 ← lift (UScalar.cast .U32 first)
  let i2 ← lift (UScalar.cast .U32 count)
  let v ←
    alloc.vec.Vec.push self.nodes
      ({ out, len := i, kind, first := i1, count := i2 } : program.Node)
  let i3 ← self.wires + len
  if self.holds_shares
  then
    let s ←
      program.Program.node_loop { start := 0#usize, «end» := len } self.shares
    let self1 ←
      if waits
      then
        do
        let i4 := alloc.vec.Vec.len v
        let i5 ← lift (UScalar.cast .U32 i4)
        let i6 ← i5 - 1#u32
        let v1 ← alloc.vec.Vec.push self.waiting i6
        let i7 ← lift (UScalar.cast .Usize out)
        let i8 ←
          if i7 < self.floor
          then ok (UScalar.cast .Usize out)
          else ok self.floor
        ok
          {
            self
              with
              shares := s, wires := i3, nodes := v, waiting := v1, floor := i8
          }
      else
        program.Program.evaluate
          { self with shares := s, wires := i3, nodes := v }
          { out, len := i, kind, first := i1, count := i2 }
    let w ← program.Wires.run out len
    ok (w, self1)
  else
    let self1 ←
      if waits
      then
        do
        let i4 := alloc.vec.Vec.len v
        let i5 ← lift (UScalar.cast .U32 i4)
        let i6 ← i5 - 1#u32
        let v1 ← alloc.vec.Vec.push self.waiting i6
        let i7 ← lift (UScalar.cast .Usize out)
        let i8 ←
          if i7 < self.floor
          then ok (UScalar.cast .Usize out)
          else ok self.floor
        ok { self with wires := i3, nodes := v, waiting := v1, floor := i8 }
      else
        program.Program.evaluate { self with wires := i3, nodes := v }
          { out, len := i, kind, first := i1, count := i2 }
    let w ← program.Wires.run out len
    ok (w, self1)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::wire_waits]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.wire_waits_loop.body
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec Std.U32)
  (wire1 : Std.Usize) (low : Std.Usize) (high : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if low < high
  then
    let i ← low + high
    let middle ← i / 2#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
        middle
    let i2 ← lift (UScalar.cast .Usize i1)
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i2
    let i3 ← lift (UScalar.cast .Usize n.out)
    if i3 <= wire1
    then let low1 ← middle + 1#usize
         ok (cont (low1, high))
    else ok (cont (low, middle))
  else ok (done low)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::wire_waits]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.wire_waits_loop
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec Std.U32)
  (wire1 : Std.Usize) (low : Std.Usize) (high : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (low1, high1) => program.Program.wire_waits_loop.body v v1 wire1 low1
      high1)
    (low, high)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::wire_waits]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.wire_waits
  (self : program.Program) (wire1 : Std.Usize) : Result Bool := do
  if wire1 < self.floor
  then ok false
  else
    let high := alloc.vec.Vec.len self.waiting
    let low ←
      program.Program.wire_waits_loop self.nodes self.waiting wire1 0#usize
        high
    let i ← low - 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.waiting i
    let i2 ← lift (UScalar.cast .Usize i1)
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes i2
    let i3 ← node.out + node.len
    let i4 ← lift (UScalar.cast .Usize i3)
    ok (wire1 < i4)

/-- [moulin_mpc::program::{moulin_mpc::program::Wires}::is_empty]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.is_empty (self : program.Wires) : Result Bool := do
  ok (self.len = 0#u32)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::waits]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.waits_loop.body
  (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term) (v2 : alloc.vec.Vec program.Input)
  (v3 : alloc.vec.Vec program.Wire) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec moulin_core.field.Fp) (v6 : alloc.vec.Vec program.Wires)
  (i1 : Std.Usize) (i2 : Std.Usize) (v7 : alloc.vec.Vec moulin_core.field.Fp)
  (v8 : alloc.vec.Vec Std.U32) (i3 : Std.Usize) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec program.outside.Outside) (i4 : Std.U32) (i5 : Std.U32)
  (i6 : Std.U32) (i7 : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (waits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done waits)
  | some i8 =>
    if waits
    then ok (cont (iter1, true))
    else
      let s1 := alloc.vec.Vec.deref v3
      let i9 ←
        program.Wires.wire { «at» := i4, len := i5, step := i6, listed := i7 }
          s1 i8
      let waits1 ←
        program.Program.wire_waits
          {
            layout := l,
            shares := s,
            holds_shares := b,
            wires := i,
            nodes := v,
            terms := v1,
            inputs := v2,
            lists := v3,
            greatest := v4,
            stored := v5,
            opening := v6,
            returned := i1,
            count := i2,
            values := v7,
            waiting := v8,
            floor := i3,
            used := v9,
            outside := v10
          } i9
      ok (cont (iter1, waits1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::waits]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.waits_loop
  (iter : core.ops.range.Range Std.Usize) (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term) (v2 : alloc.vec.Vec program.Input)
  (v3 : alloc.vec.Vec program.Wire) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec moulin_core.field.Fp) (v6 : alloc.vec.Vec program.Wires)
  (i1 : Std.Usize) (i2 : Std.Usize) (v7 : alloc.vec.Vec moulin_core.field.Fp)
  (v8 : alloc.vec.Vec Std.U32) (i3 : Std.Usize) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec program.outside.Outside) (i4 : Std.U32) (i5 : Std.U32)
  (i6 : Std.U32) (i7 : Std.U32) (waits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, waits1) => program.Program.waits_loop.body l s b i v v1 v2 v3
      v4 v5 v6 i1 i2 v7 v8 i3 v9 v10 i4 i5 i6 i7 iter1 waits1)
    (iter, waits)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::waits]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.waits
  (self : program.Program) (wires : program.Wires) : Result Bool := do
  let b ← program.Wires.is_empty wires
  if b
  then ok false
  else
    let b1 ← alloc.vec.Vec.is_empty Global self.waiting
    if b1
    then ok false
    else
      let greatest ←
        if wires.listed = 0#u32
        then
          do
          let s := alloc.vec.Vec.deref self.lists
          let i ← program.Wires.impl.len wires
          let i1 ← i - 1#usize
          program.Wires.wire wires s i1
        else
          do
          let i ← lift (UScalar.cast .Usize wires.listed)
          let i1 ← i - 1#usize
          let i2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
              self.greatest i1
          ok (UScalar.cast .Usize i2)
      if greatest < self.floor
      then ok false
      else
        let i ← program.Wires.impl.len wires
        program.Program.waits_loop { start := 0#usize, «end» := i } self.layout
          self.shares self.holds_shares self.wires self.nodes self.terms
          self.inputs self.lists self.greatest self.stored self.opening
          self.returned self.count self.values self.waiting self.floor
          self.used self.outside wires.at wires.len wires.step wires.listed
          false

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Input}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Input.Insts.CoreCloneClone.clone
  (self : program.Input) : Result program.Input := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Input}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Input.Insts.CoreCloneClone : core.clone.Clone program.Input := {
  clone := program.Input.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::program::{moulin_mpc::program::Source}::reach]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Source.reach
  (self : program.Source) (len : Std.Usize) : Result Std.Usize := do
  match self with
  | program.Source.Nothing _ _ => ok 0#usize
  | program.Source.Opened first step =>
    if len > 0#usize
    then
      let i ← lift (UScalar.cast .Usize first)
      let i1 ← lift (UScalar.cast .Usize step)
      let i2 ← len - 1#usize
      let i3 ← i1 * i2
      let i4 ← i + i3
      i4 + 1#usize
    else ok 0#usize
  | program.Source.Stored _ _ => ok 0#usize

/-- [moulin_mpc::program::{moulin_mpc::program::Factor}::reach]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Factor.reach
  (self : program.Factor) (len : Std.Usize) : Result Std.Usize := do
  let first ← program.Source.reach self.first len
  let second ← program.Source.reach self.second len
  if first > second
  then ok first
  else ok second

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::lanes]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.lanes_loop.body
  (self : program.Program) (inputs : Slice program.Input) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (waits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (program.Wires
    × program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let first := alloc.vec.Vec.len self.inputs
    let v ←
      alloc.vec.Vec.extend_from_slice program.Input.Insts.CoreCloneClone
        self.inputs inputs
    let i := Slice.len inputs
    let (w, self1) ←
      program.Program.node { self with inputs := v } len program.Kind.Lanes
        first i waits
    ok (done (w, self1))
  | some j =>
    let i ← Slice.index_usize inputs j
    let reach ← program.Factor.reach i.factor len
    let i1 ← Slice.index_usize inputs j
    let i2 ← program.Wires.impl.len i1.wires
    massert (i2 = len)
    massert (reach <= self.count)
    if waits
    then ok (cont (iter1, true))
    else
      let i3 := alloc.vec.Vec.len self.values
      if reach > i3
      then ok (cont (iter1, true))
      else
        let i4 ← Slice.index_usize inputs j
        let waits1 ← program.Program.waits self i4.wires
        ok (cont (iter1, waits1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::lanes]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (inputs : Slice program.Input) (len : Std.Usize) (waits : Bool) :
  Result (program.Wires × program.Program)
  := do
  loop
    (fun (iter1, waits1) => program.Program.lanes_loop.body self inputs len
      iter1 waits1)
    (iter, waits)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::lanes]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.lanes
  (self : program.Program) (inputs : Slice program.Input) :
  Result (program.Wires × program.Program)
  := do
  let i ← Slice.index_usize inputs 0#usize
  let len ← program.Wires.impl.len i.wires
  let i1 := Slice.len inputs
  program.Program.lanes_loop { start := 0#usize, «end» := i1 } self inputs len
    false

/-- [moulin_mpc::program::{moulin_mpc::program::Factor}::stored]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Factor.stored
  (scale : moulin_core.field.Fp) («at» : program.Stored) :
  Result program.Factor
  := do
  ok
    {
      scale,
      first := (program.Source.Stored «at» 0#u32),
      second := (program.Source.Nothing 0#u32 0#u32)
    }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::at]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.at
  (self : program.Program) (wires : program.Wires) (i : Std.Usize) :
  Result program.Wire
  := do
  let i1 ← program.Wires.impl.len wires
  massert (i < i1)
  let s := alloc.vec.Vec.deref self.lists
  let i2 ← program.Wires.wire wires s i
  program.Wire.slot i2

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Wire}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wire.Insts.CoreCloneClone.clone
  (self : program.Wire) : Result program.Wire := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Wire}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Wire.Insts.CoreCloneClone : core.clone.Clone program.Wire := {
  clone := program.Wire.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::list]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.list_loop.body
  (wires : Slice program.Wire) (iter : core.ops.range.Range Std.Usize)
  (greatest : Std.U32) (rising : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Bool)
    (Std.U32 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (greatest, rising))
  | some i =>
    let w ← Slice.index_usize wires i
    let greatest1 ←
      if w > greatest
      then Slice.index_usize wires i
      else ok greatest
    let w1 ← Slice.index_usize wires i
    let w2 ← Slice.index_usize wires 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← w2 + i1
    if w1 != i2
    then ok (cont (iter1, greatest1, false))
    else ok (cont (iter1, greatest1, rising))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::list]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.list_loop
  (iter : core.ops.range.Range Std.Usize) (wires : Slice program.Wire)
  (greatest : Std.U32) (rising : Bool) :
  Result (Std.U32 × Bool)
  := do
  loop
    (fun (iter1, greatest1, rising1) => program.Program.list_loop.body wires
      iter1 greatest1 rising1)
    (iter, greatest, rising)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::list]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.list
  (self : program.Program) (wires : Slice program.Wire) :
  Result (program.Wires × program.Program)
  := do
  let i := Slice.len wires
  let (greatest, rising) ←
    program.Program.list_loop { start := 0#usize, «end» := i } wires 0#u32 true
  if rising
  then
    let b ← core.slice.Slice.is_empty wires
    if b
    then
      let i1 := alloc.vec.Vec.len self.lists
      let «at» ← lift (UScalar.cast .U32 i1)
      let v ←
        alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone
          self.lists wires
      let v1 ← alloc.vec.Vec.push self.greatest greatest
      let i2 := Slice.len wires
      let i3 ← lift (UScalar.cast .U32 i2)
      let i4 := alloc.vec.Vec.len v1
      let i5 ← lift (UScalar.cast .U32 i4)
      ok ({ «at», len := i3, step := 1#u32, listed := i5 },
        { self with lists := v, greatest := v1 })
    else
      let w ← Slice.index_usize wires 0#usize
      let i1 := Slice.len wires
      let w1 ← program.Wires.run w i1
      ok (w1, self)
  else
    let i1 := alloc.vec.Vec.len self.lists
    let «at» ← lift (UScalar.cast .U32 i1)
    let v ←
      alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone
        self.lists wires
    let v1 ← alloc.vec.Vec.push self.greatest greatest
    let i2 := Slice.len wires
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 := alloc.vec.Vec.len v1
    let i5 ← lift (UScalar.cast .U32 i4)
    ok ({ «at», len := i3, step := 1#u32, listed := i5 },
      { self with lists := v, greatest := v1 })

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::products_of]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.products_of_loop.body
  (self : program.Program) (a : program.Wires) (b : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (program.Program × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, places))
  | some i =>
    let w ← program.Program.at self a i
    let i1 ← lift (UScalar.cast .Usize w)
    let w1 ← program.Program.at self b i
    let i2 ← lift (UScalar.cast .Usize w1)
    let i3 ← layout.Layout.product self.layout i1 i2
    let w2 ← program.Wire.slot i3
    let places1 ← alloc.vec.Vec.push places w2
    ok (cont (iter1, places1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::products_of]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.products_of_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (a : program.Wires) (b : program.Wires) (places : alloc.vec.Vec program.Wire)
  :
  Result (program.Program × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, places1) => program.Program.products_of_loop.body self a b
      iter1 places1)
    (iter, places)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::products_of]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.products_of
  (self : program.Program) (a : program.Wires) (b : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len a
  let places := alloc.vec.Vec.with_capacity program.Wire i
  let i1 ← program.Wires.impl.len a
  let (self1, places1) ←
    program.Program.products_of_loop { start := 0#usize, «end» := i1 } self a b
      places
  let s := alloc.vec.Vec.deref places1
  program.Program.list self1 s

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::open]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.open
  (self : program.Program) (wires : program.Wires) :
  Result (program.Opened × program.Program)
  := do
  let b ← program.Program.waits self wires
  massert (¬ b)
  let v ← alloc.vec.Vec.push self.opening wires
  let i ← program.Wires.impl.len wires
  let i1 ← self.count + i
  let i2 ← program.Wires.impl.len wires
  let i3 ← i1 - i2
  ok ({ first := i3, step := 1#usize },
    { self with opening := v, count := i1 })

/-- [moulin_mpc::program::{moulin_mpc::program::Factor}::number]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Factor.number
  (scale : moulin_core.field.Fp) : Result program.Factor := do
  ok
    {
      scale,
      first := (program.Source.Nothing 0#u32 0#u32),
      second := (program.Source.Nothing 0#u32 0#u32)
    }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::combine]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.combine
  (self : program.Program) (x : program.Wires) (a : moulin_core.field.Fp)
  (y : program.Wires) (b : moulin_core.field.Fp) :
  Result (program.Wires × program.Program)
  := do
  let f ← program.Factor.number a
  let f1 ← program.Factor.number b
  let s ←
    lift (Array.to_slice
      (Array.make 2#usize [
        ({ wires := x, factor := f } : program.Input),
        ({ wires := y, factor := f1 } : program.Input)
        ]))
  program.Program.lanes self s

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::less_masks]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.less_masks_loop.body
  (masks : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let s := alloc.vec.Vec.deref self.lists
    let slot ← program.Wires.wire masks s i
    let i1 ← slot % 64#usize
    let bit ← 1#u64 <<< i1
    let i2 ← slot / 64#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.used i2
    let i4 ← lift (i3 &&& bit)
    massert (i4 = 0#u64)
    let i5 ← slot / 64#usize
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.used i5
    let i7 ← lift (i6 ||| bit)
    let v := index_mut_back i7
    ok (cont (iter1, { self with used := v }))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::less_masks]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.less_masks_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (masks : program.Wires) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.less_masks_loop.body masks iter1
      self1)
    (iter, self)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::less_masks]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.less_masks
  (self : program.Program) (values : program.Wires) (masks : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len masks
  let self1 ←
    program.Program.less_masks_loop { start := 0#usize, «end» := i } self masks
  let f ←
    moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
  program.Program.combine self1 values moulin_core.field.Fp.ONE masks f

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::open_masked]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.open_masked
  (self : program.Program) (values : program.Wires) (masks : program.Wires) :
  Result (program.Opened × program.Program)
  := do
  let (masked, self1) ← program.Program.less_masks self values masks
  program.Program.open self1 masked

/-- [moulin_mpc::program::{moulin_mpc::program::Factor}::opened_and_stored]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Factor.opened_and_stored
  (x : program.Opened) (y : program.Stored) : Result program.Factor := do
  let i ← lift (UScalar.cast .U32 x.first)
  let i1 ← lift (UScalar.cast .U32 x.step)
  ok
    {
      scale := moulin_core.field.Fp.ONE,
      first := (program.Source.Opened i i1),
      second := (program.Source.Stored y 0#u32)
    }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::times_sign]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.times_sign
  (self : program.Program) (a : program.Wires) (inverses : program.Stored)
  (y : program.Wires) (r : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let (opened, self1) ← program.Program.open_masked self y r
  let (ar, self2) ← program.Program.products_of self1 a r
  let f ← program.Factor.opened_and_stored opened inverses
  let f1 ← program.Factor.stored moulin_core.field.Fp.ONE inverses
  let s ←
    lift (Array.to_slice
      (Array.make 2#usize [
        ({ wires := a, factor := f } : program.Input),
        ({ wires := ar, factor := f1 } : program.Input)
        ]))
  program.Program.lanes self2 s

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::sum]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.sum_loop.body
  (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Input) (v2 : alloc.vec.Vec program.Wire)
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec moulin_core.field.Fp)
  (v5 : alloc.vec.Vec program.Wires) (i1 : Std.Usize) (i2 : Std.Usize)
  (v6 : alloc.vec.Vec moulin_core.field.Fp) (v7 : alloc.vec.Vec Std.U32)
  (i3 : Std.Usize) (v8 : alloc.vec.Vec Std.U64)
  (v9 : alloc.vec.Vec program.outside.Outside) (terms : Slice program.Term)
  (iter : core.ops.range.Range Std.Usize) (v10 : alloc.vec.Vec program.Term)
  (waits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Term) × Bool) ((alloc.vec.Vec program.Term) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v10, waits))
  | some i4 =>
    let t ← Slice.index_usize terms i4
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp t.factor
        moulin_core.field.Fp.ZERO
    if b1
    then
      let t1 ← Slice.index_usize terms i4
      let v11 ← alloc.vec.Vec.push v10 t1
      if waits
      then ok (cont (iter1, v11, true))
      else
        let t2 ← Slice.index_usize terms i4
        let i5 := t2.wire
        let i6 ← lift (UScalar.cast .Usize i5)
        let waits1 ←
          program.Program.wire_waits
            {
              layout := l,
              shares := s,
              holds_shares := b,
              wires := i,
              nodes := v,
              terms := v11,
              inputs := v1,
              lists := v2,
              greatest := v3,
              stored := v4,
              opening := v5,
              returned := i1,
              count := i2,
              values := v6,
              waiting := v7,
              floor := i3,
              used := v8,
              outside := v9
            } i6
        ok (cont (iter1, v11, waits1))
    else ok (cont (iter1, v10, waits))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::sum]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.sum_loop
  (iter : core.ops.range.Range Std.Usize) (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term) (v2 : alloc.vec.Vec program.Input)
  (v3 : alloc.vec.Vec program.Wire) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec moulin_core.field.Fp) (v6 : alloc.vec.Vec program.Wires)
  (i1 : Std.Usize) (i2 : Std.Usize) (v7 : alloc.vec.Vec moulin_core.field.Fp)
  (v8 : alloc.vec.Vec Std.U32) (i3 : Std.Usize) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec program.outside.Outside) (terms : Slice program.Term)
  (waits : Bool) :
  Result ((alloc.vec.Vec program.Term) × Bool)
  := do
  loop
    (fun (iter1, v11, waits1) => program.Program.sum_loop.body l s b i v v2 v3
      v4 v5 v6 i1 i2 v7 v8 i3 v9 v10 terms iter1 v11 waits1)
    (iter, v1, waits)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::sum]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.sum
  (self : program.Program) (terms : Slice program.Term) :
  Result (program.Wire × program.Program)
  := do
  let first := alloc.vec.Vec.len self.terms
  let i := Slice.len terms
  let (v, waits) ←
    program.Program.sum_loop { start := 0#usize, «end» := i } self.layout
      self.shares self.holds_shares self.wires self.nodes self.terms
      self.inputs self.lists self.greatest self.stored self.opening
      self.returned self.count self.values self.waiting self.floor self.used
      self.outside terms false
  let i1 := alloc.vec.Vec.len v
  let count ← i1 - first
  let (w, self1) ←
    program.Program.node { self with terms := v } 1#usize program.Kind.Terms
      first count waits
  ok (w.at, self1)

/-- [moulin_mpc::program::{moulin_mpc::program::Wire}::times]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wire.times
  (self : program.Wire) (factor : moulin_core.field.Fp) :
  Result program.Term
  := do
  ok { wire := self, factor }

/-- [moulin_mpc::program::{moulin_mpc::program::Wires}::slice]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.slice
  (self : program.Wires) (start : Std.Usize) («end» : Std.Usize) :
  Result program.Wires
  := do
  massert (start <= «end»)
  let i ← program.Wires.impl.len self
  massert («end» <= i)
  let step ← if self.listed != 0#u32
             then ok 1#u32
             else ok self.step
  let i1 ← lift (UScalar.cast .U32 start)
  let i2 ← step * i1
  let i3 ← self.at + i2
  let i4 ← «end» - start
  let i5 ← lift (UScalar.cast .U32 i4)
  ok { self with «at» := i3, len := i5 }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::opened_product]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.opened_product
  (self : program.Program) (place : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let o ← layout.Layout.shown_index self.layout place
  match o with
  | none => fail panic
  | some «at» =>
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) self.values «at»

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::store]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.store
  (self : program.Program) (numbers : Slice moulin_core.field.Fp) :
  Result (program.Stored × program.Program)
  := do
  let i := alloc.vec.Vec.len self.stored
  let first ← lift (UScalar.cast .U32 i)
  let v ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
      self.stored numbers
  ok (first, { self with stored := v })

/-- [moulin_mpc::program::{moulin_mpc::program::Wires}::repeat]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.repeat
  (wire1 : program.Wire) (len : Std.Usize) : Result program.Wires := do
  let i ← lift (UScalar.cast .U32 len)
  ok { «at» := wire1, len := i, step := 0#u32, listed := 0#u32 }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::ones]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.ones
  (self : program.Program) (len : Std.Usize) : Result program.Wires := do
  let w ← program.Program.one self
  program.Wires.repeat w len

/-- [moulin_mpc::program::HALF]
    Source: 'moulin/mpc/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.program.HALF : Result moulin_core.field.Fp := do
  let i ← moulin_core.field.P
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← i1 + 1#i64
  let i3 ← i2 / 2#i64
  moulin_core.field.Fp.from_i64 i3

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::stride]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.stride_loop.body
  (self : program.Program) (wires : program.Wires) (first : Std.Usize)
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (picked : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done picked)
  | some i =>
    let i1 ← step * i
    let i2 ← first + i1
    let w ← program.Program.at self wires i2
    let picked1 ← alloc.vec.Vec.push picked w
    ok (cont (iter1, picked1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::stride]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.stride_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (wires : program.Wires) (first : Std.Usize) (step : Std.Usize)
  (picked : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, picked1) => program.Program.stride_loop.body self wires first
      step iter1 picked1)
    (iter, picked)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::stride]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.stride
  (self : program.Program) (wires : program.Wires) (first : Std.Usize)
  (step : Std.Usize) (count : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let picked := alloc.vec.Vec.with_capacity program.Wire count
  let picked1 ←
    program.Program.stride_loop { start := 0#usize, «end» := count } self wires
      first step picked
  let s := alloc.vec.Vec.deref picked1
  program.Program.list self s

/-- [moulin_mpc::program::{moulin_mpc::program::Factor}::both_opened]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Factor.both_opened
  (x : program.Opened) (y : program.Opened) : Result program.Factor := do
  let i ← lift (UScalar.cast .U32 y.first)
  let i1 ← lift (UScalar.cast .U32 y.step)
  let i2 ← lift (UScalar.cast .U32 x.first)
  let i3 ← lift (UScalar.cast .U32 x.step)
  ok
    {
      scale := moulin_core.field.Fp.ONE,
      first := (program.Source.Opened i2 i3),
      second := (program.Source.Opened i i1)
    }

/-- [moulin_mpc::program::{moulin_mpc::program::Factor}::opened]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Factor.opened
  (scale : moulin_core.field.Fp) («at» : program.Opened) :
  Result program.Factor
  := do
  let i ← lift (UScalar.cast .U32 «at».first)
  let i1 ← lift (UScalar.cast .U32 «at».step)
  ok
    {
      scale,
      first := (program.Source.Opened i i1),
      second := (program.Source.Nothing 0#u32 0#u32)
    }

/-- [moulin_mpc::program::{moulin_mpc::program::Factor}::ONE]
    Source: 'moulin/mpc/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.program.Factor.ONE : Result program.Factor :=
  program.Factor.number moulin_core.field.Fp.ONE

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::square]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.square
  (self : program.Program) (z : program.Wires) (r : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let (opened, self1) ← program.Program.open_masked self z r
  let (rr, self2) ← program.Program.products_of self1 r r
  let i ← program.Wires.impl.len z
  let ones ← program.Program.ones self2 i
  let f ← program.Factor.ONE
  let f1 ← moulin_core.field.Fp.from_i64 2#i64
  let f2 ← program.Factor.opened f1 opened
  let f3 ← program.Factor.both_opened opened opened
  let s ←
    lift (Array.to_slice
      (Array.make 3#usize [
        ({ wires := rr, factor := f } : program.Input),
        ({ wires := r, factor := f2 } : program.Input),
        ({ wires := ones, factor := f3 } : program.Input)
        ]))
  program.Program.lanes self2 s

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::and]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.and
  (self : program.Program) (x : program.Wires) (y : program.Wires)
  (r : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let (sum, self1) ←
    program.Program.combine self x moulin_core.field.Fp.ONE y
      moulin_core.field.Fp.ONE
  let (square, self2) ← program.Program.square self1 sum r
  let f ← program.HALF
  let f1 ← program.Factor.number f
  let f2 ← program.HALF
  let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f2
  let f4 ← program.Factor.number f3
  let f5 ← program.HALF
  let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f5
  let f7 ← program.Factor.number f6
  let s ←
    lift (Array.to_slice
      (Array.make 3#usize [
        ({ wires := square, factor := f1 } : program.Input),
        ({ wires := x, factor := f4 } : program.Input),
        ({ wires := y, factor := f7 } : program.Input)
        ]))
  program.Program.lanes self2 s

/-- [moulin_mpc::program::{moulin_mpc::program::Wires}::every_other]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.every_other
  (self : program.Wires) : Result program.Wires := do
  massert (self.listed = 0#u32)
  let i ← core.num.U32.div_ceil self.len 2#u32
  let i1 ← 2#u32 * self.step
  ok { self with len := i, step := i1, listed := 0#u32 }

/-- [moulin_mpc::program::{moulin_mpc::program::Wires}::NONE]
    Source: 'moulin/mpc/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.program.Wires.NONE : program.Wires :=
  { «at» := 0#u32, len := 0#u32, step := 1#u32, listed := 0#u32 }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::carried_product]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.carried_product
  (self : program.Program) (r : program.Wires) (r2 : program.Wires)
  (x : program.Opened) (y : program.Opened) :
  Result (program.Wires × program.Program)
  := do
  let (rr, self1) ← program.Program.products_of self r r2
  let i ← program.Wires.impl.len r
  let ones ← program.Program.ones self1 i
  let f ← program.Factor.both_opened x y
  let f1 ← program.Factor.opened moulin_core.field.Fp.ONE x
  let f2 ← program.Factor.opened moulin_core.field.Fp.ONE y
  let f3 ← program.Factor.ONE
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [
        ({ wires := ones, factor := f } : program.Input),
        ({ wires := r2, factor := f1 } : program.Input),
        ({ wires := r, factor := f2 } : program.Input),
        ({ wires := rr, factor := f3 } : program.Input)
        ]))
  program.Program.lanes self1 s

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::open_zipped]: loop body 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.open_zipped_loop0_loop0.body
  (self : program.Program) (vectors : Slice program.Wires) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (zipped : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done zipped)
  | some k =>
    let w ← Slice.index_usize vectors k
    let w1 ← program.Program.at self w i
    let zipped1 ← alloc.vec.Vec.push zipped w1
    ok (cont (iter1, zipped1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::open_zipped]: loop 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.open_zipped_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (vectors : Slice program.Wires) (zipped : alloc.vec.Vec program.Wire)
  (i : Std.Usize) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, zipped1) => program.Program.open_zipped_loop0_loop0.body self
      vectors i iter1 zipped1)
    (iter, zipped)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::open_zipped]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.open_zipped_loop0.body
  (self : program.Program) (vectors : Slice program.Wires)
  (iter : core.ops.range.Range Std.Usize) (zipped : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done zipped)
  | some i =>
    let i1 := Slice.len vectors
    let zipped1 ←
      program.Program.open_zipped_loop0_loop0 { start := 0#usize, «end» := i1 }
        self vectors zipped i
    ok (cont (iter1, zipped1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::open_zipped]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.open_zipped_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (vectors : Slice program.Wires) (zipped : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, zipped1) => program.Program.open_zipped_loop0.body self
      vectors iter1 zipped1)
    (iter, zipped)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::open_zipped]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.open_zipped
  (self : program.Program) (vectors : Slice program.Wires) :
  Result (program.Opened × program.Program)
  := do
  let w ← Slice.index_usize vectors 0#usize
  let len ← program.Wires.impl.len w
  let i := Slice.len vectors
  let i1 ← len * i
  let zipped := alloc.vec.Vec.with_capacity program.Wire i1
  let zipped1 ←
    program.Program.open_zipped_loop0 { start := 0#usize, «end» := len } self
      vectors zipped
  let s := alloc.vec.Vec.deref zipped1
  let (wires, self1) ← program.Program.list self s
  let (o, self2) ← program.Program.open self1 wires
  let i2 := Slice.len vectors
  ok ({ o with step := i2 }, self2)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::product]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.product
  (self : program.Program) (x : program.Wires) (y : program.Wires)
  (r : program.Wires) (r2 : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let (dx, self1) ← program.Program.less_masks self x r
  let (dy, self2) ← program.Program.less_masks self1 y r2
  let s ← lift (Array.to_slice (Array.make 2#usize [ dx, dy ]))
  let («at», self3) ← program.Program.open_zipped self2 s
  let i ← «at».first + 1#usize
  program.Program.carried_product self3 r r2 «at»
    { first := i, step := 2#usize }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::map]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.map
  (self : program.Program) (input : program.Wires) (map : maps.Map) :
  Result (program.Wires × program.Program)
  := do
  let waits ← program.Program.waits self input
  let first := alloc.vec.Vec.len self.inputs
  let f ← program.Factor.ONE
  let v ←
    alloc.vec.Vec.push self.inputs ({ wires := input, factor := f } :
      program.Input)
  let i ← program.Wires.impl.len input
  program.Program.node { self with inputs := v } i (program.Kind.Mapped map)
    first 1#usize waits

/-- [moulin_mpc::program::{moulin_mpc::program::Opened}::NOWHERE]
    Source: 'moulin/mpc/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.program.Opened.NOWHERE : program.Opened :=
  { first := core.num.Usize.MAX, step := 0#usize }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::concat]: loop body 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.concat_loop0_loop0.body
  (self : program.Program) (parts : Slice program.Wires) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let w ← Slice.index_usize parts p
    let w1 ← program.Program.at self w i
    let all1 ← alloc.vec.Vec.push all w1
    ok (cont (iter1, all1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::concat]: loop 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.concat_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (parts : Slice program.Wires) (all : alloc.vec.Vec program.Wire)
  (p : Std.Usize) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, all1) => program.Program.concat_loop0_loop0.body self parts p
      iter1 all1)
    (iter, all)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::concat]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.concat_loop0.body
  (self : program.Program) (parts : Slice program.Wires)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some p =>
    let w ← Slice.index_usize parts p
    let i ← program.Wires.impl.len w
    let all1 ←
      program.Program.concat_loop0_loop0 { start := 0#usize, «end» := i } self
        parts all p
    ok (cont (iter1, all1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::concat]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.concat_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (parts : Slice program.Wires) (all : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, all1) => program.Program.concat_loop0.body self parts iter1
      all1)
    (iter, all)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::concat]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.concat
  (self : program.Program) (parts : Slice program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let i := Slice.len parts
  let all ←
    program.Program.concat_loop0 { start := 0#usize, «end» := i } self parts
      (alloc.vec.Vec.new program.Wire)
  let s := alloc.vec.Vec.deref all
  program.Program.list self s

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::opened_run]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.opened_run
  (self : program.Program) (first : Std.Usize) (count : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← first + count
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
    moulin_core.field.Fp) self.values { start := first, «end» := i }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::opened]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.opened
  (self : program.Program) (place : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
    moulin_core.field.Fp) self.values place

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::share]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.share
  (self : program.Program) (wire1 : program.Wire) :
  Result moulin_core.field.Fp
  := do
  if self.holds_shares
  then
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.shares
    let i ← lift (UScalar.cast .Usize wire1)
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v i
  else ok moulin_core.field.Fp.ZERO

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::public]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.public
  (layout1 : layout.Layout) : Result program.Program := do
  let r ← layout.Layout.products layout1
  let wires ← r.end + 1#usize
  let r1 ← layout.Layout.fresh layout1
  let i ← r1.end / 64#usize
  let used ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let l ← layout.Layout.Insts.CoreCloneClone.clone layout1
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  ok
    {
      layout := l,
      shares := s,
      holds_shares := false,
      wires,
      nodes := (alloc.vec.Vec.new program.Node),
      terms := (alloc.vec.Vec.new program.Term),
      inputs := (alloc.vec.Vec.new program.Input),
      lists := (alloc.vec.Vec.new program.Wire),
      greatest := (alloc.vec.Vec.new Std.U32),
      stored := (alloc.vec.Vec.new moulin_core.field.Fp),
      opening := (alloc.vec.Vec.new program.Wires),
      returned := 0#usize,
      count := 0#usize,
      values := (alloc.vec.Vec.new moulin_core.field.Fp),
      waiting := (alloc.vec.Vec.new Std.U32),
      floor := core.num.Usize.MAX,
      used,
      outside := (alloc.vec.Vec.new program.outside.Outside)
    }

/-- [moulin_mpc::program::MADE]
    Source: 'moulin/mpc/src/program.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.program.MADE : Std.Usize := 50000#usize

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::new]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.new_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (all : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some _ =>
    let all1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes all
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, all1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::new]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, all1) => program.Program.new_loop.body iter1 all1)
    (iter, all)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::new]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.new
  (layout1 : layout.Layout)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (least : Bool) :
  Result program.Program
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
  let i := alloc.vec.Vec.len v
  let r ← layout.Layout.fresh layout1
  massert (i = r.end)
  let r1 ← layout.Layout.products layout1
  let i1 ← r1.end + 1#usize
  let i2 ← layout1.attempts + 4#usize
  let i3 ← program.MADE * i2
  let i4 ← i1 + i3
  let v1 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i4
  let all ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
  let s := alloc.vec.Vec.deref v2
  let all1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes all s
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
  let i5 := alloc.vec.Vec.len v3
  let all2 ← program.Program.new_loop { r1 with start := i5 } all1
  if least
  then
    let all3 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes all2
        moulin_core.field.Fp.ONE
    let program1 ← program.Program.public layout1
    ok { program1 with shares := all3, holds_shares := true }
  else
    let all3 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes all2
        moulin_core.field.Fp.ZERO
    let program1 ← program.Program.public layout1
    ok { program1 with shares := all3, holds_shares := true }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::receive]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.receive_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.waiting i
    let i2 ← lift (UScalar.cast .Usize i1)
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.nodes i2
    let self1 ← program.Program.evaluate self n
    ok (cont (iter1, self1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::receive]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.receive_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.receive_loop.body iter1 self1)
    (iter, self)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::receive]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.receive
  (self : program.Program) (sums : Slice moulin_core.field.Fp) :
  Result program.Program
  := do
  let i := alloc.vec.Vec.len self.values
  let i1 := Slice.len sums
  let i2 ← i + i1
  massert (i2 = self.count)
  let v ←
    alloc.vec.Vec.extend_from_slice moulin_core.field.Fp.Insts.CoreCloneClone
      self.values sums
  let i3 := alloc.vec.Vec.len self.opening
  let i4 := alloc.vec.Vec.len self.waiting
  let self1 ←
    program.Program.receive_loop { start := 0#usize, «end» := i4 }
      { self with returned := i3, values := v, floor := core.num.Usize.MAX }
  ok { self1 with waiting := (alloc.vec.Vec.new Std.U32) }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::take_products]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.take_products_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program)
    program.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let s ← layout.Layout.shown_ranges self.layout
    let r ← Slice.index_usize s i
    let s1 ← layout.Layout.shown_ranges self.layout
    let r1 ← Slice.index_usize s1 i
    let w ← program.Wire.slot r.start
    let i1 ← r1.end - r.start
    let w1 ← program.Wires.run w i1
    let (_, self1) ← program.Program.open self w1
    ok (cont (iter1, self1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::take_products]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.take_products_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program) :
  Result program.Program
  := do
  loop
    (fun (iter1, self1) => program.Program.take_products_loop.body iter1 self1)
    (iter, self)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::take_products]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.take_products
  (self : program.Program) (shares : Slice moulin_core.field.Fp)
  (opened : Slice moulin_core.field.Fp) :
  Result program.Program
  := do
  let b ← alloc.vec.Vec.is_empty Global self.opening
  massert b
  let (s, b1) ←
    if self.holds_shares
    then
      do
      let products ← layout.Layout.products self.layout
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.shares
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) v products
      let s2 ←
        core.slice.Slice.copy_from_slice
          moulin_core.field.Fp.Insts.CoreMarkerCopy s1 shares
      let v1 := index_mut_back s2
      let s3 := deref_mut_back v1
      ok (s3, true)
    else ok (self.shares, false)
  let s1 ← layout.Layout.shown_ranges self.layout
  let i := Slice.len s1
  let self1 ←
    program.Program.take_products_loop { start := 0#usize, «end» := i }
      { self with shares := s, holds_shares := b1 }
  program.Program.receive self1 opened

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::pending]: loop body 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.pending_loop0_loop0.body
  (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term) (v2 : alloc.vec.Vec program.Input)
  (v3 : alloc.vec.Vec program.Wire) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec moulin_core.field.Fp) (v6 : alloc.vec.Vec program.Wires)
  (i1 : Std.Usize) (i2 : Std.Usize) (v7 : alloc.vec.Vec moulin_core.field.Fp)
  (v8 : alloc.vec.Vec Std.U32) (i3 : Std.Usize) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec program.outside.Outside) (wires : program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some i4 =>
    let s1 := alloc.vec.Vec.deref v3
    let i5 ← program.Wires.wire wires s1 i4
    let w ← program.Wire.slot i5
    let f ←
      program.Program.share
        {
          layout := l,
          shares := s,
          holds_shares := b,
          wires := i,
          nodes := v,
          terms := v1,
          inputs := v2,
          lists := v3,
          greatest := v4,
          stored := v5,
          opening := v6,
          returned := i1,
          count := i2,
          values := v7,
          waiting := v8,
          floor := i3,
          used := v9,
          outside := v10
        } w
    let shares1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares f
    ok (cont (iter1, shares1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::pending]: loop 1:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.pending_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term) (v2 : alloc.vec.Vec program.Input)
  (v3 : alloc.vec.Vec program.Wire) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec moulin_core.field.Fp) (v6 : alloc.vec.Vec program.Wires)
  (i1 : Std.Usize) (i2 : Std.Usize) (v7 : alloc.vec.Vec moulin_core.field.Fp)
  (v8 : alloc.vec.Vec Std.U32) (i3 : Std.Usize) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec program.outside.Outside)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (wires : program.Wires) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => program.Program.pending_loop0_loop0.body l s b i v
      v1 v2 v3 v4 v5 v6 i1 i2 v7 v8 i3 v9 v10 wires iter1 shares1)
    (iter, shares)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::pending]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.pending_loop0.body
  (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term) (v2 : alloc.vec.Vec program.Input)
  (v3 : alloc.vec.Vec program.Wire) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec moulin_core.field.Fp) (v6 : alloc.vec.Vec program.Wires)
  (i1 : Std.Usize) (i2 : Std.Usize) (v7 : alloc.vec.Vec moulin_core.field.Fp)
  (v8 : alloc.vec.Vec Std.U32) (i3 : Std.Usize) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec program.outside.Outside)
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some v11 =>
    let wires ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        v6 v11
    let i4 ← program.Wires.impl.len wires
    let shares1 ←
      program.Program.pending_loop0_loop0 { start := 0#usize, «end» := i4 } l s
        b i v v1 v2 v3 v4 v5 v6 i1 i2 v7 v8 i3 v9 v10 shares wires
    ok (cont (iter1, shares1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::pending]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.pending_loop0
  (iter : core.ops.range.Range Std.Usize) (l : layout.Layout)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (b : Bool) (i : Std.Usize) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Term) (v2 : alloc.vec.Vec program.Input)
  (v3 : alloc.vec.Vec program.Wire) (v4 : alloc.vec.Vec Std.U32)
  (v5 : alloc.vec.Vec moulin_core.field.Fp) (v6 : alloc.vec.Vec program.Wires)
  (i1 : Std.Usize) (i2 : Std.Usize) (v7 : alloc.vec.Vec moulin_core.field.Fp)
  (v8 : alloc.vec.Vec Std.U32) (i3 : Std.Usize) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec program.outside.Outside)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => program.Program.pending_loop0.body l s b i v v1 v2
      v3 v4 v5 v6 i1 i2 v7 v8 i3 v9 v10 iter1 shares1)
    (iter, shares)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::pending]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.pending
  (self : program.Program) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := alloc.vec.Vec.len self.values
  let i1 ← self.count - i
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let shares ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i2 := alloc.vec.Vec.len self.opening
  program.Program.pending_loop0 { start := self.returned, «end» := i2 }
    self.layout self.shares self.holds_shares self.wires self.nodes self.terms
    self.inputs self.lists self.greatest self.stored self.opening self.returned
    self.count self.values self.waiting self.floor self.used self.outside
    shares

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::shed]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.shed
  (self : program.Program) : Result program.Program := do
  let s ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  ok { self with shares := s, holds_shares := false }

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::shares_of]: loop body 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.program.Program.shares_of_loop.body
  (self : program.Program) (wires : program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some i =>
    let w ← program.Program.at self wires i
    let f ← program.Program.share self w
    let shares1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares f
    ok (cont (iter1, shares1))

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::shares_of]: loop 0:
    Source: 'moulin/mpc/src/program.rs' -/
@[rust_loop]
def _root_.moulin_mpc.program.Program.shares_of_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Program)
  (wires : program.Wires)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => program.Program.shares_of_loop.body self wires
      iter1 shares1)
    (iter, shares)

/-- [moulin_mpc::program::{moulin_mpc::program::Program}::shares_of]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Program.shares_of
  (self : program.Program) (wires : program.Wires) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← program.Wires.impl.len wires
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let shares ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← program.Wires.impl.len wires
  program.Program.shares_of_loop { start := 0#usize, «end» := i1 } self wires
    shares

/-- [moulin_mpc::program::outside::{moulin_mpc::program::Program}::outside]:
    Source: 'moulin/mpc/src/program/outside.rs' -/
def _root_.moulin_mpc.program.outside.Program.outside
  {L : Type} (LinearInst : program.outside.Linear L) (self : program.Program)
  (input : program.Wires) (len : Std.Usize) (map : alloc.sync.Arc L) :
  Result (program.Wires × program.Program)
  := do
  let map1 ← program.outside.supplied.Supplied.new LinearInst map
  let b ← program.Program.waits self input
  massert (¬ b)
  let i := alloc.vec.Vec.len self.inputs
  let (out, self1) ←
    program.Program.node self len program.Kind.Lanes i 0#usize false
  let (s, b1, out1) ←
    if self1.holds_shares
    then
      do
      let s1 ← program.Program.shares_of self1 input
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
      let s2 := alloc.vec.Vec.deref v
      let values ← program.outside.supplied.Supplied.apply map1 s2
      let (v1, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self1.shares
      let i1 ← lift (UScalar.cast .Usize out.at)
      let (s3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          moulin_core.field.Fp) v1 { start := i1 }
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
      let s4 := alloc.vec.Vec.deref v2
      let s5 ←
        core.slice.Slice.copy_from_slice
          moulin_core.field.Fp.Insts.CoreMarkerCopy s3 s4
      let v3 := index_mut_back s5
      let s6 := deref_mut_back v3
      ok (s6, true, out)
    else ok (self1.shares, false, out)
  let i1 := alloc.vec.Vec.len self1.nodes
  let i2 ← i1 - 1#usize
  let v ←
    alloc.vec.Vec.push self1.outside ({ node := i2, input, map := map1 } :
      program.outside.Outside)
  ok (out1, { self1 with shares := s, holds_shares := b1, outside := v })

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Wire}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Wire.Insts.CoreMarkerCopy : core.marker.Copy program.Wire := {
  cloneInst := program.Wire.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::StructuralPartialEq for moulin_mpc::program::Wire}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Wire.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Wire := {
}

/-- [moulin_mpc::program::{impl core::cmp::PartialEq<moulin_mpc::program::Wire> for moulin_mpc::program::Wire}::eq]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wire.Insts.CoreCmpPartialEqWire.eq
  (self : program.Wire) (other : program.Wire) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [moulin_mpc::program::{impl core::cmp::PartialEq<moulin_mpc::program::Wire> for moulin_mpc::program::Wire}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
impl_def program.Wire.Insts.CoreCmpPartialEqWire : core.cmp.PartialEq
  program.Wire program.Wire := {
  eq := program.Wire.Insts.CoreCmpPartialEqWire.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Wire.Insts.CoreCmpPartialEqWire
}

/-- [moulin_mpc::program::{impl core::cmp::Eq for moulin_mpc::program::Wire}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wire.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Wire) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::program::{impl core::cmp::Eq for moulin_mpc::program::Wire}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Wire.Insts.CoreCmpEq : core.cmp.Eq program.Wire := {
  partialEqInst := program.Wire.Insts.CoreCmpPartialEqWire
  assert_fields_are_eq := program.Wire.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Term}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Term.Insts.CoreCloneClone.clone
  (self : program.Term) : Result program.Term := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Term}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Term.Insts.CoreCloneClone : core.clone.Clone program.Term := {
  clone := program.Term.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Term}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Term.Insts.CoreMarkerCopy : core.marker.Copy program.Term := {
  cloneInst := program.Term.Insts.CoreCloneClone
}

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Wires}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.Insts.CoreCloneClone.clone
  (self : program.Wires) : Result program.Wires := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Wires}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Wires.Insts.CoreCloneClone : core.clone.Clone program.Wires := {
  clone := program.Wires.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Wires}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Wires.Insts.CoreMarkerCopy : core.marker.Copy program.Wires := {
  cloneInst := program.Wires.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::StructuralPartialEq for moulin_mpc::program::Wires}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Wires.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq program.Wires := {
}

/-- [moulin_mpc::program::{impl core::cmp::PartialEq<moulin_mpc::program::Wires> for moulin_mpc::program::Wires}::eq]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.Insts.CoreCmpPartialEqWires.eq
  (self : program.Wires) (other : program.Wires) : Result Bool := do
  if self.at = other.at
  then
    if self.len = other.len
    then
      if self.step = other.step
      then ok (self.listed = other.listed)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [moulin_mpc::program::{impl core::cmp::PartialEq<moulin_mpc::program::Wires> for moulin_mpc::program::Wires}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
impl_def program.Wires.Insts.CoreCmpPartialEqWires : core.cmp.PartialEq
  program.Wires program.Wires := {
  eq := program.Wires.Insts.CoreCmpPartialEqWires.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Wires.Insts.CoreCmpPartialEqWires
}

/-- [moulin_mpc::program::{impl core::cmp::Eq for moulin_mpc::program::Wires}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Wires.Insts.CoreCmpEq.assert_fields_are_eq
  (self : program.Wires) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::program::{impl core::cmp::Eq for moulin_mpc::program::Wires}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Wires.Insts.CoreCmpEq : core.cmp.Eq program.Wires := {
  partialEqInst := program.Wires.Insts.CoreCmpPartialEqWires
  assert_fields_are_eq := program.Wires.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Opened}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Opened.Insts.CoreCloneClone.clone
  (self : program.Opened) : Result program.Opened := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Opened}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Opened.Insts.CoreCloneClone : core.clone.Clone program.Opened := {
  clone := program.Opened.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Opened}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Opened.Insts.CoreMarkerCopy : core.marker.Copy program.Opened := {
  cloneInst := program.Opened.Insts.CoreCloneClone
}

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Stored}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Stored.Insts.CoreCloneClone.clone
  (self : program.Stored) : Result program.Stored := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Stored}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Stored.Insts.CoreCloneClone : core.clone.Clone program.Stored := {
  clone := program.Stored.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Stored}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Stored.Insts.CoreMarkerCopy : core.marker.Copy program.Stored := {
  cloneInst := program.Stored.Insts.CoreCloneClone
}

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Source}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Source.Insts.CoreCloneClone.clone
  (self : program.Source) : Result program.Source := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Source}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Source.Insts.CoreCloneClone : core.clone.Clone program.Source := {
  clone := program.Source.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Source}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Source.Insts.CoreMarkerCopy : core.marker.Copy program.Source := {
  cloneInst := program.Source.Insts.CoreCloneClone
}

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Factor}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Factor.Insts.CoreCloneClone.clone
  (self : program.Factor) : Result program.Factor := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Factor}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Factor.Insts.CoreCloneClone : core.clone.Clone program.Factor := {
  clone := program.Factor.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Factor}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Factor.Insts.CoreMarkerCopy : core.marker.Copy program.Factor := {
  cloneInst := program.Factor.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Input}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Input.Insts.CoreMarkerCopy : core.marker.Copy program.Input := {
  cloneInst := program.Input.Insts.CoreCloneClone
}

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Kind}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Kind.Insts.CoreCloneClone.clone
  (self : program.Kind) : Result program.Kind := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Kind}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Kind.Insts.CoreCloneClone : core.clone.Clone program.Kind := {
  clone := program.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Kind}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Kind.Insts.CoreMarkerCopy : core.marker.Copy program.Kind := {
  cloneInst := program.Kind.Insts.CoreCloneClone
}

/-- [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Node}::clone]:
    Source: 'moulin/mpc/src/program.rs' -/
def _root_.moulin_mpc.program.Node.Insts.CoreCloneClone.clone
  (self : program.Node) : Result program.Node := do
  ok self

/-- Trait implementation: [moulin_mpc::program::{impl core::clone::Clone for moulin_mpc::program::Node}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Node.Insts.CoreCloneClone : core.clone.Clone program.Node := {
  clone := program.Node.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::program::{impl core::marker::Copy for moulin_mpc::program::Node}]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Node.Insts.CoreMarkerCopy : core.marker.Copy program.Node := {
  cloneInst := program.Node.Insts.CoreCloneClone
}

end moulin_mpc
