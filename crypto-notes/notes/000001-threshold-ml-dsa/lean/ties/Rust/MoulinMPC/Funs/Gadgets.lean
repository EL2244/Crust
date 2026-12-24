-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Layout
import Rust.MoulinMPC.Funs.Maps
import Rust.MoulinMPC.Funs.Program
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Signs}::times]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Signs.times
  (self : gadgets.Signs) (factor : moulin_core.field.Fp) :
  Result program.Input
  := do
  let f ← program.Factor.stored factor self.inverses
  ok { wires := self.a, factor := f }

/-- [moulin_mpc::gadgets::form]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.form_loop.body
  (coefficients : Array Std.I64 4#usize) (wires : Array program.Wire 4#usize)
  (iter : core.ops.range.Range Std.Usize) (terms : alloc.vec.Vec program.Term)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Term)) (alloc.vec.Vec program.Term))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some j =>
    let w ← Array.index_usize wires j
    let i ← Array.index_usize coefficients j
    let f ← moulin_core.field.Fp.from_i64 i
    let t ← program.Wire.times w f
    let terms1 ← alloc.vec.Vec.push terms t
    ok (cont (iter1, terms1))

/-- [moulin_mpc::gadgets::form]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.form_loop
  (iter : core.ops.range.Range Std.Usize)
  (coefficients : Array Std.I64 4#usize) (wires : Array program.Wire 4#usize)
  (terms : alloc.vec.Vec program.Term) :
  Result (alloc.vec.Vec program.Term)
  := do
  loop
    (fun (iter1, terms1) => gadgets.form_loop.body coefficients wires iter1
      terms1)
    (iter, terms)

/-- [moulin_mpc::gadgets::form]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.form
  (program1 : program.Program) (coefficients : Array Std.I64 4#usize)
  (wires : Array program.Wire 4#usize) :
  Result (program.Wire × program.Program)
  := do
  let terms := alloc.vec.Vec.with_capacity program.Term 4#usize
  let terms1 ←
    gadgets.form_loop { start := 0#usize, «end» := 4#usize } coefficients wires
      terms
  let s := alloc.vec.Vec.deref terms1
  program.Program.sum program1 s

/-- [moulin_mpc::gadgets::digit_below]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.digit_below (x : Std.U64) : Result (Array Std.I64 4#usize) := do
  match x with
  | 3#uscalar => ok (Array.make 4#usize [ 1#i64, 0#i64, 0#i64, (-1)#i64 ])
  | 2#uscalar => ok (Array.make 4#usize [ 1#i64, (-1)#i64, 0#i64, 0#i64 ])
  | 1#uscalar => ok (Array.make 4#usize [ 1#i64, (-1)#i64, (-1)#i64, 1#i64 ])
  | _ => ok (Array.repeat 4#usize 0#i64)

/-- [moulin_mpc::gadgets::digit_is]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.digit_is (x : Std.U64) : Result (Array Std.I64 4#usize) := do
  match x with
  | 3#uscalar => ok (Array.make 4#usize [ 0#i64, 0#i64, 0#i64, 1#i64 ])
  | 2#uscalar => ok (Array.make 4#usize [ 0#i64, 1#i64, 0#i64, (-1)#i64 ])
  | 1#uscalar => ok (Array.make 4#usize [ 0#i64, 0#i64, 1#i64, (-1)#i64 ])
  | _ => ok (Array.make 4#usize [ 1#i64, (-1)#i64, (-1)#i64, 1#i64 ])

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::push]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Comparisons.push_loop.body
  (bits : program.Wires) (pairs : program.Wires) (k : Std.U64) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (list : alloc.vec.Vec gadgets.Segment) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec gadgets.Segment)) (program.Program × (alloc.vec.Vec
    gadgets.Segment)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, list))
  | some high_first =>
    let i ← g - 1#usize
    let i1 ← i - high_first
    let w ← program.Program.one program1
    let i2 ← 2#usize * i1
    let i3 ← i2 + 1#usize
    let w1 ← program.Program.at program1 bits i3
    let i4 ← 2#usize * i1
    let w2 ← program.Program.at program1 bits i4
    let w3 ← program.Program.at program1 pairs i1
    let i5 ← 2#usize * i1
    let i6 ← k >>> i5
    let digit ← lift (i6 &&& 3#u64)
    let a ← gadgets.digit_below digit
    let (below, program2) ←
      gadgets.form program1 a (Array.make 4#usize [ w, w1, w2, w3 ])
    let a1 ← gadgets.digit_is digit
    let (equal, program3) ←
      gadgets.form program2 a1 (Array.make 4#usize [ w, w1, w2, w3 ])
    let list1 ← alloc.vec.Vec.push list ({ below, equal } : gadgets.Segment)
    ok (cont (iter1, program3, list1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::push]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Comparisons.push_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (bits : program.Wires) (pairs : program.Wires) (k : Std.U64) (g : Std.Usize)
  (list : alloc.vec.Vec gadgets.Segment) :
  Result (program.Program × (alloc.vec.Vec gadgets.Segment))
  := do
  loop
    (fun (iter1, program2, list1) => gadgets.Comparisons.push_loop.body bits
      pairs k g iter1 program2 list1)
    (iter, program1, list)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::push]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Comparisons.push
  (self : gadgets.Comparisons) (program1 : program.Program)
  (bits : program.Wires) (pairs : program.Wires) (k : Std.U64) :
  Result (gadgets.Comparisons × program.Program)
  := do
  let g ← program.Wires.impl.len pairs
  let i ← program.Wires.impl.len bits
  let i1 ← 2#usize * g
  massert (i = i1)
  massert (g < 32#usize)
  let i2 ← 2#usize * g
  let i3 ← 1#u64 <<< i2
  massert (k < i3)
  let list := alloc.vec.Vec.with_capacity gadgets.Segment g
  let (program2, list1) ←
    gadgets.Comparisons.push_loop { start := 0#usize, «end» := g } program1
      bits pairs k g list
  let v ← alloc.vec.Vec.push self.lists list1
  ok ({ lists := v }, program2)

/-- [moulin_mpc::gadgets::formed]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.formed
  (holds : Bool) : Result (core.result.Result Unit error.Abort) := do
  error.check error.Abort.OpenedValue holds

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Masks}::new]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Masks.new (slots : program.Wires) : Result gadgets.Masks := do
  ok { slots, used := 0#usize }

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Masks}::take]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Masks.take
  (self : gadgets.Masks) (count : Std.Usize) :
  Result (program.Wires × gadgets.Masks)
  := do
  let i ← self.used + count
  let i1 ← i - count
  let w ← program.Wires.slice self.slots i1 i
  ok (w, { self with used := i })

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Masks}::spent]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Masks.spent (self : gadgets.Masks) : Result Bool := do
  let i ← program.Wires.impl.len self.slots
  ok (self.used = i)

/-- [moulin_mpc::gadgets::{impl core::clone::Clone for moulin_mpc::gadgets::Signs}::clone]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Signs.Insts.CoreCloneClone.clone
  (self : gadgets.Signs) : Result gadgets.Signs := do
  ok self

/-- Trait implementation: [moulin_mpc::gadgets::{impl core::clone::Clone for moulin_mpc::gadgets::Signs}]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[reducible]
def _root_.moulin_mpc.gadgets.Signs.Insts.CoreCloneClone : core.clone.Clone gadgets.Signs := {
  clone := gadgets.Signs.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::gadgets::{impl core::marker::Copy for moulin_mpc::gadgets::Signs}]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[reducible]
def _root_.moulin_mpc.gadgets.Signs.Insts.CoreMarkerCopy : core.marker.Copy gadgets.Signs := {
  cloneInst := gadgets.Signs.Insts.CoreCloneClone
}

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Signs}::new]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Signs.new_loop0.body
  (program1 : program.Program) (a : program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (squares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (program.Program × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, squares))
  | some i =>
    let w ← program.Program.at program1 a i
    let i1 ← lift (UScalar.cast .Usize w)
    let square ← layout.Layout.square program1.layout i1
    let f ← program.Program.opened_product program1 square
    let squares1 ← alloc.vec.Vec.push squares f
    ok (cont (iter1, squares1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Signs}::new]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Signs.new_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (a : program.Wires) (squares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (program.Program × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, squares1) => gadgets.Signs.new_loop0.body program1 a iter1
      squares1)
    (iter, squares)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Signs}::new]: loop body 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Signs.new_loop1.body
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sound)
  | some i =>
    if sound
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) inverses i
      let sound1 ←
        core.cmp.PartialEq.ne.trait_default
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
          moulin_core.field.Fp.ZERO
      ok (cont (iter1, sound1))
    else ok (cont (iter1, false))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Signs}::new]: loop 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Signs.new_loop1
  (iter : core.ops.range.Range Std.Usize) (sound : Bool)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) :
  Result Bool
  := do
  loop
    (fun (iter1, sound1) => gadgets.Signs.new_loop1.body inverses iter1 sound1)
    (iter, sound)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Signs}::new]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Signs.new
  (program1 : program.Program) (a : program.Wires) (sound : Bool) :
  Result (gadgets.Signs × program.Program × Bool)
  := do
  let i ← program.Wires.impl.len a
  let squares := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let i1 ← program.Wires.impl.len a
  let (program2, squares1) ←
    gadgets.Signs.new_loop0 { start := 0#usize, «end» := i1 } program1 a
      squares
  let s := alloc.vec.Vec.deref squares1
  let inverses ← moulin_core.field.Fp.inverse_roots s
  let i2 := alloc.vec.Vec.len inverses
  let sound1 ←
    gadgets.Signs.new_loop1 { start := 0#usize, «end» := i2 } sound inverses
  let s1 := alloc.vec.Vec.deref inverses
  let (s2, program3) ← program.Program.store program2 s1
  ok ({ a, inverses := s2 }, program3, sound1)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Signs}::bits]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Signs.bits
  (self : gadgets.Signs) (program1 : program.Program) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len self.a
  let ones ← program.Program.ones program1 i
  let f ← program.HALF
  let f1 ← program.Factor.number f
  let f2 ← program.HALF
  let i1 ← gadgets.Signs.times self f2
  let s ←
    lift (Array.to_slice
      (Array.make 2#usize [
        ({ wires := ones, factor := f1 } : program.Input), i1
        ]))
  program.Program.lanes program1 s

/-- [moulin_mpc::gadgets::bits]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.bits
  (program1 : program.Program) (a : program.Wires) (sound : Bool) :
  Result (program.Wires × program.Program × Bool)
  := do
  let (s, program2, sound1) ← gadgets.Signs.new program1 a sound
  let (w, program3) ← gadgets.Signs.bits s program2
  ok (w, program3, sound1)

/-- [moulin_mpc::gadgets::numbers]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.numbers_loop.body
  (bits : program.Wires) (width : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (inputs : alloc.vec.Vec program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Input)) (program.Program × (alloc.vec.Vec
    program.Input)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, inputs))
  | some j =>
    let (column, program2) ← program.Program.stride program1 bits j width count
    let i ← 1#i64 <<< j
    let f ← moulin_core.field.Fp.from_i64 i
    let f1 ← program.Factor.number f
    let inputs1 ←
      alloc.vec.Vec.push inputs ({ wires := column, factor := f1 } :
        program.Input)
    ok (cont (iter1, program2, inputs1))

/-- [moulin_mpc::gadgets::numbers]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (bits : program.Wires) (width : Std.Usize) (count : Std.Usize)
  (inputs : alloc.vec.Vec program.Input) :
  Result (program.Program × (alloc.vec.Vec program.Input))
  := do
  loop
    (fun (iter1, program2, inputs1) => gadgets.numbers_loop.body bits width
      count iter1 program2 inputs1)
    (iter, program1, inputs)

/-- [moulin_mpc::gadgets::numbers]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.numbers
  (program1 : program.Program) (bits : program.Wires) (width : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len bits
  let count ← i / width
  let inputs := alloc.vec.Vec.with_capacity program.Input width
  let (program2, inputs1) ←
    gadgets.numbers_loop { start := 0#usize, «end» := width } program1 bits
      width count inputs
  let s := alloc.vec.Vec.deref inputs1
  program.Program.lanes program2 s

/-- [moulin_mpc::gadgets::bit_pairs]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.bit_pairs
  (program1 : program.Program) (bits : program.Wires) (masks : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len bits
  let w ← program.Wires.slice bits 1#usize i
  let w1 ← program.Wires.every_other w
  let w2 ← program.Wires.every_other bits
  program.Program.and program1 w1 w2 masks

/-- [moulin_mpc::gadgets::MISSING]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.gadgets.MISSING : program.Wire := core.num.U32.MAX

/-- [moulin_mpc::gadgets::round_products]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.round_products (n : Std.Usize) : Result Std.Usize := do
  if n >= 2#usize
  then
    let i ← lift (n &&& 1#usize)
    if i = 0#usize
    then n - 1#usize
    else let i1 ← n / 2#usize
         i1 * 2#usize
  else let i ← n / 2#usize
       i * 2#usize

/-- [moulin_mpc::gadgets::{impl core::clone::Clone for moulin_mpc::gadgets::Segment}::clone]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Segment.Insts.CoreCloneClone.clone
  (self : gadgets.Segment) : Result gadgets.Segment := do
  ok self

/-- Trait implementation: [moulin_mpc::gadgets::{impl core::clone::Clone for moulin_mpc::gadgets::Segment}]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[reducible]
def _root_.moulin_mpc.gadgets.Segment.Insts.CoreCloneClone : core.clone.Clone gadgets.Segment
  := {
  clone := gadgets.Segment.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::gadgets::{impl core::marker::Copy for moulin_mpc::gadgets::Segment}]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[reducible]
def _root_.moulin_mpc.gadgets.Segment.Insts.CoreMarkerCopy : core.marker.Copy gadgets.Segment
  := {
  cloneInst := gadgets.Segment.Insts.CoreCloneClone
}

/-- [moulin_mpc::gadgets::factors]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.factors_loop.body
  (list : Slice gadgets.Segment) (iter : core.ops.range.Range Std.Usize)
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire)) ((alloc.vec.Vec program.Wire)
    × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some j =>
    let i ← 2#usize * j
    let s ← Slice.index_usize list i
    let xs1 ← alloc.vec.Vec.push xs s.equal
    let i1 ← 2#usize * j
    let i2 ← i1 + 1#usize
    let s1 ← Slice.index_usize list i2
    let ys1 ← alloc.vec.Vec.push ys s1.below
    let i3 ← 2#usize * j
    let i4 ← i3 + 2#usize
    let i5 := Slice.len list
    if i4 != i5
    then
      let i6 ← 2#usize * j
      let s2 ← Slice.index_usize list i6
      let xs2 ← alloc.vec.Vec.push xs1 s2.equal
      let i7 ← 2#usize * j
      let i8 ← i7 + 1#usize
      let s3 ← Slice.index_usize list i8
      let ys2 ← alloc.vec.Vec.push ys1 s3.equal
      ok (cont (iter1, xs2, ys2))
    else ok (cont (iter1, xs1, ys1))

/-- [moulin_mpc::gadgets::factors]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.factors_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice gadgets.Segment)
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, xs1, ys1) => gadgets.factors_loop.body list iter1 xs1 ys1)
    (iter, xs, ys)

/-- [moulin_mpc::gadgets::factors]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.factors
  (list : Slice gadgets.Segment) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  let i := Slice.len list
  let i1 ← i / 2#usize
  gadgets.factors_loop { start := 0#usize, «end» := i1 } list xs ys

/-- [moulin_mpc::gadgets::joined]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.joined_loop.body
  (list : Slice gadgets.Segment) (products : program.Wires) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (joined : alloc.vec.Vec gadgets.Segment) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec gadgets.Segment)) (program.Program × (alloc.vec.Vec
    gadgets.Segment)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, joined))
  | some j =>
    let i ← 2#usize * j
    let s ← Slice.index_usize list i
    let t ← program.Wire.times s.below moulin_core.field.Fp.ONE
    let i1 ← 2#usize * j
    let w ← program.Program.at program1 products i1
    let t1 ← program.Wire.times w moulin_core.field.Fp.ONE
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ t, t1 ]))
    let (below, program2) ← program.Program.sum program1 s1
    let i2 ← 2#usize * j
    let i3 ← i2 + 2#usize
    let equal ←
      if i3 != n
      then
        do
        let i4 ← 2#usize * j
        let i5 ← i4 + 1#usize
        program.Program.at program2 products i5
      else ok gadgets.MISSING
    let joined1 ←
      alloc.vec.Vec.push joined ({ below, equal } : gadgets.Segment)
    ok (cont (iter1, program2, joined1))

/-- [moulin_mpc::gadgets::joined]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.joined_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (list : Slice gadgets.Segment) (products : program.Wires) (n : Std.Usize)
  (joined : alloc.vec.Vec gadgets.Segment) :
  Result (program.Program × (alloc.vec.Vec gadgets.Segment))
  := do
  loop
    (fun (iter1, program2, joined1) => gadgets.joined_loop.body list products n
      iter1 program2 joined1)
    (iter, program1, joined)

/-- [moulin_mpc::gadgets::joined]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.joined
  (program1 : program.Program) (list : Slice gadgets.Segment)
  (products : program.Wires) :
  Result ((alloc.vec.Vec gadgets.Segment) × program.Program)
  := do
  let n := Slice.len list
  let i ← core.num.Usize.div_ceil n 2#usize
  let joined := alloc.vec.Vec.with_capacity gadgets.Segment i
  let i1 ← n / 2#usize
  let (program2, joined1) ←
    gadgets.joined_loop { start := 0#usize, «end» := i1 } program1 list
      products n joined
  let i2 ← n % 2#usize
  if i2 = 1#usize
  then
    let i3 ← n - 1#usize
    let s ← Slice.index_usize list i3
    let joined2 ← alloc.vec.Vec.push joined1 s
    ok (joined2, program2)
  else ok (joined1, program2)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::new]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Comparisons.new : Result gadgets.Comparisons := do
  ok { lists := (alloc.vec.Vec.new (alloc.vec.Vec gadgets.Segment)) }

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::round]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Comparisons.round_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec gadgets.Segment))
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire)) ((alloc.vec.Vec program.Wire)
    × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some c =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        gadgets.Segment)) v c
    let s := alloc.vec.Vec.deref v1
    let (xs1, ys1) ← gadgets.factors s xs ys
    ok (cont (iter1, xs1, ys1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::round]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Comparisons.round_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec gadgets.Segment))
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, xs1, ys1) => gadgets.Comparisons.round_loop0.body v iter1 xs1
      ys1)
    (iter, xs, ys)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::round]: loop body 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Comparisons.round_loop1.body
  (products : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec gadgets.Segment))
  (program1 : program.Program) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec gadgets.Segment)) × program.Program × Std.Usize)
    ((alloc.vec.Vec (alloc.vec.Vec gadgets.Segment)) × program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program1))
  | some c =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        gadgets.Segment)) v c
    let i := alloc.vec.Vec.len v1
    let count ← gadgets.round_products i
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        gadgets.Segment)) v c
    let s := alloc.vec.Vec.deref v2
    let i1 ← next + count
    let w ← program.Wires.slice products next i1
    let (v3, program2) ← gadgets.joined program1 s w
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec gadgets.Segment)) v c
    let next1 ← next + count
    let v4 := index_mut_back v3
    ok (cont (iter1, v4, program2, next1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::round]: loop 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Comparisons.round_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec gadgets.Segment))
  (program1 : program.Program) (products : program.Wires) (next : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec gadgets.Segment)) × program.Program)
  := do
  loop
    (fun (iter1, v1, program2, next1) => gadgets.Comparisons.round_loop1.body
      products iter1 v1 program2 next1)
    (iter, v, program1, next)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::round]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Comparisons.round
  (self : gadgets.Comparisons) (program1 : program.Program)
  (masks : gadgets.Masks) :
  Result (gadgets.Comparisons × program.Program × gadgets.Masks)
  := do
  let i := alloc.vec.Vec.len self.lists
  let (xs, ys) ←
    gadgets.Comparisons.round_loop0 { start := 0#usize, «end» := i } 
      self.lists (alloc.vec.Vec.new program.Wire) (alloc.vec.Vec.new
      program.Wire)
  let i1 := alloc.vec.Vec.len xs
  let (taken, masks1) ← gadgets.Masks.take masks i1
  let s := alloc.vec.Vec.deref xs
  let (x, program2) ← program.Program.list program1 s
  let s1 := alloc.vec.Vec.deref ys
  let (y, program3) ← program.Program.list program2 s1
  let (products, program4) ← program.Program.and program3 x y taken
  let i2 := alloc.vec.Vec.len self.lists
  let (v, program5) ←
    gadgets.Comparisons.round_loop1 { start := 0#usize, «end» := i2 }
      self.lists program4 products 0#usize
  ok ({ lists := v }, program5, masks1)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Comparisons}::result]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Comparisons.result
  (self : gadgets.Comparisons) (c : Std.Usize) : Result program.Wire := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      gadgets.Segment)) self.lists c
  let i := alloc.vec.Vec.len v
  massert (i = 1#usize)
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      gadgets.Segment)) self.lists c
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gadgets.Segment)
      v1 0#usize
  ok s.below

/-- [moulin_mpc::gadgets::first_one]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.first_one_loop.body
  (bits : Slice moulin_core.field.Fp) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sound : Bool) (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    (Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, sound))
  | some i =>
    let (iter2, sound1) ←
      if sound
      then
        do
        let f ← Slice.index_usize bits i
        let b ←
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f
            moulin_core.field.Fp.ZERO
        let b1 : Bool ←
          if b
          then ok true
          else
            do
            let f1 ← Slice.index_usize bits i
            moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f1
              moulin_core.field.Fp.ONE
        ok (iter1, b1)
      else ok (iter1, false)
    let i1 := Slice.len bits
    if first = i1
    then
      if i >= «from»
      then
        let f ← Slice.index_usize bits i
        let b ←
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f
            moulin_core.field.Fp.ONE
        if b
        then ok (cont (iter2, sound1, i))
        else ok (cont (iter2, sound1, first))
      else ok (cont (iter2, sound1, first))
    else ok (cont (iter2, sound1, first))

/-- [moulin_mpc::gadgets::first_one]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.first_one_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice moulin_core.field.Fp)
  («from» : Std.Usize) (sound : Bool) (first : Std.Usize) :
  Result (Std.Usize × Bool)
  := do
  loop
    (fun (iter1, sound1, first1) => gadgets.first_one_loop.body bits «from»
      iter1 sound1 first1)
    (iter, sound, first)

/-- [moulin_mpc::gadgets::first_one]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.first_one
  (bits : Slice moulin_core.field.Fp) («from» : Std.Usize) (sound : Bool) :
  Result (Std.Usize × Bool)
  := do
  let first := Slice.len bits
  let i := Slice.len bits
  gadgets.first_one_loop { start := 0#usize, «end» := i } bits «from» sound
    first

/-- [moulin_mpc::gadgets::half]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.half (x : Std.I64) : Result moulin_core.field.Fp := do
  let f ← moulin_core.field.Fp.from_i64 x
  let f1 ← program.HALF
  moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::new]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.NonceBlock.new_loop0.body
  (runs : Slice program.Wires) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (sound : Bool)
  (signs : alloc.vec.Vec gadgets.Signs) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Bool × (alloc.vec.Vec gadgets.Signs)) (program.Program × Bool ×
    (alloc.vec.Vec gadgets.Signs)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, sound, signs))
  | some j =>
    let w ← Slice.index_usize runs j
    let (s, program2, sound1) ← gadgets.Signs.new program1 w sound
    let signs1 ← alloc.vec.Vec.push signs s
    ok (cont (iter1, program2, sound1, signs1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::new]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.NonceBlock.new_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (runs : Slice program.Wires) (sound : Bool)
  (signs : alloc.vec.Vec gadgets.Signs) :
  Result (program.Program × Bool × (alloc.vec.Vec gadgets.Signs))
  := do
  loop
    (fun (iter1, program2, sound1, signs1) => gadgets.NonceBlock.new_loop0.body
      runs iter1 program2 sound1 signs1)
    (iter, program1, sound, signs)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::new]: loop body 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.NonceBlock.new_loop1.body
  (signs : alloc.vec.Vec gadgets.Signs) (iter : core.ops.range.Range Std.Usize)
  (la : alloc.vec.Vec program.Input) (lb : alloc.vec.Vec program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Input) × (alloc.vec.Vec program.Input)) ((alloc.vec.Vec
    program.Input) × (alloc.vec.Vec program.Input)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (la, lb))
  | some j =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gadgets.Signs)
        signs j
    let i ← Array.index_usize moulin_core.dist.M j
    let f ← gadgets.half i
    let i1 ← gadgets.Signs.times s f
    let la1 ← alloc.vec.Vec.push la i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gadgets.Signs)
        signs j
    let i2 ← Array.index_usize moulin_core.dist.V j
    let f1 ← gadgets.half i2
    let i3 ← gadgets.Signs.times s1 f1
    let lb1 ← alloc.vec.Vec.push lb i3
    ok (cont (iter1, la1, lb1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::new]: loop 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.NonceBlock.new_loop1
  (iter : core.ops.range.Range Std.Usize) (signs : alloc.vec.Vec gadgets.Signs)
  (la : alloc.vec.Vec program.Input) (lb : alloc.vec.Vec program.Input) :
  Result ((alloc.vec.Vec program.Input) × (alloc.vec.Vec program.Input))
  := do
  loop
    (fun (iter1, la1, lb1) => gadgets.NonceBlock.new_loop1.body signs iter1 la1
      lb1)
    (iter, la, lb)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::new]: loop body 2:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.NonceBlock.new_loop2.body
  (signs : alloc.vec.Vec gadgets.Signs) (iter : core.ops.range.Range Std.Usize)
  (lc : alloc.vec.Vec program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Input)) (alloc.vec.Vec program.Input))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lc)
  | some j =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gadgets.Signs)
        signs j
    let f ← program.HALF
    let i ← gadgets.Signs.times s f
    let lc1 ← alloc.vec.Vec.push lc i
    ok (cont (iter1, lc1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::new]: loop 2:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.NonceBlock.new_loop2
  (iter : core.ops.range.Range Std.Usize) (signs : alloc.vec.Vec gadgets.Signs)
  (lc : alloc.vec.Vec program.Input) :
  Result (alloc.vec.Vec program.Input)
  := do
  loop
    (fun (iter1, lc1) => gadgets.NonceBlock.new_loop2.body signs iter1 lc1)
    (iter, lc)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::new]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.NonceBlock.new
  (program1 : program.Program) (runs : Slice program.Wires)
  (last : Array program.Wires 2#usize)
  (product_masks : Array program.Wires 2#usize) (sound : Bool) :
  Result (gadgets.NonceBlock × program.Program × Bool)
  := do
  let i ← moulin_core.dist.SIGNS + moulin_core.dist.BITS
  let signs := alloc.vec.Vec.with_capacity gadgets.Signs i
  let i1 ← moulin_core.dist.SIGNS + moulin_core.dist.BITS
  let (program2, sound1, signs1) ←
    gadgets.NonceBlock.new_loop0 { start := 0#usize, «end» := i1 } program1
      runs sound signs
  let w ← Array.index_usize last 0#usize
  let (sign, program3, sound2) ← gadgets.Signs.new program2 w sound1
  let w1 ← Array.index_usize last 0#usize
  let i2 ← program.Wires.impl.len w1
  let w2 ← program.Program.ones program3 i2
  let i3 ← lift (UScalar.hcast .I64 moulin_core.dist.BITS)
  let f ← gadgets.half i3
  let f1 ← program.Factor.number f
  let y ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [ { wires := w2, factor := f1 } ] : Array
      program.Input 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (la, lb) ←
    gadgets.NonceBlock.new_loop1
      { start := 0#usize, «end» := moulin_core.dist.SIGNS } signs1
      (alloc.vec.Vec.new program.Input) (alloc.vec.Vec.new program.Input)
  let i4 ← moulin_core.dist.SIGNS + moulin_core.dist.BITS
  let lc ←
    gadgets.NonceBlock.new_loop2
      { start := moulin_core.dist.SIGNS, «end» := i4 } signs1 ret
  let s := alloc.vec.Vec.deref la
  let (w3, program4) ← program.Program.lanes program3 s
  let s1 := alloc.vec.Vec.deref lb
  let (w4, program5) ← program.Program.lanes program4 s1
  let s2 := alloc.vec.Vec.deref lc
  let (w5, program6) ← program.Program.lanes program5 s2
  let w6 ← Array.index_usize last 1#usize
  ok
    ({
       sign,
       sign_masks := w6,
       product_masks,
       sums := (Array.make 3#usize [ w3, w4, w5 ]),
       product := program.Wires.NONE,
       nonces := program.Wires.NONE
     }, program6, sound2)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::multiply]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.NonceBlock.multiply
  (self : gadgets.NonceBlock) (program1 : program.Program) :
  Result (gadgets.NonceBlock × program.Program)
  := do
  let w ← Array.index_usize self.sums 1#usize
  let w1 ← Array.index_usize self.sums 2#usize
  let w2 ← Array.index_usize self.product_masks 0#usize
  let w3 ← Array.index_usize self.product_masks 1#usize
  let (w4, program2) ← program.Program.product program1 w w1 w2 w3
  ok ({ self with product := w4 }, program2)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::mix]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.NonceBlock.mix
  (self : gadgets.NonceBlock) (program1 : program.Program) :
  Result (gadgets.NonceBlock × program.Program)
  := do
  let w ← Array.index_usize self.sums 0#usize
  let (entries, program2) ←
    program.Program.combine program1 w moulin_core.field.Fp.ONE self.product
      moulin_core.field.Fp.ONE
  let (mixed, program3) ←
    program.Program.map program2 entries maps.Map.Hadamard
  let (w1, program4) ←
    program.Program.times_sign program3 self.sign.a self.sign.inverses mixed
      self.sign_masks
  ok ({ self with nonces := w1 }, program4)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::NonceBlock}::nonces]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.NonceBlock.impl.nonces
  (self : gadgets.NonceBlock) : Result program.Wires := do
  ok self.nonces

/-- [moulin_mpc::gadgets::NOISE_MASKS]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.gadgets.NOISE_MASKS : Std.Usize := 1165#usize

/-- [moulin_mpc::gadgets::FIRST_JOINS]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.gadgets.FIRST_JOINS : Array (Array Std.Usize 2#usize) 2#usize :=
  Array.make 2#usize [
    Array.make 2#usize [ 96#usize, 24#usize ],
    Array.make 2#usize [ 6#usize, 1#usize ]
    ]

/-- [moulin_mpc::gadgets::SECOND_JOINS]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.gadgets.SECOND_JOINS : Array (Array Std.Usize 2#usize) 1#usize :=
  Array.make 1#usize [ Array.make 2#usize [ 120#usize, 7#usize ] ]

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::new]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.new_loop0.body
  (numbers : Slice program.Wires) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (sound : Bool)
  (all : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Bool × (alloc.vec.Vec program.Wires)) (program.Program × Bool ×
    (alloc.vec.Vec program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, sound, all))
  | some u =>
    let w ← Slice.index_usize numbers u
    let (w1, program2, sound1) ← gadgets.bits program1 w sound
    let all1 ← alloc.vec.Vec.push all w1
    ok (cont (iter1, program2, sound1, all1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::new]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.new_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (numbers : Slice program.Wires) (sound : Bool)
  (all : alloc.vec.Vec program.Wires) :
  Result (program.Program × Bool × (alloc.vec.Vec program.Wires))
  := do
  loop
    (fun (iter1, program2, sound1, all1) => gadgets.Noise.new_loop0.body
      numbers iter1 program2 sound1 all1)
    (iter, program1, sound, all)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::new]: loop body 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.new_loop1.body
  (candidates : Slice program.Wires) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (sound : Bool)
  (all : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Bool × (alloc.vec.Vec program.Wires)) (program.Program × Bool ×
    (alloc.vec.Vec program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, sound, all))
  | some c =>
    let w ← Slice.index_usize candidates c
    let (w1, program2, sound1) ← gadgets.bits program1 w sound
    let all1 ← alloc.vec.Vec.push all w1
    ok (cont (iter1, program2, sound1, all1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::new]: loop 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.new_loop1
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (candidates : Slice program.Wires) (sound : Bool)
  (all : alloc.vec.Vec program.Wires) :
  Result (program.Program × Bool × (alloc.vec.Vec program.Wires))
  := do
  loop
    (fun (iter1, program2, sound1, all1) => gadgets.Noise.new_loop1.body
      candidates iter1 program2 sound1 all1)
    (iter, program1, sound, all)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::new]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.new
  (program1 : program.Program) (numbers : Slice program.Wires)
  (low_bits : program.Wires) (candidates : Slice program.Wires)
  (masks : program.Wires) (sound : Bool) :
  Result (gadgets.Noise × program.Program × Bool)
  := do
  let i ← program.Wires.impl.len masks
  massert (i = gadgets.NOISE_MASKS)
  let i1 ← moulin_core.dist.NUMBERS + moulin_core.dist.CANDIDATES
  let all := alloc.vec.Vec.with_capacity program.Wires i1
  let (program2, sound1, all1) ←
    gadgets.Noise.new_loop0
      { start := 0#usize, «end» := moulin_core.dist.NUMBERS } program1 numbers
      sound all
  let (low_bits1, program3, sound2) ← gadgets.bits program2 low_bits sound1
  let (program4, sound3, all2) ←
    gadgets.Noise.new_loop1
      { start := 0#usize, «end» := moulin_core.dist.CANDIDATES } program3
      candidates sound2 all1
  let m ← gadgets.Masks.new masks
  let c ← gadgets.Comparisons.new
  let i2 ← maps.SETS
  let i3 ← moulin_core.dist.CANDIDATES * i2
  let v ←
    alloc.vec.from_elem program.Wire.Insts.CoreCloneClone gadgets.MISSING i3
  ok
    ({
       numbers := all2,
       pairs := (alloc.vec.Vec.new program.Wires),
       low_bits := low_bits1,
       masks := m,
       comparisons := c,
       sets := v,
       in_range := program.Opened.NOWHERE
     }, program4, sound3)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::take]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.take
  (self : gadgets.Noise) (count : Std.Usize) :
  Result (program.Wires × gadgets.Noise)
  := do
  let (w, m) ← gadgets.Masks.take self.masks count
  ok (w, { self with masks := m })

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::candidate_bits]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.candidate_bits
  (self : gadgets.Noise) (c : Std.Usize) : Result program.Wires := do
  let i ← moulin_core.dist.NUMBERS + c
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
    self.numbers i

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::pairs]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.impl.pairs_loop0.body
  (v : alloc.vec.Vec program.Wires) (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec program.Wires) (low : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wires) × (alloc.vec.Vec program.Wires)) ((alloc.vec.Vec
    program.Wires) × (alloc.vec.Vec program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low))
  | some u =>
    let bits ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        v u
    let i ← program.Wires.impl.len bits
    let w ← program.Wires.slice bits 1#usize i
    let w1 ← program.Wires.every_other w
    let high1 ← alloc.vec.Vec.push high w1
    let w2 ← program.Wires.every_other bits
    let low1 ← alloc.vec.Vec.push low w2
    ok (cont (iter1, high1, low1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::pairs]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.impl.pairs_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Wires)
  (high : alloc.vec.Vec program.Wires) (low : alloc.vec.Vec program.Wires) :
  Result ((alloc.vec.Vec program.Wires) × (alloc.vec.Vec program.Wires))
  := do
  loop
    (fun (iter1, high1, low1) => gadgets.Noise.impl.pairs_loop0.body v iter1
      high1 low1)
    (iter, high, low)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::pairs]: loop body 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.impl.pairs_loop1.body
  (v : alloc.vec.Vec program.Wires) (products : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec program.Wires)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wires) × Std.Usize) (alloc.vec.Vec program.Wires))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some u =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        v u
    let i ← program.Wires.impl.len w
    let count ← i / 2#usize
    let i1 ← «at» + count
    let w1 ← program.Wires.slice products «at» i1
    let v2 ← alloc.vec.Vec.push v1 w1
    let at1 ← «at» + count
    ok (cont (iter1, v2, at1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::pairs]: loop 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.impl.pairs_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Wires)
  (v1 : alloc.vec.Vec program.Wires) (products : program.Wires)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec program.Wires)
  := do
  loop
    (fun (iter1, v2, at1) => gadgets.Noise.impl.pairs_loop1.body v products
      iter1 v2 at1)
    (iter, v1, «at»)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::pairs]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.impl.pairs
  (self : gadgets.Noise) (program1 : program.Program) :
  Result (gadgets.Noise × program.Program)
  := do
  let i := alloc.vec.Vec.len self.numbers
  let (high, low) ←
    gadgets.Noise.impl.pairs_loop0 { start := 0#usize, «end» := i }
      self.numbers (alloc.vec.Vec.new program.Wires) (alloc.vec.Vec.new
      program.Wires)
  let s := alloc.vec.Vec.deref high
  let (high1, program2) ← program.Program.concat program1 s
  let s1 := alloc.vec.Vec.deref low
  let (low1, program3) ← program.Program.concat program2 s1
  let i1 ← program.Wires.impl.len high1
  let (masks, m) ← gadgets.Masks.take self.masks i1
  let (products, program4) ← program.Program.and program3 high1 low1 masks
  let i2 := alloc.vec.Vec.len self.numbers
  let v ←
    gadgets.Noise.impl.pairs_loop1 { start := 0#usize, «end» := i2 }
      self.numbers self.pairs products 0#usize
  ok ({ self with pairs := v, masks := m }, program4)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::compare]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.compare_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gadgets.Noise ×
    program.Program) (gadgets.Noise × program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some row =>
    let (u, _, _) ← Array.index_usize moulin_core.dist.THRESHOLDS row
    let (_, threshold, _) ← Array.index_usize moulin_core.dist.THRESHOLDS row
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.numbers u
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.pairs u
    let (c, program2) ←
      gadgets.Comparisons.push self.comparisons program1 w w1 threshold
    ok (cont (iter1, { self with comparisons := c }, program2))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::compare]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.compare_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) :
  Result (gadgets.Noise × program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => gadgets.Noise.compare_loop0.body iter1
      self1 program2)
    (iter, self, program1)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::compare]: loop body 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.compare_loop1.body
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

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::compare]: loop 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.compare_loop1
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) :
  Result (gadgets.Noise × program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => gadgets.Noise.compare_loop1.body iter1
      self1 program2)
    (iter, self, program1)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::compare]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.compare
  (self : gadgets.Noise) (program1 : program.Program) :
  Result (gadgets.Noise × program.Program)
  := do
  let s ← lift (Array.to_slice moulin_core.dist.THRESHOLDS)
  let i := Slice.len s
  let (self1, program2) ←
    gadgets.Noise.compare_loop0 { start := 0#usize, «end» := i } self program1
  let i1 ← moulin_core.dist.NUMBERS + moulin_core.dist.CANDIDATES
  gadgets.Noise.compare_loop1
    { start := moulin_core.dist.NUMBERS, «end» := i1 } self1 program2

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::round]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.round
  (self : gadgets.Noise) (program1 : program.Program) :
  Result (gadgets.Noise × program.Program)
  := do
  let (c, program2, m) ←
    gadgets.Comparisons.round self.comparisons program1 self.masks
  ok ({ self with masks := m, comparisons := c }, program2)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::join]: loop body 2:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.join_loop0_loop0_loop0.body
  (self : gadgets.Noise) (c : Std.Usize) (left : Std.Usize) (right : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) (joined : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec Std.Usize))
    (gadgets.Noise × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, xs, ys, joined))
  | some xy =>
    let i ← maps.SETS
    let x ← xy / i
    let i1 ← maps.SETS
    let y ← xy % i1
    if x != 0#usize
    then
      if y != 0#usize
      then
        let i2 ← lift (~~~ left)
        let i3 ← lift (x &&& i2)
        if i3 = 0#usize
        then
          let i4 ← lift (~~~ right)
          let i5 ← lift (y &&& i4)
          if i5 = 0#usize
          then
            let i6 ← maps.SETS
            let i7 ← i6 * c
            let i8 ← i7 + x
            let w ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) self.sets i8
            let xs1 ← alloc.vec.Vec.push xs w
            let i9 ← maps.SETS
            let i10 ← i9 * c
            let i11 ← i10 + y
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) self.sets i11
            let ys1 ← alloc.vec.Vec.push ys w1
            let i12 ← maps.SETS
            let i13 ← i12 * c
            let i14 ← lift (x ||| y)
            let i15 ← i13 + i14
            let joined1 ← alloc.vec.Vec.push joined i15
            ok (cont (iter1, xs1, ys1, joined1))
          else ok (cont (iter1, xs, ys, joined))
        else ok (cont (iter1, xs, ys, joined))
      else ok (cont (iter1, xs, ys, joined))
    else ok (cont (iter1, xs, ys, joined))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::join]: loop 2:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.join_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire)
  (joined : alloc.vec.Vec Std.Usize) (c : Std.Usize) (left : Std.Usize)
  (right : Std.Usize) :
  Result (gadgets.Noise × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, xs1, ys1, joined1) =>
      gadgets.Noise.join_loop0_loop0_loop0.body self c left right iter1 xs1 ys1
      joined1)
    (iter, xs, ys, joined)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::join]: loop body 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.join_loop0_loop0.body
  (joins : Slice (Array Std.Usize 2#usize)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire)
  (joined : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gadgets.Noise ×
    (alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire) ×
    (alloc.vec.Vec Std.Usize)) (gadgets.Noise × (alloc.vec.Vec program.Wire) ×
    (alloc.vec.Vec program.Wire) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, xs, ys, joined))
  | some j =>
    let a ← Slice.index_usize joins j
    let left ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize joins j
    let right ← Array.index_usize a1 1#usize
    let i ← maps.SETS
    let i1 ← maps.SETS
    let i2 ← i * i1
    let (self1, xs1, ys1, joined1) ←
      gadgets.Noise.join_loop0_loop0_loop0 { start := 0#usize, «end» := i2 }
        self xs ys joined c left right
    ok (cont (iter1, self1, xs1, ys1, joined1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::join]: loop 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.join_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (joins : Slice (Array Std.Usize 2#usize)) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) (joined : alloc.vec.Vec Std.Usize)
  (c : Std.Usize) :
  Result (gadgets.Noise × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, self1, xs1, ys1, joined1) =>
      gadgets.Noise.join_loop0_loop0.body joins c iter1 self1 xs1 ys1 joined1)
    (iter, self, xs, ys, joined)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::join]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.join_loop0.body
  (joins : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire)
  (joined : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gadgets.Noise ×
    (alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire) ×
    (alloc.vec.Vec Std.Usize)) (gadgets.Noise × (alloc.vec.Vec program.Wire) ×
    (alloc.vec.Vec program.Wire) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, xs, ys, joined))
  | some c =>
    let i := Slice.len joins
    let (self1, xs1, ys1, joined1) ←
      gadgets.Noise.join_loop0_loop0 { start := 0#usize, «end» := i } self
        joins xs ys joined c
    ok (cont (iter1, self1, xs1, ys1, joined1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::join]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.join_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (joins : Slice (Array Std.Usize 2#usize)) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) (joined : alloc.vec.Vec Std.Usize) :
  Result (gadgets.Noise × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, self1, xs1, ys1, joined1) => gadgets.Noise.join_loop0.body
      joins iter1 self1 xs1 ys1 joined1)
    (iter, self, xs, ys, joined)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::join]: loop body 3:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.join_loop1.body
  (program1 : program.Program) (joined : alloc.vec.Vec Std.Usize)
  (products : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let w ← program.Program.at program1 products i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        joined i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Wire) v i1
    let v1 := index_mut_back w
    ok (cont (iter1, v1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::join]: loop 3:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.join_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Wire)
  (program1 : program.Program) (joined : alloc.vec.Vec Std.Usize)
  (products : program.Wires) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, v1) => gadgets.Noise.join_loop1.body program1 joined products
      iter1 v1)
    (iter, v)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::join]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.join
  (self : gadgets.Noise) (program1 : program.Program)
  (joins : Slice (Array Std.Usize 2#usize)) :
  Result (gadgets.Noise × program.Program)
  := do
  let (self1, xs, ys, joined) ←
    gadgets.Noise.join_loop0
      { start := 0#usize, «end» := moulin_core.dist.CANDIDATES } self joins
      (alloc.vec.Vec.new program.Wire) (alloc.vec.Vec.new program.Wire)
      (alloc.vec.Vec.new Std.Usize)
  let s := alloc.vec.Vec.deref xs
  let (x, program2) ← program.Program.list program1 s
  let s1 := alloc.vec.Vec.deref ys
  let (y, program3) ← program.Program.list program2 s1
  let i := alloc.vec.Vec.len joined
  let (masks, m) ← gadgets.Masks.take self1.masks i
  let (products, program4) ← program.Program.and program3 x y masks
  let i1 := alloc.vec.Vec.len joined
  let v ←
    gadgets.Noise.join_loop1 { start := 0#usize, «end» := i1 } self1.sets
      program4 joined products
  ok ({ self1 with masks := m, sets := v }, program4)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::first_joins]: loop body 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.first_joins_loop0_loop0.body
  (program1 : program.Program) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gadgets.Noise)
    gadgets.Noise)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some bit =>
    let i ← moulin_core.dist.NUMBERS + c
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.numbers i
    let i1 ← lift (UScalar.cast .Usize moulin_core.dist.CELL_LOG)
    let i2 ← i1 + bit
    let w1 ← program.Program.at program1 w i2
    let i3 ← maps.SETS
    let i4 ← i3 * c
    let i5 ← 1#usize <<< bit
    let i6 ← i4 + i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Wire) self.sets i6
    let v := index_mut_back w1
    ok (cont (iter1, { self with sets := v }))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::first_joins]: loop 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.first_joins_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) (c : Std.Usize) :
  Result gadgets.Noise
  := do
  loop
    (fun (iter1, self1) => gadgets.Noise.first_joins_loop0_loop0.body program1
      c iter1 self1)
    (iter, self)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::first_joins]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.first_joins_loop0.body
  (program1 : program.Program) (iter : core.ops.range.Range Std.Usize)
  (self : gadgets.Noise) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gadgets.Noise)
    gadgets.Noise)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let i ← moulin_core.dist.TOP_BITS
    let self1 ←
      gadgets.Noise.first_joins_loop0_loop0 { start := 0#usize, «end» := i }
        self program1 c
    let i1 ← moulin_core.dist.NUMBERS + c
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self1.pairs i1
    let w1 ← program.Program.at program1 w 19#usize
    let i2 ← maps.SETS
    let i3 ← i2 * c
    let i4 ← i3 + 6#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Wire) self1.sets i4
    let i5 ← moulin_core.dist.NUMBERS + c
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self1.pairs i5
    let w3 ← program.Program.at program1 w2 20#usize
    let v := index_mut_back w1
    let i6 ← maps.SETS
    let i7 ← i6 * c
    let i8 ← i7 + 24#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Wire) v i8
    let i9 ← moulin_core.dist.NUMBERS + c
    let w4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self1.pairs i9
    let w5 ← program.Program.at program1 w4 21#usize
    let v1 := index_mut_back1 w3
    let i10 ← maps.SETS
    let i11 ← i10 * c
    let i12 ← i11 + 96#usize
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Wire) v1 i12
    let v2 := index_mut_back2 w5
    ok (cont (iter1, { self1 with sets := v2 }))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::first_joins]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.first_joins_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) :
  Result gadgets.Noise
  := do
  loop
    (fun (iter1, self1) => gadgets.Noise.first_joins_loop0.body program1 iter1
      self1)
    (iter, self)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::first_joins]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.first_joins
  (self : gadgets.Noise) (program1 : program.Program) :
  Result (gadgets.Noise × program.Program)
  := do
  let self1 ←
    gadgets.Noise.first_joins_loop0
      { start := 0#usize, «end» := moulin_core.dist.CANDIDATES } self program1
  let s ← lift (Array.to_slice gadgets.FIRST_JOINS)
  gadgets.Noise.join self1 program1 s

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::second_joins]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.second_joins
  (self : gadgets.Noise) (program1 : program.Program) :
  Result (gadgets.Noise × program.Program)
  := do
  let s ← lift (Array.to_slice gadgets.SECOND_JOINS)
  gadgets.Noise.join self program1 s

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::open_ranges]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.open_ranges_loop.body
  (self : gadgets.Noise) (iter : core.ops.range.Range Std.Usize)
  (results : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (gadgets.Noise × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, results))
  | some c =>
    let s ← lift (Array.to_slice moulin_core.dist.THRESHOLDS)
    let i := Slice.len s
    let i1 ← i + c
    let w ← gadgets.Comparisons.result self.comparisons i1
    let results1 ← alloc.vec.Vec.push results w
    ok (cont (iter1, results1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::open_ranges]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.open_ranges_loop
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (results : alloc.vec.Vec program.Wire) :
  Result (gadgets.Noise × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, results1) => gadgets.Noise.open_ranges_loop.body self iter1
      results1)
    (iter, results)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::open_ranges]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.open_ranges
  (self : gadgets.Noise) (program1 : program.Program) :
  Result (gadgets.Noise × program.Program)
  := do
  let results :=
    alloc.vec.Vec.with_capacity program.Wire moulin_core.dist.CANDIDATES
  let (self1, results1) ←
    gadgets.Noise.open_ranges_loop
      { start := 0#usize, «end» := moulin_core.dist.CANDIDATES } self results
  let s := alloc.vec.Vec.deref results1
  let (results2, program2) ← program.Program.list program1 s
  let (o, program3) ← program.Program.open program2 results2
  let b ← gadgets.Masks.spent self1.masks
  massert b
  ok ({ self1 with in_range := o }, program3)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::candidate]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.candidate
  (self : gadgets.Noise) (program1 : program.Program) (sound : Bool) :
  Result (Std.Usize × Bool)
  := do
  let s ←
    program.Program.opened_run program1 self.in_range.first
      moulin_core.dist.CANDIDATES
  gadgets.first_one s 0#usize sound

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::masked_noise]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.masked_noise_loop0.body
  (self : gadgets.Noise) (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec program.Term) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Term)) (gadgets.Noise × (alloc.vec.Vec program.Term)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, terms))
  | some row =>
    let w ← gadgets.Comparisons.result self.comparisons row
    let (_, _, i) ← Array.index_usize moulin_core.dist.THRESHOLDS row
    let i1 ← 1#i64 <<< i
    let f ← moulin_core.field.Fp.from_i64 i1
    let t ← program.Wire.times w f
    let terms1 ← alloc.vec.Vec.push terms t
    ok (cont (iter1, terms1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::masked_noise]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.masked_noise_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (terms : alloc.vec.Vec program.Term) :
  Result (gadgets.Noise × (alloc.vec.Vec program.Term))
  := do
  loop
    (fun (iter1, terms1) => gadgets.Noise.masked_noise_loop0.body self iter1
      terms1)
    (iter, terms)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::masked_noise]: loop body 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.masked_noise_loop1.body
  (self : gadgets.Noise) (program1 : program.Program)
  (iter : core.ops.range.Range Std.Usize) (terms : alloc.vec.Vec program.Term)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Term)) (gadgets.Noise × (alloc.vec.Vec program.Term)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, terms))
  | some j =>
    let w ← program.Program.at program1 self.low_bits j
    let i ← j % moulin_core.dist.NOISE_PERIOD
    let i1 ← 1#i64 <<< i
    let f ← moulin_core.field.Fp.from_i64 i1
    let t ← program.Wire.times w f
    let terms1 ← alloc.vec.Vec.push terms t
    ok (cont (iter1, terms1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::masked_noise]: loop 1:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.masked_noise_loop1
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) (terms : alloc.vec.Vec program.Term) :
  Result (gadgets.Noise × (alloc.vec.Vec program.Term))
  := do
  loop
    (fun (iter1, terms1) => gadgets.Noise.masked_noise_loop1.body self program1
      iter1 terms1)
    (iter, terms)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::masked_noise]: loop body 2:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.masked_noise_loop2.body
  (self : gadgets.Noise) (program1 : program.Program) (candidate : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (terms : alloc.vec.Vec program.Term)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Term)) (alloc.vec.Vec program.Term))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some j =>
    let i ← moulin_core.dist.NUMBERS + candidate
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.numbers i
    let w1 ← program.Program.at program1 w j
    let i1 ← 1#i64 <<< j
    let f ← moulin_core.field.Fp.from_i64 i1
    let t ← program.Wire.times w1 f
    let terms1 ← alloc.vec.Vec.push terms t
    ok (cont (iter1, terms1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::masked_noise]: loop 2:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.masked_noise_loop2
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (program1 : program.Program) (candidate : Std.Usize)
  (terms : alloc.vec.Vec program.Term) :
  Result (alloc.vec.Vec program.Term)
  := do
  loop
    (fun (iter1, terms1) => gadgets.Noise.masked_noise_loop2.body self program1
      candidate iter1 terms1)
    (iter, terms)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::masked_noise]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.masked_noise
  (self : gadgets.Noise) (program1 : program.Program) (candidate : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let s ← lift (Array.to_slice moulin_core.dist.THRESHOLDS)
  let i := Slice.len s
  let (self1, terms) ←
    gadgets.Noise.masked_noise_loop0 { start := 0#usize, «end» := i } self
      (alloc.vec.Vec.new program.Term)
  let (self2, terms1) ←
    gadgets.Noise.masked_noise_loop1
      { start := 0#usize, «end» := moulin_core.dist.NOISE_BITS } self1 program1
      terms
  let terms2 ←
    gadgets.Noise.masked_noise_loop2
      { start := 0#usize, «end» := moulin_core.dist.CANDIDATE_BITS } self2
      program1 candidate terms1
  let s1 := alloc.vec.Vec.deref terms2
  program.Program.sum program1 s1

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::cell_bits]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Noise.cell_bits_loop.body
  (self : gadgets.Noise) (candidate : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sets : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some set =>
    let i ← maps.SETS
    let i1 ← i * candidate
    let i2 ← i1 + set
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        self.sets i2
    let sets1 ← alloc.vec.Vec.push sets w
    ok (cont (iter1, sets1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::cell_bits]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Noise.cell_bits_loop
  (iter : core.ops.range.Range Std.Usize) (self : gadgets.Noise)
  (candidate : Std.Usize) (sets : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, sets1) => gadgets.Noise.cell_bits_loop.body self candidate
      iter1 sets1)
    (iter, sets)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Noise}::cell_bits]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Noise.cell_bits
  (self : gadgets.Noise) (program1 : program.Program) (candidate : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let w ← program.Program.one program1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ w ] : Array program.Wire
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← maps.SETS
  let sets ←
    gadgets.Noise.cell_bits_loop { start := 1#usize, «end» := i } self
      candidate ret
  let s := alloc.vec.Vec.deref sets
  let (sets1, program2) ← program.Program.list program1 s
  let (w1, program3) ← program.Program.map program2 sets1 maps.Map.OneHot
  let w2 ← program.Wires.slice w1 0#usize moulin_core.dist.CELLS
  ok (w2, program3)

/-- [moulin_mpc::gadgets::weighted_signs]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.weighted_signs_loop.body
  (a : program.Wires) (first : Std.Usize) (run : Std.Usize)
  (weights : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (sound : Bool)
  (inputs : alloc.vec.Vec program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Bool × (alloc.vec.Vec program.Input)) (program.Program × Bool ×
    (alloc.vec.Vec program.Input)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, sound, inputs))
  | some k =>
    let i ← run * k
    let i1 ← first + i
    let i2 ← k + 1#usize
    let i3 ← run * i2
    let i4 ← first + i3
    let w ← program.Wires.slice a i1 i4
    let (signs, program2, sound1) ← gadgets.Signs.new program1 w sound
    let i5 ← Slice.index_usize weights k
    let f ← gadgets.half i5
    let i6 ← gadgets.Signs.times signs f
    let inputs1 ← alloc.vec.Vec.push inputs i6
    ok (cont (iter1, program2, sound1, inputs1))

/-- [moulin_mpc::gadgets::weighted_signs]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.weighted_signs_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (a : program.Wires) (first : Std.Usize) (run : Std.Usize)
  (weights : Slice Std.I64) (sound : Bool)
  (inputs : alloc.vec.Vec program.Input) :
  Result (program.Program × Bool × (alloc.vec.Vec program.Input))
  := do
  loop
    (fun (iter1, program2, sound1, inputs1) => gadgets.weighted_signs_loop.body
      a first run weights iter1 program2 sound1 inputs1)
    (iter, program1, sound, inputs)

/-- [moulin_mpc::gadgets::weighted_signs]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.weighted_signs
  (program1 : program.Program) (a : program.Wires) (first : Std.Usize)
  (run : Std.Usize) (weights : Slice Std.I64) (sound : Bool) :
  Result (program.Wires × program.Program × Bool)
  := do
  let i := Slice.len weights
  let inputs := alloc.vec.Vec.with_capacity program.Input i
  let i1 := Slice.len weights
  let (program2, sound1, inputs1) ←
    gadgets.weighted_signs_loop { start := 0#usize, «end» := i1 } program1 a
      first run weights sound inputs
  let s := alloc.vec.Vec.deref inputs1
  let (w, program3) ← program.Program.lanes program2 s
  ok (w, program3, sound1)

/-- [moulin_mpc::gadgets::wide_key]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.wide_key
  (program1 : program.Program) (a : program.Wires) (sound : Bool) :
  Result (program.Wires × program.Program × Bool)
  := do
  let s ← lift (Array.to_slice moulin_core.params.WIDE_S1)
  let i ← moulin_core.fips.LEN_L
  let (s1, program2, sound1) ←
    gadgets.weighted_signs program1 a 0#usize i s sound
  let s2 ← lift (Array.to_slice moulin_core.params.WIDE_S1)
  let i1 := Slice.len s2
  let i2 ← moulin_core.fips.LEN_L
  let i3 ← i1 * i2
  let s3 ← lift (Array.to_slice moulin_core.params.WIDE_S2)
  let i4 ← moulin_core.fips.LEN_K
  let (s21, program3, sound2) ←
    gadgets.weighted_signs program2 a i3 i4 s3 sound1
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ s1, s21 ]))
  let (w, program4) ← program.Program.concat program3 s4
  ok (w, program4, sound2)

/-- [moulin_mpc::gadgets::CUBES]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.gadgets.CUBES : Result Std.U64 := do
  let i ← moulin_core.field.P
  let i1 ← i - 1#u64
  i1 / 3#u64

/-- [moulin_mpc::gadgets::CUBE_ROOT]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.gadgets.CUBE_ROOT : Result Std.U64 := do
  let i ← gadgets.CUBES
  let i1 ← i % 3#u64
  if i1 = 1#u64
  then
    let i2 ← gadgets.CUBES
    let i3 ← 2#u64 * i2
    let i4 ← i3 + 1#u64
    i4 / 3#u64
  else let i2 ← gadgets.CUBES
       let i3 ← i2 + 1#u64
       i3 / 3#u64

/-- [moulin_mpc::gadgets::{impl core::clone::Clone for moulin_mpc::gadgets::Trits}::clone]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Trits.Insts.CoreCloneClone.clone
  (self : gadgets.Trits) : Result gadgets.Trits := do
  ok self

/-- Trait implementation: [moulin_mpc::gadgets::{impl core::clone::Clone for moulin_mpc::gadgets::Trits}]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[reducible]
def _root_.moulin_mpc.gadgets.Trits.Insts.CoreCloneClone : core.clone.Clone gadgets.Trits := {
  clone := gadgets.Trits.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::gadgets::{impl core::marker::Copy for moulin_mpc::gadgets::Trits}]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[reducible]
def _root_.moulin_mpc.gadgets.Trits.Insts.CoreMarkerCopy : core.marker.Copy gadgets.Trits := {
  cloneInst := gadgets.Trits.Insts.CoreCloneClone
}

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Trits}::NONE]
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.gadgets.Trits.NONE : gadgets.Trits :=
  {
    a := program.Wires.NONE,
    squares := program.Wires.NONE,
    cubes := program.Wires.NONE,
    opened := program.Opened.NOWHERE
  }

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Trits}::new]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Trits.new
  (program1 : program.Program) (a : program.Wires) (masks : program.Wires) :
  Result (gadgets.Trits × program.Program)
  := do
  let (squares, program2) ← program.Program.products_of program1 a a
  let (masked, program3) ← program.Program.open_masked program2 squares masks
  let (products, program4) ← program.Program.products_of program3 a masks
  let f ← program.Factor.opened moulin_core.field.Fp.ONE masked
  let f1 ← program.Factor.ONE
  let s ←
    lift (Array.to_slice
      (Array.make 2#usize [
        ({ wires := a, factor := f } : program.Input),
        ({ wires := products, factor := f1 } : program.Input)
        ]))
  let (cubes, program5) ← program.Program.lanes program4 s
  ok ({ a, squares, cubes, opened := program.Opened.NOWHERE }, program5)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Trits}::open]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Trits.open
  (self : gadgets.Trits) (program1 : program.Program) :
  Result (gadgets.Trits × program.Program)
  := do
  let (o, program2) ← program.Program.open program1 self.cubes
  ok ({ self with opened := o }, program2)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Trits}::trits]: loop body 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.gadgets.Trits.trits_loop.body
  (o : program.Opened) (program1 : program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec moulin_core.field.Fp)
  (second : alloc.vec.Vec moulin_core.field.Fp) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp) × (alloc.vec.Vec moulin_core.field.Fp) × Bool)
    ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fp) × Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (first, second, all))
  | some i =>
    let i1 ← o.first + i
    let y ← program.Program.opened program1 i1
    let i2 ← gadgets.CUBES
    let i3 ← gadgets.CUBE_ROOT
    let i4 ← i2 - i3
    let inverse ← moulin_core.field.Fp.pow y i4
    let all1 : Bool ←
      if all
      then
        do
        let i5 ← gadgets.CUBES
        let f ← moulin_core.field.Fp.pow y i5
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f
          moulin_core.field.Fp.ONE
      else ok false
    let first1 ← alloc.vec.Vec.push first inverse
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul inverse inverse
    let second1 ← alloc.vec.Vec.push second f
    ok (cont (iter1, first1, second1, all1))

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Trits}::trits]: loop 0:
    Source: 'moulin/mpc/src/gadgets.rs' -/
@[rust_loop]
def _root_.moulin_mpc.gadgets.Trits.trits_loop
  (iter : core.ops.range.Range Std.Usize) (o : program.Opened)
  (program1 : program.Program) (first : alloc.vec.Vec moulin_core.field.Fp)
  (second : alloc.vec.Vec moulin_core.field.Fp) (all : Bool) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fp) × Bool)
  := do
  loop
    (fun (iter1, first1, second1, all1) => gadgets.Trits.trits_loop.body o
      program1 iter1 first1 second1 all1)
    (iter, first, second, all)

/-- [moulin_mpc::gadgets::{moulin_mpc::gadgets::Trits}::trits]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.Trits.trits
  (self : gadgets.Trits) (program1 : program.Program) :
  Result ((core.result.Result program.Wires error.Abort) × program.Program)
  := do
  let f ← moulin_core.field.Fp.from_i64 7#i64
  let i ← gadgets.CUBES
  let w ← moulin_core.field.Fp.pow f i
  let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul w w
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub w f1
  let scale ← moulin_core.field.Fp.inv f2
  let i1 ← program.Wires.impl.len self.a
  let (first, second, all) ←
    gadgets.Trits.trits_loop { start := 0#usize, «end» := i1 } self.opened
      program1 (alloc.vec.Vec.new moulin_core.field.Fp) (alloc.vec.Vec.new
      moulin_core.field.Fp) true
  let r ← gadgets.formed all
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref first
    let (first1, program2) ← program.Program.store program1 s
    let s1 := alloc.vec.Vec.deref second
    let (second1, program3) ← program.Program.store program2 s1
    let f3 ← program.Factor.stored scale first1
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg scale
    let f5 ← program.Factor.stored f4 second1
    let s2 ←
      lift (Array.to_slice
        (Array.make 2#usize [
          ({ wires := self.a, factor := f3 } : program.Input),
          ({ wires := self.squares, factor := f5 } : program.Input)
          ]))
    let (w1, program4) ← program.Program.lanes program3 s2
    ok (core.result.Result.Ok w1, program4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        program.Wires (core.convert.FromSame error.Abort) residual
    ok (r1, program1)

/-- [moulin_mpc::gadgets::fips_key]:
    Source: 'moulin/mpc/src/gadgets.rs' -/
def _root_.moulin_mpc.gadgets.fips_key
  (program1 : program.Program) (trits : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let i ← moulin_core.fips.LEN_L
  let i1 ← moulin_core.fips.LEN_K
  let count ← i + i1
  let w ← program.Wires.slice trits 0#usize count
  let i2 ← 2#usize * count
  let w1 ← program.Wires.slice trits count i2
  let f ← moulin_core.field.Fp.from_i64 3#i64
  program.Program.combine program1 w moulin_core.field.Fp.ONE w1 f

end moulin_mpc
