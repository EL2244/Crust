-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::fq::Q]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.fq.Q : Std.U32 := 8380417#u32

/-- [aggregate_flat_verify_registered::fq::DEGREE]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.fq.DEGREE : Std.Usize := 9#usize

/-- [aggregate_flat_verify_registered::fq::NONRESIDUE]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.fq.NONRESIDUE : Std.U32 := 2#u32

/-- [aggregate_flat_verify_registered::fq::addq]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.addq (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let s ← a + b
  if s >= fq.Q
  then s - fq.Q
  else ok s

/-- [aggregate_flat_verify_registered::fq::subq]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.subq (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  if a >= b
  then a - b
  else let i ← a + fq.Q
       i - b

/-- [aggregate_flat_verify_registered::fq::mulq]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.mulq (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 a)
  let i1 ← lift (UScalar.cast .U64 b)
  let i2 ← i * i1
  let i3 ← lift (UScalar.cast .U64 fq.Q)
  let i4 ← i2 % i3
  ok (UScalar.cast .U32 i4)

/-- [aggregate_flat_verify_registered::fq::powq]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.powq_loop.body
  (a : Std.U32) (e1 : Std.U64) (r : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U64 × Std.U32) Std.U32)
  := do
  if e1 != 0#u64
  then
    let i ← lift (e1 &&& 1#u64)
    let r1 ← if i = 1#u64
             then fq.mulq r a
             else ok r
    let a1 ← fq.mulq a a
    let e2 ← e1 >>> 1#i32
    ok (cont (a1, e2, r1))
  else ok (done r)

/-- [aggregate_flat_verify_registered::fq::powq]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.powq_loop
  (a : Std.U32) (e1 : Std.U64) (r : Std.U32) : Result Std.U32 := do
  loop
    (fun (a1, e2, r1) => fq.powq_loop.body a1 e2 r1)
    (a, e1, r)

/-- [aggregate_flat_verify_registered::fq::powq]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fq.powq (a : Std.U32) (e1 : Std.U64) : Result Std.U32 := do
  fq.powq_loop a e1 1#u32

/-- [aggregate_flat_verify_registered::fq::{impl core::clone::Clone for aggregate_flat_verify_registered::fq::F}::clone]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreCloneClone.clone (self : fq.F) : Result fq.F := do
  ok self

/-- Trait implementation: [aggregate_flat_verify_registered::fq::{impl core::clone::Clone for aggregate_flat_verify_registered::fq::F}]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreCloneClone : core.clone.Clone fq.F := {
  clone := fq.F.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_flat_verify_registered::fq::{impl core::marker::Copy for aggregate_flat_verify_registered::fq::F}]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreMarkerCopy : core.marker.Copy fq.F := {
  cloneInst := fq.F.Insts.CoreCloneClone
}

/-- [aggregate_flat_verify_registered::fq::{impl core::cmp::PartialEq<aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::eq]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreCmpPartialEqF.eq
  (self : fq.F) (other : fq.F) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 self other

/-- [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Add<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::add]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithAddFF.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (o : fq.F)
  (out : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × fq.F × (Array
    Std.U32 9#usize)) (Array Std.U32 9#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize self t
    let i1 ← Array.index_usize o t
    let i2 ← fq.addq i i1
    let a ← Array.update out t i2
    ok (cont (iter1, self, o, a))

/-- [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Add<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::add]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithAddFF.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (o : fq.F)
  (out : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, self1, o1, out1) => fq.F.Insts.CoreOpsArithAddFF.add_loop.body
      iter1 self1 o1 out1)
    (iter, self, o, out)

/-- [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Add<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::add]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithAddFF.add
  (self : fq.F) (o : fq.F) : Result fq.F := do
  let out := Array.repeat 9#usize 0#u32
  let out1 ←
    fq.F.Insts.CoreOpsArithAddFF.add_loop
      { start := 0#usize, «end» := fq.DEGREE } self o out
  ok out1

/-- Trait implementation: [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Add<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithAddFF : core.ops.arith.Add fq.F fq.F fq.F := {
  add := fq.F.Insts.CoreOpsArithAddFF.add
}

/-- [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Sub<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::sub]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithSubFF.sub_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (o : fq.F)
  (out : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × fq.F × (Array
    Std.U32 9#usize)) (Array Std.U32 9#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize self t
    let i1 ← Array.index_usize o t
    let i2 ← fq.subq i i1
    let a ← Array.update out t i2
    ok (cont (iter1, self, o, a))

/-- [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Sub<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::sub]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithSubFF.sub_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (o : fq.F)
  (out : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, self1, o1, out1) => fq.F.Insts.CoreOpsArithSubFF.sub_loop.body
      iter1 self1 o1 out1)
    (iter, self, o, out)

/-- [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Sub<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::sub]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithSubFF.sub
  (self : fq.F) (o : fq.F) : Result fq.F := do
  let out := Array.repeat 9#usize 0#u32
  let out1 ←
    fq.F.Insts.CoreOpsArithSubFF.sub_loop
      { start := 0#usize, «end» := fq.DEGREE } self o out
  ok out1

/-- Trait implementation: [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Sub<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithSubFF : core.ops.arith.Sub fq.F fq.F fq.F := {
  sub := fq.F.Insts.CoreOpsArithSubFF.sub
}

/-- [aggregate_flat_verify_registered::fq::coordinate]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.coordinate_loop.body
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize) (a : fq.F) 
  (b : fq.F) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × fq.F ×
    Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some u =>
    let y ←
      if u <= t
      then do
           let i ← t - u
           Array.index_usize b i
      else
        do
        let i ← t + fq.DEGREE
        let i1 ← i - u
        let i2 ← Array.index_usize b i1
        fq.NONRESIDUE * i2
    let i ← Array.index_usize a u
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← lift (UScalar.cast .U64 y)
    let i3 ← i1 * i2
    let sum1 ← sum + i3
    ok (cont (iter1, a, b, sum1))

/-- [aggregate_flat_verify_registered::fq::coordinate]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.coordinate_loop
  (iter : core.ops.range.Range Std.Usize) (a : fq.F) (b : fq.F) (t : Std.Usize)
  (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, a1, b1, sum1) => fq.coordinate_loop.body t iter1 a1 b1 sum1)
    (iter, a, b, sum)

/-- [aggregate_flat_verify_registered::fq::coordinate]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.coordinate (a : fq.F) (b : fq.F) (t : Std.Usize) : Result Std.U32 := do
  let sum ←
    fq.coordinate_loop { start := 0#usize, «end» := fq.DEGREE } a b t 0#u64
  let i ← lift (UScalar.cast .U64 fq.Q)
  let i1 ← sum % i
  ok (UScalar.cast .U32 i1)

/-- [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Mul<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::mul]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithMulFF.mul_loop.body
  (self : fq.F) (o : fq.F) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some t =>
    let i ← fq.coordinate self o t
    let a ← Array.update out t i
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Mul<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::mul]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithMulFF.mul_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (o : fq.F)
  (out : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, out1) => fq.F.Insts.CoreOpsArithMulFF.mul_loop.body self o
      iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Mul<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}::mul]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithMulFF.mul
  (self : fq.F) (o : fq.F) : Result fq.F := do
  let out := Array.repeat 9#usize 0#u32
  let out1 ←
    fq.F.Insts.CoreOpsArithMulFF.mul_loop
      { start := 0#usize, «end» := fq.DEGREE } self o out
  ok out1

/-- Trait implementation: [aggregate_flat_verify_registered::fq::{impl core::ops::arith::Mul<aggregate_flat_verify_registered::fq::F, aggregate_flat_verify_registered::fq::F> for aggregate_flat_verify_registered::fq::F}]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fq.F.Insts.CoreOpsArithMulFF : core.ops.arith.Mul fq.F fq.F fq.F := {
  mul := fq.F.Insts.CoreOpsArithMulFF.mul
}

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::ZERO]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.fq.F.ZERO : fq.F := let a := Array.repeat 9#usize 0#u32
                                                                a

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::base]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.base (x : Std.U32) : Result fq.F := do
  let a := Array.repeat 9#usize 0#u32
  let a1 ← Array.update a 0#usize x
  ok a1

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::ONE]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.fq.F.ONE : Result fq.F := fq.F.base 1#u32

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::times_power_of_x]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.F.times_power_of_x_loop.body
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : fq.F)
  (out : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ←
      if t >= k
      then do
           let i1 ← t - k
           Array.index_usize self i1
      else
        do
        let i1 ← t + fq.DEGREE
        let i2 ← i1 - k
        let i3 ← Array.index_usize self i2
        fq.mulq fq.NONRESIDUE i3
    let a ← Array.update out t i
    ok (cont (iter1, self, a))

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::times_power_of_x]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.F.times_power_of_x_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (k : Std.Usize)
  (out : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, self1, out1) => fq.F.times_power_of_x_loop.body k iter1 self1
      out1)
    (iter, self, out)

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::times_power_of_x]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.times_power_of_x (self : fq.F) (k : Std.Usize) : Result fq.F := do
  let out := Array.repeat 9#usize 0#u32
  let out1 ←
    fq.F.times_power_of_x_loop { start := 0#usize, «end» := fq.DEGREE } self k
      out
  ok out1

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::scale]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.F.scale_loop.body
  (x : Std.U32) (iter : core.ops.range.Range Std.Usize) (self : fq.F)
  (out : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize self t
    let i1 ← fq.mulq i x
    let a ← Array.update out t i1
    ok (cont (iter1, self, a))

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::scale]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.F.scale_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (x : Std.U32)
  (out : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, self1, out1) => fq.F.scale_loop.body x iter1 self1 out1)
    (iter, self, out)

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::scale]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.scale (self : fq.F) (x : Std.U32) : Result fq.F := do
  let out := Array.repeat 9#usize 0#u32
  let out1 ←
    fq.F.scale_loop { start := 0#usize, «end» := fq.DEGREE } self x out
  ok out1

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::from_draw::LOW]
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.fq.F.from_draw.LOW : Result Std.U64 := do
  let i ← 1#u64 <<< 23#i32
  i - 1#u64

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::from_draw]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.F.from_draw_loop.body
  (words1 : Array Std.U64 9#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize words1 t
    let i1 ← fq.F.from_draw.LOW
    let i2 ← lift (i &&& i1)
    let i3 ← Array.index_usize words1 t
    let i4 ← i3 >>> 32#i32
    let i5 ← fq.F.from_draw.LOW
    let i6 ← lift (i4 &&& i5)
    let i7 ← 8191#u64 * i6
    let i8 ← i2 + i7
    let i9 ← lift (UScalar.cast .U64 fq.Q)
    let i10 ← i8 % i9
    let i11 ← lift (UScalar.cast .U32 i10)
    let a ← Array.update out t i11
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::from_draw]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.F.from_draw_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Array Std.U64 9#usize)
  (out : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, out1) => fq.F.from_draw_loop.body words1 iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::from_draw]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.from_draw (words1 : Array Std.U64 9#usize) : Result fq.F := do
  let out := Array.repeat 9#usize 0#u32
  let out1 ←
    fq.F.from_draw_loop { start := 0#usize, «end» := fq.DEGREE } words1 out
  ok out1

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::from_words]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.F.from_words_loop.body
  (words1 : Array Std.U64 5#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← t / 2#usize
    let i1 ← Array.index_usize words1 i
    let i2 ← t % 2#usize
    let i3 ← 32#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← 1#u32 <<< 23#i32
    let i7 ← i6 - 1#u32
    let i8 ← lift (i5 &&& i7)
    let i9 ← i8 % fq.Q
    let a ← Array.update out t i9
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::from_words]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.F.from_words_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Array Std.U64 5#usize)
  (out : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, out1) => fq.F.from_words_loop.body words1 iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::fq::{aggregate_flat_verify_registered::fq::F}::from_words]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.F.from_words (words1 : Array Std.U64 5#usize) : Result fq.F := do
  let out := Array.repeat 9#usize 0#u32
  let out1 ←
    fq.F.from_words_loop { start := 0#usize, «end» := fq.DEGREE } words1 out
  ok out1

/-- [aggregate_flat_verify_registered::fq::split]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.split_loop.body
  (half : Std.Usize) (v : fq.F) (iter : core.ops.range.Range Std.Usize)
  (t : Slice fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fq.F)) (Slice
    fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let all ← Slice.index_usize t i
    let f ← Slice.index_usize t i
    let high ← fq.F.Insts.CoreOpsArithMulFF.mul f v
    let f1 ← fq.F.Insts.CoreOpsArithSubFF.sub all high
    let t1 ← Slice.update t i f1
    let i1 ← half + i
    let s ← Slice.update t1 i1 high
    ok (cont (iter1, s))

/-- [aggregate_flat_verify_registered::fq::split]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.split_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice fq.F) (half : Std.Usize)
  (v : fq.F) :
  Result (Slice fq.F)
  := do
  loop
    (fun (iter1, t1) => fq.split_loop.body half v iter1 t1)
    (iter, t)

/-- [aggregate_flat_verify_registered::fq::split]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fq.split
  (t : Slice fq.F) (half : Std.Usize) (v : fq.F) : Result (Slice fq.F) := do
  fq.split_loop { start := 0#usize, «end» := half } t half v

/-- [aggregate_flat_verify_registered::fq::eq_table_scaled]: loop body 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fq.eq_table_scaled_loop.body
  (p : Slice fq.F) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
    let i ← 1#usize <<< k
    let f ← Slice.index_usize p k
    let s1 ← fq.split s i f
    let t1 := deref_mut_back s1
    ok (cont (iter1, t1))

/-- [aggregate_flat_verify_registered::fq::eq_table_scaled]: loop 0:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fq.eq_table_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice fq.F)
  (t : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, t1) => fq.eq_table_scaled_loop.body p iter1 t1)
    (iter, t)

/-- [aggregate_flat_verify_registered::fq::eq_table_scaled]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.eq_table_scaled
  (p : Slice fq.F) (scale : fq.F) : Result (alloc.vec.Vec fq.F) := do
  let i := Slice.len p
  let i1 ← 1#usize <<< i
  let t ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO i1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) t
      0#usize
  let i2 := Slice.len p
  let t1 := index_mut_back scale
  fq.eq_table_scaled_loop { start := 0#usize, «end» := i2 } p t1

/-- [aggregate_flat_verify_registered::fq::eq_table]:
    Source: 'aggregate/flat-verify/src/fq.rs' -/
def _root_.aggregate_flat_verify_registered.fq.eq_table (p : Slice fq.F) : Result (alloc.vec.Vec fq.F) := do
  let f ← fq.F.ONE
  fq.eq_table_scaled p f

end aggregate_flat_verify_registered
