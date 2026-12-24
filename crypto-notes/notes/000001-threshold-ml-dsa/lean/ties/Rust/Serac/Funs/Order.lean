-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.CoreSrcArrayEquality
import Rust.Serac.Funs.CoreSrcOption
import Rust.Serac.Funs.Kits
import Rust.Serac.Funs.Nonces
import Rust.Serac.Funs.Profile
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::order::{impl core::cmp::PartialEq<serac::order::Name> for serac::order::Name}::eq]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Name.Insts.CoreCmpPartialEqName.eq
  (self : order.Name) (other : order.Name) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.batch
      other.batch
  if b
  then ok (self.index = other.index)
  else ok false

/-- [serac::order::entry]: loop body 0:
    Source: 'serac/src/order.rs' -/
@[rust_loop_body]
def _root_.serac.order.entry_loop.body
  (listed : Slice (Array Std.U8 64#usize)) («name» : order.Name)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    3#usize)) (Array Std.U8 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let a ← Slice.index_usize listed b
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a «name».batch
    if b1
    then
      let i ← lift (UScalar.cast .U8 b)
      let i1 ← i + 1#u8
      let i2 ← lift (UScalar.cast .U8 «name».index)
      let i3 ← «name».index >>> 8#i32
      let i4 ← lift (UScalar.cast .U8 i3)
      ok (cont (iter1, Array.make 3#usize [ i1, i2, i4 ]))
    else ok (cont (iter1, out))

/-- [serac::order::entry]: loop 0:
    Source: 'serac/src/order.rs' -/
@[rust_loop]
def _root_.serac.order.entry_loop
  (iter : core.ops.range.Range Std.Usize)
  (listed : Slice (Array Std.U8 64#usize)) (out : Array Std.U8 3#usize)
  («name» : order.Name) :
  Result (Array Std.U8 3#usize)
  := do
  loop
    (fun (iter1, out1) => order.entry_loop.body listed «name» iter1 out1)
    (iter, out)

/-- [serac::order::entry]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.entry
  (listed : Slice (Array Std.U8 64#usize)) (part : Option order.Name) :
  Result (Array Std.U8 3#usize)
  := do
  let out := Array.repeat 3#usize 0#u8
  match part with
  | none => ok out
  | some «name» =>
    let i := Slice.len listed
    order.entry_loop { start := 0#usize, «end» := i } listed out «name»

/-- [serac::order::batches]: loop body 1:
    Source: 'serac/src/order.rs' -/
@[rust_loop_body]
def _root_.serac.order.batches_loop0_loop0.body
  (attempts1 : Slice (alloc.vec.Vec (Option order.Name))) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize attempts1 k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        order.Name)) v i
    match o1 with
    | none => ok (cont (iter1, out))
    | some «name» =>
      let s := alloc.vec.Vec.deref out
      let b ←
        core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize
          core.cmp.PartialEqU8) s «name».batch
      if b
      then ok (cont (iter1, out))
      else
        let out1 ← alloc.vec.Vec.push out «name».batch
        ok (cont (iter1, out1))

/-- [serac::order::batches]: loop 1:
    Source: 'serac/src/order.rs' -/
@[rust_loop]
def _root_.serac.order.batches_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (attempts1 : Slice (alloc.vec.Vec (Option order.Name)))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => order.batches_loop0_loop0.body attempts1 k iter1
      out1)
    (iter, out)

/-- [serac::order::batches]: loop body 0:
    Source: 'serac/src/order.rs' -/
@[rust_loop_body]
def _root_.serac.order.batches_loop0.body
  (attempts1 : Slice (alloc.vec.Vec (Option order.Name)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← Slice.index_usize attempts1 k
    let i := alloc.vec.Vec.len v
    let out1 ←
      order.batches_loop0_loop0 { start := 0#usize, «end» := i } attempts1 out
        k
    ok (cont (iter1, out1))

/-- [serac::order::batches]: loop 0:
    Source: 'serac/src/order.rs' -/
@[rust_loop]
def _root_.serac.order.batches_loop0
  (iter : core.ops.range.Range Std.Usize)
  (attempts1 : Slice (alloc.vec.Vec (Option order.Name)))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => order.batches_loop0.body attempts1 iter1 out1)
    (iter, out)

/-- [serac::order::batches]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.batches
  (attempts1 : Slice (alloc.vec.Vec (Option order.Name))) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let i := Slice.len attempts1
  order.batches_loop0 { start := 0#usize, «end» := i } attempts1
    (alloc.vec.Vec.new (Array Std.U8 64#usize))

/-- [serac::order::put_attempts]: loop body 0:
    Source: 'serac/src/order.rs' -/
@[rust_loop_body]
def _root_.serac.order.put_attempts_loop0.body
  (listed : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) listed b
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [serac::order::put_attempts]: loop 0:
    Source: 'serac/src/order.rs' -/
@[rust_loop]
def _root_.serac.order.put_attempts_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (listed : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => order.put_attempts_loop0.body listed iter1 out1)
    (iter, out)

/-- [serac::order::put_attempts]: loop body 2:
    Source: 'serac/src/order.rs' -/
@[rust_loop_body]
def _root_.serac.order.put_attempts_loop1_loop0.body
  (all : Slice (alloc.vec.Vec (Option order.Name)))
  (listed : alloc.vec.Vec (Array Std.U8 64#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s := alloc.vec.Vec.deref listed
    let v ← Slice.index_usize all k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        order.Name)) v i
    let a ← order.entry s o1
    let s1 ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [serac::order::put_attempts]: loop 2:
    Source: 'serac/src/order.rs' -/
@[rust_loop]
def _root_.serac.order.put_attempts_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (all : Slice (alloc.vec.Vec (Option order.Name)))
  (listed : alloc.vec.Vec (Array Std.U8 64#usize)) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => order.put_attempts_loop1_loop0.body all listed k
      iter1 out1)
    (iter, out)

/-- [serac::order::put_attempts]: loop body 1:
    Source: 'serac/src/order.rs' -/
@[rust_loop_body]
def _root_.serac.order.put_attempts_loop1.body
  (all : Slice (alloc.vec.Vec (Option order.Name)))
  (listed : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← Slice.index_usize all k
    let i := alloc.vec.Vec.len v
    let out1 ←
      order.put_attempts_loop1_loop0 { start := 0#usize, «end» := i } out all
        listed k
    ok (cont (iter1, out1))

/-- [serac::order::put_attempts]: loop 1:
    Source: 'serac/src/order.rs' -/
@[rust_loop]
def _root_.serac.order.put_attempts_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (all : Slice (alloc.vec.Vec (Option order.Name)))
  (listed : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => order.put_attempts_loop1.body all listed iter1 out1)
    (iter, out)

/-- [serac::order::put_attempts]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.put_attempts
  (out : alloc.vec.Vec Std.U8) (turn : Std.Usize)
  (all : Slice (alloc.vec.Vec (Option order.Name))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let listed ← order.batches all
  let i ← lift (UScalar.cast .U8 turn)
  let out1 ← alloc.vec.Vec.push out i
  let i1 := alloc.vec.Vec.len listed
  let i2 ← lift (UScalar.cast .U8 i1)
  let out2 ← alloc.vec.Vec.push out1 i2
  let i3 := alloc.vec.Vec.len listed
  let out3 ←
    order.put_attempts_loop0 { start := 0#usize, «end» := i3 } out2 listed
  let i4 := Slice.len all
  order.put_attempts_loop1 { start := 0#usize, «end» := i4 } out3 all listed

/-- [serac::order::{serac::order::Order}::encode]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Order.encode
  (self : order.Order) : Result (alloc.vec.Vec Std.U8) := do
  let (kind, count) ←
    match self.task with
    | order.Task.Attempts _ all => let i := alloc.vec.Vec.len all
                                   ok (0#u8, i)
    | order.Task.Nonces count1 _ => ok (1#u8, count1)
    | order.Task.Kits count1 => ok (2#u8, count1)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ kind ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a ← lift (core.num.U32.to_le_bytes self.signers)
  let s ← lift (Array.to_slice a)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let i ← lift (UScalar.cast .U16 count)
  let a1 ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a1)
  let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1
  match self.task with
  | order.Task.Attempts turn all =>
    let s2 := alloc.vec.Vec.deref all
    order.put_attempts ret2 turn s2
  | order.Task.Nonces _ o =>
    match o with
    | none => ok ret2
    | some pool1 =>
      let s2 ← lift (Array.to_slice pool1)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret2 s2
  | order.Task.Kits _ => ok ret2

/-- [serac::order::{impl core::clone::Clone for serac::order::Name}::clone]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Name.Insts.CoreCloneClone.clone
  (self : order.Name) : Result order.Name := do
  ok self

/-- Trait implementation: [serac::order::{impl core::clone::Clone for serac::order::Name}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Name.Insts.CoreCloneClone : core.clone.Clone order.Name := {
  clone := order.Name.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [serac::order::{impl core::marker::Copy for serac::order::Name}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Name.Insts.CoreMarkerCopy : core.marker.Copy order.Name := {
  cloneInst := order.Name.Insts.CoreCloneClone
}

/-- Trait implementation: [serac::order::{impl core::marker::StructuralPartialEq for serac::order::Name}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Name.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq order.Name := {
}

/-- Trait implementation: [serac::order::{impl core::cmp::PartialEq<serac::order::Name> for serac::order::Name}]
    Source: 'serac/src/order.rs' -/
@[reducible]
impl_def order.Name.Insts.CoreCmpPartialEqName : core.cmp.PartialEq order.Name
  order.Name := {
  eq := order.Name.Insts.CoreCmpPartialEqName.eq
  ne := core.cmp.PartialEq.ne.trait_default
    order.Name.Insts.CoreCmpPartialEqName
}

/-- [serac::order::{impl core::cmp::Eq for serac::order::Name}::assert_fields_are_eq]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Name.Insts.CoreCmpEq.assert_fields_are_eq
  (self : order.Name) : Result Unit := do
  ok ()

/-- Trait implementation: [serac::order::{impl core::cmp::Eq for serac::order::Name}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Name.Insts.CoreCmpEq : core.cmp.Eq order.Name := {
  partialEqInst := order.Name.Insts.CoreCmpPartialEqName
  assert_fields_are_eq := order.Name.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [serac::order::{impl core::clone::Clone for serac::order::Task}::clone]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Task.Insts.CoreCloneClone.clone
  (self : order.Task) : Result order.Task := do
  match self with
  | order.Task.Attempts __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    let v ←
      alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
        (core.option.Option.Insts.CoreCloneClone
        order.Name.Insts.CoreCloneClone)) __self_1
    ok (order.Task.Attempts i v)
  | order.Task.Nonces __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    let o ←
      core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
        64#usize core.clone.CloneU8) __self_1
    ok (order.Task.Nonces i o)
  | order.Task.Kits __self_0 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    ok (order.Task.Kits i)

/-- Trait implementation: [serac::order::{impl core::clone::Clone for serac::order::Task}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Task.Insts.CoreCloneClone : core.clone.Clone order.Task := {
  clone := order.Task.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [serac::order::{impl core::marker::StructuralPartialEq for serac::order::Task}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Task.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq order.Task := {
}

/-- [serac::order::{impl core::cmp::PartialEq<serac::order::Task> for serac::order::Task}::eq]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Task.Insts.CoreCmpPartialEqTask.eq
  (self : order.Task) (other : order.Task) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | order.Task.Attempts __self_0 __self_1 =>
      match other with
      | order.Task.Attempts __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          alloc.vec.partial_eq.PartialEqVec.eq (core.cmp.PartialEqVec
            (core.option.Option.Insts.CoreCmpPartialEqOption
            order.Name.Insts.CoreCmpPartialEqName)) __self_1 __arg1_1
        else ok false
      | order.Task.Nonces _ _ => fail panic
      | order.Task.Kits _ => fail panic
    | order.Task.Nonces __self_0 __self_1 =>
      match other with
      | order.Task.Attempts _ _ => fail panic
      | order.Task.Nonces __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
            __self_1 __arg1_1
        else ok false
      | order.Task.Kits _ => fail panic
    | order.Task.Kits __self_0 =>
      match other with
      | order.Task.Attempts _ _ => fail panic
      | order.Task.Nonces _ _ => fail panic
      | order.Task.Kits __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [serac::order::{impl core::cmp::PartialEq<serac::order::Task> for serac::order::Task}]
    Source: 'serac/src/order.rs' -/
@[reducible]
impl_def order.Task.Insts.CoreCmpPartialEqTask : core.cmp.PartialEq order.Task
  order.Task := {
  eq := order.Task.Insts.CoreCmpPartialEqTask.eq
  ne := core.cmp.PartialEq.ne.trait_default
    order.Task.Insts.CoreCmpPartialEqTask
}

/-- [serac::order::{impl core::cmp::Eq for serac::order::Task}::assert_fields_are_eq]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Task.Insts.CoreCmpEq.assert_fields_are_eq
  (self : order.Task) : Result Unit := do
  ok ()

/-- Trait implementation: [serac::order::{impl core::cmp::Eq for serac::order::Task}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Task.Insts.CoreCmpEq : core.cmp.Eq order.Task := {
  partialEqInst := order.Task.Insts.CoreCmpPartialEqTask
  assert_fields_are_eq := order.Task.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [serac::order::{impl core::clone::Clone for serac::order::Order}::clone]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Order.Insts.CoreCloneClone.clone
  (self : order.Order) : Result order.Order := do
  let i ← lift (core.clone.impls.CloneU32.clone self.signers)
  let t ← order.Task.Insts.CoreCloneClone.clone self.task
  ok { signers := i, task := t }

/-- Trait implementation: [serac::order::{impl core::clone::Clone for serac::order::Order}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Order.Insts.CoreCloneClone : core.clone.Clone order.Order := {
  clone := order.Order.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [serac::order::{impl core::marker::StructuralPartialEq for serac::order::Order}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Order.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq order.Order := {
}

/-- [serac::order::{impl core::cmp::PartialEq<serac::order::Order> for serac::order::Order}::eq]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Order.Insts.CoreCmpPartialEqOrder.eq
  (self : order.Order) (other : order.Order) : Result Bool := do
  if self.signers = other.signers
  then order.Task.Insts.CoreCmpPartialEqTask.eq self.task other.task
  else ok false

/-- Trait implementation: [serac::order::{impl core::cmp::PartialEq<serac::order::Order> for serac::order::Order}]
    Source: 'serac/src/order.rs' -/
@[reducible]
impl_def order.Order.Insts.CoreCmpPartialEqOrder : core.cmp.PartialEq
  order.Order order.Order := {
  eq := order.Order.Insts.CoreCmpPartialEqOrder.eq
  ne := core.cmp.PartialEq.ne.trait_default
    order.Order.Insts.CoreCmpPartialEqOrder
}

/-- [serac::order::{impl core::cmp::Eq for serac::order::Order}::assert_fields_are_eq]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Order.Insts.CoreCmpEq.assert_fields_are_eq
  (self : order.Order) : Result Unit := do
  ok ()

/-- Trait implementation: [serac::order::{impl core::cmp::Eq for serac::order::Order}]
    Source: 'serac/src/order.rs' -/
@[reducible]
def _root_.serac.order.Order.Insts.CoreCmpEq : core.cmp.Eq order.Order := {
  partialEqInst := order.Order.Insts.CoreCmpPartialEqOrder
  assert_fields_are_eq := order.Order.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [serac::order::digest_of]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.digest_of
  (b : Slice Std.U8) : Result (Option (Array Std.U8 64#usize)) := do
  let out := Array.repeat 64#usize 0#u8
  let i := Slice.len b
  if i != 64#usize
  then ok none
  else
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s b
    let out1 := to_slice_mut_back s1
    ok (some out1)

/-- [serac::order::attempts]: loop body 1:
    Source: 'serac/src/order.rs' -/
@[rust_loop_body]
def _root_.serac.order.attempts_loop0_loop0.body
  (parts : Std.Usize) (b : Slice Std.U8) (listed : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (named : alloc.vec.Vec order.Name)
  (good : Bool) (names : alloc.vec.Vec (Option order.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    order.Name) × Bool × (alloc.vec.Vec (Option order.Name))) ((alloc.vec.Vec
    order.Name) × Bool × (alloc.vec.Vec (Option order.Name))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (named, good, names))
  | some i =>
    let i1 ← 64#usize * listed
    let i2 ← 1#usize + i1
    let i3 ← k * parts
    let i4 ← i3 + i
    let i5 ← 3#usize * i4
    let i6 ← i2 + i5
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i6 }
    let entry ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := 3#usize }
    let i7 ← Slice.index_usize entry 0#usize
    let «at» ← lift (UScalar.cast .Usize i7)
    let i8 ← Slice.index_usize entry 1#usize
    let i9 ← lift (UScalar.cast .Usize i8)
    let i10 ← Slice.index_usize entry 2#usize
    let i11 ← lift (UScalar.cast .Usize i10)
    let i12 ← 256#usize * i11
    let index ← i9 + i12
    let b1 : Bool ←
      if «at» <= listed
      then do
           let i13 ← «at» + i
           ok (i13 > 0#usize)
      else ok false
    if «at» = 0#usize
    then
      let names1 ← alloc.vec.Vec.push names none
      ok (cont (iter1, named, good && b1, names1))
    else
      if «at» > listed
      then
        let names1 ← alloc.vec.Vec.push names none
        ok (cont (iter1, named, good && b1, names1))
      else
        let a := Array.repeat 64#usize 0#u8
        let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a)
        let i13 ← «at» - 1#usize
        let i14 ← 64#usize * i13
        let i15 ← 1#usize + i14
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := i15 }
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s2
            { «end» := 64#usize }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s3
        let s5 := alloc.vec.Vec.deref named
        let a1 := to_slice_mut_back s4
        let b2 ←
          core.slice.Slice.contains order.Name.Insts.CoreCmpPartialEqName s5
            { batch := a1, index }
        let named1 ←
          alloc.vec.Vec.push named ({ batch := a1, index } : order.Name)
        let names1 ←
          alloc.vec.Vec.push names (some ({ batch := a1, index } : order.Name))
        ok (cont (iter1, named1, (good && b1) && (¬ b2), names1))

/-- [serac::order::attempts]: loop 1:
    Source: 'serac/src/order.rs' -/
@[rust_loop]
def _root_.serac.order.attempts_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (parts : Std.Usize)
  (b : Slice Std.U8) (listed : Std.Usize) (named : alloc.vec.Vec order.Name)
  (good : Bool) (k : Std.Usize) (names : alloc.vec.Vec (Option order.Name)) :
  Result ((alloc.vec.Vec order.Name) × Bool × (alloc.vec.Vec (Option
    order.Name)))
  := do
  loop
    (fun (iter1, named1, good1, names1) => order.attempts_loop0_loop0.body
      parts b listed k iter1 named1 good1 names1)
    (iter, named, good, names)

/-- [serac::order::attempts]: loop body 0:
    Source: 'serac/src/order.rs' -/
@[rust_loop_body]
def _root_.serac.order.attempts_loop0.body
  (parts : Std.Usize) (b : Slice Std.U8) (listed : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Option order.Name)))
  (named : alloc.vec.Vec order.Name) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Option order.Name))) × (alloc.vec.Vec order.Name) × Bool)
    ((alloc.vec.Vec (alloc.vec.Vec (Option order.Name))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some k =>
    let (named1, good1, names) ←
      order.attempts_loop0_loop0 { start := 0#usize, «end» := parts } parts b
        listed named good k (alloc.vec.Vec.new (Option order.Name))
    let out1 ← alloc.vec.Vec.push out names
    ok (cont (iter1, out1, named1, good1))

/-- [serac::order::attempts]: loop 0:
    Source: 'serac/src/order.rs' -/
@[rust_loop]
def _root_.serac.order.attempts_loop0
  (iter : core.ops.range.Range Std.Usize) (parts : Std.Usize)
  (b : Slice Std.U8) (listed : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Option order.Name)))
  (named : alloc.vec.Vec order.Name) (good : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Option order.Name))) × Bool)
  := do
  loop
    (fun (iter1, out1, named1, good1) => order.attempts_loop0.body parts b
      listed iter1 out1 named1 good1)
    (iter, out, named, good)

/-- [serac::order::attempts]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.attempts
  (count : Std.Usize) (parts : Std.Usize) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Option
    order.Name))) seed_engine.Abort)
  := do
  let b1 ← core.slice.Slice.is_empty b
  if b1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    if count > profile.MOST_ATTEMPTS
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i := Slice.len b
      let i1 ← Slice.index_usize b 0#usize
      let i2 ← lift (UScalar.cast .Usize i1)
      let i3 ← 64#usize * i2
      let i4 ← 1#usize + i3
      let i5 ← 3#usize * count
      let i6 ← i5 * parts
      let i7 ← i4 + i6
      if i != i7
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let i8 ← Slice.index_usize b 0#usize
        let listed ← lift (UScalar.cast .Usize i8)
        let (out, good) ←
          order.attempts_loop0 { start := 0#usize, «end» := count } parts b
            listed (alloc.vec.Vec.new (alloc.vec.Vec (Option order.Name)))
            (alloc.vec.Vec.new order.Name) true
        if good
        then ok (core.result.Result.Ok out)
        else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::order::{serac::order::Order}::decode]:
    Source: 'serac/src/order.rs' -/
def _root_.serac.order.Order.decode
  (p : profile.Profile) (body : Slice Std.U8) :
  Result (core.result.Result order.Order seed_engine.Abort)
  := do
  let i := Slice.len body
  if i < 7#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← Slice.index_usize body 0#usize
    if i1 > 2#u8
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i2 ← Slice.index_usize body 1#usize
      let i3 ← Slice.index_usize body 2#usize
      let i4 ← Slice.index_usize body 3#usize
      let i5 ← Slice.index_usize body 4#usize
      let signers ←
        lift (core.num.U32.from_le_bytes
          (Array.make 4#usize [ i2, i3, i4, i5 ]))
      let i6 ← Slice.index_usize body 5#usize
      let i7 ← lift (UScalar.cast .Usize i6)
      let i8 ← Slice.index_usize body 6#usize
      let i9 ← lift (UScalar.cast .Usize i8)
      let i10 ← 256#usize * i9
      let count ← i7 + i10
      let rest ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
          { start := 7#usize }
      let i11 ← Slice.index_usize body 0#usize
      if i11 = 2#u8
      then
        let good : Bool ←
          if count > 0#usize
          then
            do
            let i12 ← Slice.index_usize body 0#usize
            let i13 ← lift (UScalar.cast .Usize i12)
            let i14 ←
              Array.index_usize
                (Array.make 3#usize [
                  profile.MOST_ATTEMPTS, nonces.MOST, kits.MOST
                  ]) i13
            if count <= i14
            then
              let v ←
                order.Order.encode { signers, task := (order.Task.Kits count) }
              alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
                core.cmp.PartialEqU8 v body
            else ok false
          else ok false
        if good
        then
          ok (core.result.Result.Ok
            { signers, task := (order.Task.Kits count) })
        else ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let i12 ← Slice.index_usize body 0#usize
        if i12 = 1#u8
        then
          let o ← order.digest_of rest
          let good : Bool ←
            if count > 0#usize
            then
              do
              let i13 ← Slice.index_usize body 0#usize
              let i14 ← lift (UScalar.cast .Usize i13)
              let i15 ←
                Array.index_usize
                  (Array.make 3#usize [
                    profile.MOST_ATTEMPTS, nonces.MOST, kits.MOST
                    ]) i14
              if count <= i15
              then
                let v ←
                  order.Order.encode
                    { signers, task := (order.Task.Nonces count o) }
                alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
                  core.cmp.PartialEqU8 v body
              else ok false
            else ok false
          if good
          then
            ok (core.result.Result.Ok
              { signers, task := (order.Task.Nonces count o) })
          else ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else
          let b ← core.slice.Slice.is_empty rest
          if b
          then ok (core.result.Result.Err seed_engine.Abort.Malformed)
          else
            let i13 ← Slice.index_usize rest 0#usize
            let i14 ← lift (UScalar.cast .Usize i13)
            let i15 ← 1#usize + p.cores.stages
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) rest
                { start := 1#usize }
            let r ← order.attempts count i15 s
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let good : Bool ←
                if count > 0#usize
                then
                  do
                  let i16 ← Slice.index_usize body 0#usize
                  let i17 ← lift (UScalar.cast .Usize i16)
                  let i18 ←
                    Array.index_usize
                      (Array.make 3#usize [
                        profile.MOST_ATTEMPTS, nonces.MOST, kits.MOST
                        ]) i17
                  if count <= i18
                  then
                    let v ←
                      order.Order.encode
                        { signers, task := (order.Task.Attempts i14 val) }
                    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
                      core.cmp.PartialEqU8 v body
                  else ok false
                else ok false
              if good
              then
                ok (core.result.Result.Ok
                  { signers, task := (order.Task.Attempts i14 val) })
              else ok (core.result.Result.Err seed_engine.Abort.Malformed)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                order.Order (core.convert.FromSame seed_engine.Abort) residual

end serac
