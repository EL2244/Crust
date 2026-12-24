-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
import Rust.Std.Extra.SwapRemove
import Rust.Yedoma.Funs.Items
import Rust.Yedoma.Funs.Profile
import Rust.Yedoma.Funs.Rule
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::pool::{impl core::clone::Clone for yedoma::pool::State}::clone]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.State.Insts.CoreCloneClone.clone
  (self : pool.State) : Result pool.State := do
  ok self

/-- Trait implementation: [yedoma::pool::{impl core::clone::Clone for yedoma::pool::State}]
    Source: 'yedoma/src/pool.rs' -/
@[reducible]
def _root_.yedoma.pool.State.Insts.CoreCloneClone : core.clone.Clone pool.State := {
  clone := pool.State.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::pool::{impl core::marker::Copy for yedoma::pool::State}]
    Source: 'yedoma/src/pool.rs' -/
@[reducible]
def _root_.yedoma.pool.State.Insts.CoreMarkerCopy : core.marker.Copy pool.State := {
  cloneInst := pool.State.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::pool::{impl core::marker::StructuralPartialEq for yedoma::pool::State}]
    Source: 'yedoma/src/pool.rs' -/
@[reducible]
def _root_.yedoma.pool.State.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq pool.State := {
}

/-- [yedoma::pool::{impl core::cmp::PartialEq<yedoma::pool::State> for yedoma::pool::State}::eq]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.State.Insts.CoreCmpPartialEqState.eq
  (self : pool.State) (other : pool.State) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | pool.State.Free => ok true
    | pool.State.Locked => ok true
    | pool.State.Bound __self_0 =>
      match other with
      | pool.State.Free => ok true
      | pool.State.Locked => ok true
      | pool.State.Bound __arg1_0 =>
        items.Name.Insts.CoreCmpPartialEqName.eq __self_0 __arg1_0
      | pool.State.Spent => ok true
    | pool.State.Spent => ok true
  else ok false

/-- Trait implementation: [yedoma::pool::{impl core::cmp::PartialEq<yedoma::pool::State> for yedoma::pool::State}]
    Source: 'yedoma/src/pool.rs' -/
@[reducible]
impl_def pool.State.Insts.CoreCmpPartialEqState : core.cmp.PartialEq pool.State
  pool.State := {
  eq := pool.State.Insts.CoreCmpPartialEqState.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pool.State.Insts.CoreCmpPartialEqState
}

/-- [yedoma::pool::{impl core::cmp::Eq for yedoma::pool::State}::assert_fields_are_eq]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.State.Insts.CoreCmpEq.assert_fields_are_eq
  (self : pool.State) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::pool::{impl core::cmp::Eq for yedoma::pool::State}]
    Source: 'yedoma/src/pool.rs' -/
@[reducible]
def _root_.yedoma.pool.State.Insts.CoreCmpEq : core.cmp.Eq pool.State := {
  partialEqInst := pool.State.Insts.CoreCmpPartialEqState
  assert_fields_are_eq := pool.State.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::pool::{impl core::default::Default for yedoma::pool::Pool}::default]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.Insts.CoreDefaultDefault.default : Result pool.Pool := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default (pool.Held items.Part)
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (pool.Held items.Gate)
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default pool.Attempt
  let b ← core.default.DefaultBool.default
  ok { parts := v, gates := v1, attempts := v2, broken := b }

/-- Trait implementation: [yedoma::pool::{impl core::default::Default for yedoma::pool::Pool}]
    Source: 'yedoma/src/pool.rs' -/
@[reducible]
def _root_.yedoma.pool.Pool.Insts.CoreDefaultDefault : core.default.Default pool.Pool := {
  default := pool.Pool.Insts.CoreDefaultDefault.default
}

/-- [yedoma::pool::find]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.find_loop.body
  {T : Type} (list : Slice (pool.Held T)) («name» : items.Name)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let h ← Slice.index_usize list i
    let b ← items.Name.Insts.CoreCmpPartialEqName.eq h.name «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [yedoma::pool::find]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.find_loop
  {T : Type} (iter : core.ops.range.Range Std.Usize)
  (list : Slice (pool.Held T)) («name» : items.Name) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.find_loop.body list «name» iter1 out1)
    (iter, out)

/-- [yedoma::pool::find]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.find
  {T : Type} (list : Slice (pool.Held T)) («name» : items.Name) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len list
  pool.find_loop { start := 0#usize, «end» := i } list «name» none

/-- [yedoma::pool::fits]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.fits («name» : items.Name) (short : Slice Std.U8) : Result Bool := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) «name».batch
      { «end» := 8#usize }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) short { «end» := 8#usize }
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  if b
  then
    let i ← Slice.index_usize short 8#usize
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← Slice.index_usize short 9#usize
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← 256#usize * i3
    let i5 ← i1 + i4
    ok («name».index = i5)
  else ok false

/-- [yedoma::pool::put_short]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.put_short
  (out : alloc.vec.Vec Std.U8) («name» : items.Name) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) «name».batch
      { «end» := 8#usize }
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i ← lift (UScalar.cast .U16 «name».index)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [yedoma::pool::near_bits]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.near_bits (near : items.Near) : Result Std.Usize := do
  let i := alloc.vec.Vec.len near.a
  let i1 := alloc.vec.Vec.len near.b
  let i2 ← i + i1
  let i3 := alloc.vec.Vec.len near.zeta
  let i4 ← i2 + i3
  let i5 ← 10#usize * i4
  let i6 := alloc.vec.Vec.len near.lambda
  let i7 := alloc.vec.Vec.len near.high
  let i8 ← i6 + i7
  let i9 := alloc.vec.Vec.len near.low
  let i10 ← i8 + i9
  let i11 ← 64#usize * i10
  i5 + i11

/-- [yedoma::pool::part_bits]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.part_bits (part : items.Part) : Result Std.Usize := do
  let i := alloc.vec.Vec.len part.y
  let i1 := alloc.vec.Vec.len part.summands
  let i2 ← 1#usize + i1
  let i3 ← i * i2
  let i4 := alloc.vec.Vec.len part.own
  let i5 ← i3 + i4
  let i6 ← 23#usize * i5
  let i7 ← pool.near_bits part.near
  i6 + i7

/-- [yedoma::pool::low_bits]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.low_bits_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some s =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v s
    let i := alloc.vec.Vec.len v1
    let i1 ← 64#usize * i
    let bits1 ← bits + i1
    ok (cont (iter1, bits1))

/-- [yedoma::pool::low_bits]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.low_bits_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.low_bits_loop.body v iter1 bits1)
    (iter, bits)

/-- [yedoma::pool::low_bits]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.low_bits (low : items.Low) : Result Std.Usize := do
  let bits ← pool.near_bits low.near
  let i := alloc.vec.Vec.len low.w1
  pool.low_bits_loop { start := 0#usize, «end» := i } low.w1 bits

/-- [yedoma::pool::{yedoma::pool::Pool}::bytes]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.bytes_loop0.body
  (v : alloc.vec.Vec (pool.Held items.Part))
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) v i
    let i1 ← pool.part_bits h.item
    let bits1 ← bits + i1
    ok (cont (iter1, bits1))

/-- [yedoma::pool::{yedoma::pool::Pool}::bytes]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.bytes_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (pool.Held items.Part)) (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.Pool.bytes_loop0.body v iter1 bits1)
    (iter, bits)

/-- [yedoma::pool::{yedoma::pool::Pool}::bytes]: loop body 1:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.bytes_loop1.body
  (v : alloc.vec.Vec (pool.Held items.Gate))
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Gate)) v i
    let i1 := alloc.vec.Vec.len h.item.m
    let i2 ← 23#usize * i1
    let bits1 ← bits + i2
    ok (cont (iter1, bits1))

/-- [yedoma::pool::{yedoma::pool::Pool}::bytes]: loop 1:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.bytes_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (pool.Held items.Gate)) (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.Pool.bytes_loop1.body v iter1 bits1)
    (iter, bits)

/-- [yedoma::pool::{yedoma::pool::Pool}::bytes]: loop body 2:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.bytes_loop2.body
  (v : alloc.vec.Vec pool.Attempt) (iter : core.ops.range.Range Std.Usize)
  (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        v i
    let i1 ← pool.part_bits a.fresh
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        v i
    let i2 ← pool.low_bits a1.low
    let i3 ← i1 + i2
    let bits1 ← bits + i3
    ok (cont (iter1, bits1))

/-- [yedoma::pool::{yedoma::pool::Pool}::bytes]: loop 2:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.bytes_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Attempt)
  (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => pool.Pool.bytes_loop2.body v iter1 bits1)
    (iter, bits)

/-- [yedoma::pool::{yedoma::pool::Pool}::bytes]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.bytes (self : pool.Pool) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.parts
  let bits ←
    pool.Pool.bytes_loop0 { start := 0#usize, «end» := i } self.parts 0#usize
  let i1 := alloc.vec.Vec.len self.gates
  let bits1 ←
    pool.Pool.bytes_loop1 { start := 0#usize, «end» := i1 } self.gates bits
  let i2 := alloc.vec.Vec.len self.attempts
  let bits2 ←
    pool.Pool.bytes_loop2 { start := 0#usize, «end» := i2 } self.attempts bits1
  bits2 / 8#usize

/-- [yedoma::pool::{yedoma::pool::Pool}::first_attempt]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.first_attempt_loop.body
  (v : alloc.vec.Vec pool.Attempt) (short : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b := core.option.Option.is_none out
    if b
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pool.Attempt) v i
      let b1 ← pool.fits a.name short
      if b1
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [yedoma::pool::{yedoma::pool::Pool}::first_attempt]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.first_attempt_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Attempt)
  (short : Slice Std.U8) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.Pool.first_attempt_loop.body v short iter1 out1)
    (iter, out)

/-- [yedoma::pool::{yedoma::pool::Pool}::first_attempt]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.first_attempt
  (self : pool.Pool) (short : Slice Std.U8) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self.attempts
  pool.Pool.first_attempt_loop { start := 0#usize, «end» := i } self.attempts
    short none

/-- [yedoma::pool::{yedoma::pool::Pool}::first_gate]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.first_gate_loop.body
  (v : alloc.vec.Vec (pool.Held items.Gate)) (short : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b := core.option.Option.is_none out
    if b
    then
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
          items.Gate)) v i
      let b1 ← pool.fits h.name short
      if b1
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [yedoma::pool::{yedoma::pool::Pool}::first_gate]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.first_gate_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (pool.Held items.Gate)) (short : Slice Std.U8)
  (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.Pool.first_gate_loop.body v short iter1 out1)
    (iter, out)

/-- [yedoma::pool::{yedoma::pool::Pool}::first_gate]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.first_gate
  (self : pool.Pool) (short : Slice Std.U8) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self.gates
  pool.Pool.first_gate_loop { start := 0#usize, «end» := i } self.gates short
    none

/-- [yedoma::pool::{yedoma::pool::Pool}::knows]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.knows_loop0.body
  (v : alloc.vec.Vec (pool.Held items.Part)) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) v i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 h.name.batch
        batch1
    ok (cont (iter1, out || b))

/-- [yedoma::pool::{yedoma::pool::Pool}::knows]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.knows_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (pool.Held items.Part)) (batch1 : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Pool.knows_loop0.body v batch1 iter1 out1)
    (iter, out)

/-- [yedoma::pool::{yedoma::pool::Pool}::knows]: loop body 1:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.knows_loop1.body
  (v : alloc.vec.Vec (pool.Held items.Gate)) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Gate)) v i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 h.name.batch
        batch1
    ok (cont (iter1, out || b))

/-- [yedoma::pool::{yedoma::pool::Pool}::knows]: loop 1:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.knows_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (pool.Held items.Gate)) (batch1 : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Pool.knows_loop1.body v batch1 iter1 out1)
    (iter, out)

/-- [yedoma::pool::{yedoma::pool::Pool}::knows]: loop body 2:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.knows_loop2.body
  (v : alloc.vec.Vec pool.Attempt) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        v i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a.name.batch
        batch1
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        v i
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1.kept.batch
        batch1
    ok (cont (iter1, out || (b || b1)))

/-- [yedoma::pool::{yedoma::pool::Pool}::knows]: loop 2:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.knows_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Attempt)
  (batch1 : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => pool.Pool.knows_loop2.body v batch1 iter1 out1)
    (iter, out)

/-- [yedoma::pool::{yedoma::pool::Pool}::knows]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.knows
  (self : pool.Pool) (batch1 : Array Std.U8 64#usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.parts
  let out ←
    pool.Pool.knows_loop0 { start := 0#usize, «end» := i } self.parts batch1
      false
  let i1 := alloc.vec.Vec.len self.gates
  let out1 ←
    pool.Pool.knows_loop1 { start := 0#usize, «end» := i1 } self.gates batch1
      out
  let i2 := alloc.vec.Vec.len self.attempts
  pool.Pool.knows_loop2 { start := 0#usize, «end» := i2 } self.attempts batch1
    out1

/-- [yedoma::pool::{yedoma::pool::Pool}::attempt]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.attempt_loop.body
  (v : alloc.vec.Vec pool.Attempt) («name» : items.Name)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        v i
    let b ← items.Name.Insts.CoreCmpPartialEqName.eq a.name «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [yedoma::pool::{yedoma::pool::Pool}::attempt]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.attempt_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pool.Attempt)
  («name» : items.Name) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => pool.Pool.attempt_loop.body v «name» iter1 out1)
    (iter, out)

/-- [yedoma::pool::{yedoma::pool::Pool}::attempt]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.attempt
  (self : pool.Pool) («name» : items.Name) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self.attempts
  pool.Pool.attempt_loop { start := 0#usize, «end» := i } self.attempts «name»
    none

/-- [yedoma::pool::{yedoma::pool::Pool}::unbind]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.unbind_loop.body
  (attempt : items.Name) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (pool.Held items.Part)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (pool.Held items.Part))) (alloc.vec.Vec (pool.Held items.Part)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) v i
    let b ←
      pool.State.Insts.CoreCmpPartialEqState.eq h.state (pool.State.Bound
        attempt)
    if b
    then
      let (h1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (pool.Held items.Part)) v i
      let v1 := index_mut_back { h1 with state := pool.State.Free }
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [yedoma::pool::{yedoma::pool::Pool}::unbind]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.unbind_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (pool.Held items.Part)) (attempt : items.Name) :
  Result (alloc.vec.Vec (pool.Held items.Part))
  := do
  loop
    (fun (iter1, v1) => pool.Pool.unbind_loop.body attempt iter1 v1)
    (iter, v)

/-- [yedoma::pool::{yedoma::pool::Pool}::unbind]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.unbind
  (self : pool.Pool) (attempt : items.Name) : Result pool.Pool := do
  let i := alloc.vec.Vec.len self.parts
  let v ←
    pool.Pool.unbind_loop { start := 0#usize, «end» := i } self.parts attempt
  ok { self with parts := v }

/-- [yedoma::pool::{yedoma::pool::Pool}::close]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.close
  (self : pool.Pool) («at» : Std.Usize) : Result pool.Pool := do
  let (gone, v) ← alloc.vec.Vec.swap_remove Global self.attempts «at»
  pool.Pool.unbind
    { self with attempts := v, broken := (self.broken || gone.started) }
    gone.name

/-- [yedoma::pool::{yedoma::pool::Pool}::close_named]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.close_named
  (self : pool.Pool) («name» : items.Name) : Result pool.Pool := do
  let o ← pool.Pool.attempt self «name»
  match o with
  | none => ok self
  | some «at» => pool.Pool.close self «at»

/-- [yedoma::pool::{yedoma::pool::Pool}::close_holder]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.close_holder
  (self : pool.Pool) (state : pool.State) : Result pool.Pool := do
  let b ← pool.State.Insts.CoreCmpPartialEqState.eq state pool.State.Spent
  match state with
  | pool.State.Free => ok { self with broken := (self.broken || b) }
  | pool.State.Locked => ok { self with broken := (self.broken || b) }
  | pool.State.Bound «name» =>
    pool.Pool.close_named { self with broken := (self.broken || b) } «name»
  | pool.State.Spent => ok { self with broken := (self.broken || b) }

/-- [yedoma::pool::{yedoma::pool::Pool}::close_started]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.close_started_loop.body
  (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec (pool.Held
    items.Part)) × (alloc.vec.Vec (pool.Held items.Gate)) × (alloc.vec.Vec
    pool.Attempt) × Bool))
  := do
  let i := alloc.vec.Vec.len self.attempts
  if «at» < i
  then
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        self.attempts «at»
    if a.started
    then let self1 ← pool.Pool.close self «at»
         ok (cont (self1, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self.parts, self.gates, self.attempts, self.broken))

/-- [yedoma::pool::{yedoma::pool::Pool}::close_started]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.close_started_loop
  (self : pool.Pool) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (pool.Held items.Part)) × (alloc.vec.Vec (pool.Held
    items.Gate)) × (alloc.vec.Vec pool.Attempt) × Bool)
  := do
  loop
    (fun (self1, at1) => pool.Pool.close_started_loop.body self1 at1)
    (self, «at»)

/-- [yedoma::pool::{yedoma::pool::Pool}::close_started]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.close_started (self : pool.Pool) : Result pool.Pool := do
  let (v, v1, v2, b) ← pool.Pool.close_started_loop self 0#usize
  ok { parts := v, gates := v1, attempts := v2, broken := b }

/-- [yedoma::pool::{yedoma::pool::Pool}::erase_spent_parts]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.erase_spent_parts_loop.body
  (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec (pool.Held
    items.Part)) × (alloc.vec.Vec (pool.Held items.Gate)) × (alloc.vec.Vec
    pool.Attempt) × Bool))
  := do
  let i := alloc.vec.Vec.len self.parts
  if «at» < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) self.parts «at»
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq h.state pool.State.Spent
    if b
    then
      let (_, v) ← alloc.vec.Vec.swap_remove Global self.parts «at»
      ok (cont ({ self with parts := v }, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self.parts, self.gates, self.attempts, self.broken))

/-- [yedoma::pool::{yedoma::pool::Pool}::erase_spent_parts]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.erase_spent_parts_loop
  (self : pool.Pool) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (pool.Held items.Part)) × (alloc.vec.Vec (pool.Held
    items.Gate)) × (alloc.vec.Vec pool.Attempt) × Bool)
  := do
  loop
    (fun (self1, at1) => pool.Pool.erase_spent_parts_loop.body self1 at1)
    (self, «at»)

/-- [yedoma::pool::{yedoma::pool::Pool}::erase_spent_parts]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.erase_spent_parts (self : pool.Pool) : Result pool.Pool := do
  let (v, v1, v2, b) ← pool.Pool.erase_spent_parts_loop self 0#usize
  ok { parts := v, gates := v1, attempts := v2, broken := b }

/-- [yedoma::pool::{yedoma::pool::Pool}::erase_spent_gates]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.erase_spent_gates_loop.body
  (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec (pool.Held
    items.Part)) × (alloc.vec.Vec (pool.Held items.Gate)) × (alloc.vec.Vec
    pool.Attempt) × Bool))
  := do
  let i := alloc.vec.Vec.len self.gates
  if «at» < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Gate)) self.gates «at»
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq h.state pool.State.Spent
    if b
    then
      let (_, v) ← alloc.vec.Vec.swap_remove Global self.gates «at»
      ok (cont ({ self with gates := v }, «at»))
    else
      let (h1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (pool.Held items.Gate)) self.gates «at»
      let at1 ← «at» + 1#usize
      let v := index_mut_back { h1 with state := pool.State.Free }
      ok (cont ({ self with gates := v }, at1))
  else ok (done (self.parts, self.gates, self.attempts, self.broken))

/-- [yedoma::pool::{yedoma::pool::Pool}::erase_spent_gates]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.erase_spent_gates_loop
  (self : pool.Pool) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (pool.Held items.Part)) × (alloc.vec.Vec (pool.Held
    items.Gate)) × (alloc.vec.Vec pool.Attempt) × Bool)
  := do
  loop
    (fun (self1, at1) => pool.Pool.erase_spent_gates_loop.body self1 at1)
    (self, «at»)

/-- [yedoma::pool::{yedoma::pool::Pool}::erase_spent_gates]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.erase_spent_gates (self : pool.Pool) : Result pool.Pool := do
  let (v, v1, v2, b) ← pool.Pool.erase_spent_gates_loop self 0#usize
  ok { parts := v, gates := v1, attempts := v2, broken := b }

/-- [yedoma::pool::{yedoma::pool::Pool}::close_run]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.close_run (self : pool.Pool) : Result pool.Pool := do
  let self1 ← pool.Pool.close_started self
  let self2 ← pool.Pool.erase_spent_parts self1
  let self3 ← pool.Pool.erase_spent_gates self2
  ok { self3 with broken := false }

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_parts]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.drop_parts_loop.body
  (short : Slice Std.U8) (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec (pool.Held
    items.Part)) × (alloc.vec.Vec (pool.Held items.Gate)) × (alloc.vec.Vec
    pool.Attempt) × Bool))
  := do
  let i := alloc.vec.Vec.len self.parts
  if «at» < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) self.parts «at»
    let b ← pool.fits h.name short
    if b
    then
      let (gone, v) ← alloc.vec.Vec.swap_remove Global self.parts «at»
      let self1 ← pool.Pool.close_holder { self with parts := v } gone.state
      ok (cont (self1, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self.parts, self.gates, self.attempts, self.broken))

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_parts]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.drop_parts_loop
  (self : pool.Pool) (short : Slice Std.U8) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (pool.Held items.Part)) × (alloc.vec.Vec (pool.Held
    items.Gate)) × (alloc.vec.Vec pool.Attempt) × Bool)
  := do
  loop
    (fun (self1, at1) => pool.Pool.drop_parts_loop.body short self1 at1)
    (self, «at»)

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_parts]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.drop_parts
  (self : pool.Pool) (short : Slice Std.U8) : Result pool.Pool := do
  let (v, v1, v2, b) ← pool.Pool.drop_parts_loop self short 0#usize
  ok { parts := v, gates := v1, attempts := v2, broken := b }

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_gates]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.drop_gates_loop.body
  (short : Slice Std.U8) (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec (pool.Held
    items.Part)) × (alloc.vec.Vec (pool.Held items.Gate)) × (alloc.vec.Vec
    pool.Attempt) × Bool))
  := do
  let i := alloc.vec.Vec.len self.gates
  if «at» < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Gate)) self.gates «at»
    let b ← pool.fits h.name short
    if b
    then
      let (gone, v) ← alloc.vec.Vec.swap_remove Global self.gates «at»
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          pool.State.Insts.CoreCmpPartialEqState gone.state pool.State.Free
      ok (cont ({ self with gates := v, broken := (self.broken || b1) }, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self.parts, self.gates, self.attempts, self.broken))

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_gates]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.drop_gates_loop
  (self : pool.Pool) (short : Slice Std.U8) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (pool.Held items.Part)) × (alloc.vec.Vec (pool.Held
    items.Gate)) × (alloc.vec.Vec pool.Attempt) × Bool)
  := do
  loop
    (fun (self1, at1) => pool.Pool.drop_gates_loop.body short self1 at1)
    (self, «at»)

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_gates]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.drop_gates
  (self : pool.Pool) (short : Slice Std.U8) : Result pool.Pool := do
  let (v, v1, v2, b) ← pool.Pool.drop_gates_loop self short 0#usize
  ok { parts := v, gates := v1, attempts := v2, broken := b }

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_attempts]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.drop_attempts_loop.body
  (short : Slice Std.U8) (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec (pool.Held
    items.Part)) × (alloc.vec.Vec (pool.Held items.Gate)) × (alloc.vec.Vec
    pool.Attempt) × Bool))
  := do
  let i := alloc.vec.Vec.len self.attempts
  if «at» < i
  then
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pool.Attempt)
        self.attempts «at»
    let b ← pool.fits a.name short
    if b
    then let self1 ← pool.Pool.close self «at»
         ok (cont (self1, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (self, at1))
  else ok (done (self.parts, self.gates, self.attempts, self.broken))

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_attempts]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.drop_attempts_loop
  (self : pool.Pool) (short : Slice Std.U8) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (pool.Held items.Part)) × (alloc.vec.Vec (pool.Held
    items.Gate)) × (alloc.vec.Vec pool.Attempt) × Bool)
  := do
  loop
    (fun (self1, at1) => pool.Pool.drop_attempts_loop.body short self1 at1)
    (self, «at»)

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_attempts]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.drop_attempts
  (self : pool.Pool) (short : Slice Std.U8) : Result pool.Pool := do
  let (v, v1, v2, b) ← pool.Pool.drop_attempts_loop self short 0#usize
  ok { parts := v, gates := v1, attempts := v2, broken := b }

/-- [yedoma::pool::{yedoma::pool::Pool}::drop_named]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.drop_named
  (self : pool.Pool) (short : Slice Std.U8) : Result pool.Pool := do
  let self1 ← pool.Pool.drop_parts self short
  let self2 ← pool.Pool.drop_gates self1 short
  pool.Pool.drop_attempts self2 short

/-- [yedoma::pool::{yedoma::pool::Pool}::serves]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.serves
  (self : pool.Pool) (limits : rule.Limits) («at» : Std.Usize)
  (kind : profile.Kind) (preparers : Std.U32) (online : Std.U32) :
  Result Bool
  := do
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
      items.Part)) self.parts «at»
  let h1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
      items.Part)) self.parts «at»
  let b : Bool ←
    match h1.state with
    | pool.State.Free => ok false
    | pool.State.Locked => ok true
    | pool.State.Bound _ => ok false
    | pool.State.Spent => ok true
  let h2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
      items.Part)) self.parts «at»
  let b1 ← profile.Kind.Insts.CoreCmpPartialEqKind.eq h2.item.kind kind
  let i ← rule.SETS
  let b2 ← rule.Limits.holds limits i
  ok ((b1 && (((h.item.origin.preparers = preparers) && (h.item.origin.online =
    online)) || (¬ b2))) && (¬ b))

/-- [yedoma::pool::{yedoma::pool::Pool}::admits]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.admits_loop.body
  (self : pool.Pool) (limits : rule.Limits) (order : items.Order)
  (preparers : Std.U32) (carried : alloc.vec.Vec (items.Name × profile.Kind))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Bool) ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some k =>
    let s := alloc.vec.Vec.deref self.parts
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (items.Name ×
        profile.Kind)) carried k
    let o1 ← pool.find s n
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some i =>
      let (_, k1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (items.Name
          × profile.Kind)) carried k
      let b ← pool.Pool.serves self limits i k1 preparers order.online
      let out1 ← alloc.vec.Vec.push out i
      ok (cont (iter1, out1, good && b))

/-- [yedoma::pool::{yedoma::pool::Pool}::admits]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.admits_loop
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (limits : rule.Limits) (order : items.Order) (preparers : Std.U32)
  (carried : alloc.vec.Vec (items.Name × profile.Kind))
  (out : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => pool.Pool.admits_loop.body self limits order
      preparers carried iter1 out1 good1)
    (iter, out, good)

/-- [yedoma::pool::{yedoma::pool::Pool}::admits]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.admits
  (self : pool.Pool) (limits : rule.Limits) (order : items.Order)
  (preparers : Std.U32) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) seed_engine.Abort)
  := do
  let carried ← items.Order.carried order
  let i := alloc.vec.Vec.len carried
  let (out, good) ←
    pool.Pool.admits_loop { start := 0#usize, «end» := i } self limits order
      preparers carried (alloc.vec.Vec.new Std.Usize) true
  if good
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err seed_engine.Abort.Used)

/-- [yedoma::pool::{yedoma::pool::Pool}::lock]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.lock_loop.body
  (limits : rule.Limits) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Pool) pool.Pool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← rule.LOCK
    let b ← rule.Limits.holds limits i1
    if b
    then
      let i2 ← Slice.index_usize places i
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
          items.Part)) self.parts i2
      let self1 ← pool.Pool.close_holder self h.state
      let i3 ← Slice.index_usize places i
      let (h1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (pool.Held items.Part)) self1.parts i3
      let v := index_mut_back { h1 with state := pool.State.Locked }
      ok (cont (iter1, { self1 with parts := v }))
    else ok (cont (iter1, self))

/-- [yedoma::pool::{yedoma::pool::Pool}::lock]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.lock_loop
  (iter : core.ops.range.Range Std.Usize) (self : pool.Pool)
  (limits : rule.Limits) (places : Slice Std.Usize) :
  Result pool.Pool
  := do
  loop
    (fun (iter1, self1) => pool.Pool.lock_loop.body limits places iter1 self1)
    (iter, self)

/-- [yedoma::pool::{yedoma::pool::Pool}::lock]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.lock
  (self : pool.Pool) (limits : rule.Limits) (places : Slice Std.Usize) :
  Result pool.Pool
  := do
  let i := Slice.len places
  pool.Pool.lock_loop { start := 0#usize, «end» := i } self limits places

/-- [yedoma::pool::{yedoma::pool::Pool}::fail]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.fail_loop.body
  (limits : rule.Limits) (self : pool.Pool) («at» : Std.Usize) :
  Result (ControlFlow (pool.Pool × Std.Usize) ((alloc.vec.Vec (pool.Held
    items.Part)) × (alloc.vec.Vec (pool.Held items.Gate)) × (alloc.vec.Vec
    pool.Attempt) × Bool))
  := do
  let i := alloc.vec.Vec.len self.parts
  if «at» < i
  then
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) self.parts «at»
    let b ←
      core.cmp.PartialEq.ne.trait_default
        pool.State.Insts.CoreCmpPartialEqState h.state pool.State.Locked
    if b
    then let at1 ← «at» + 1#usize
         ok (cont (self, at1))
    else
      let i1 ← rule.DROP_AT_FAIL
      let b1 ← rule.Limits.holds limits i1
      if b1
      then
        let (_, v) ← alloc.vec.Vec.swap_remove Global self.parts «at»
        ok (cont ({ self with parts := v }, «at»))
      else
        let (h1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (pool.Held items.Part)) self.parts «at»
        let v := index_mut_back { h1 with state := pool.State.Free }
        ok (cont ({ self with parts := v }, «at»))
  else ok (done (self.parts, self.gates, self.attempts, self.broken))

/-- [yedoma::pool::{yedoma::pool::Pool}::fail]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.fail_loop
  (self : pool.Pool) (limits : rule.Limits) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (pool.Held items.Part)) × (alloc.vec.Vec (pool.Held
    items.Gate)) × (alloc.vec.Vec pool.Attempt) × Bool)
  := do
  loop
    (fun (self1, at1) => pool.Pool.fail_loop.body limits self1 at1)
    (self, «at»)

/-- [yedoma::pool::{yedoma::pool::Pool}::fail]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.fail
  (self : pool.Pool) (limits : rule.Limits) : Result pool.Pool := do
  let (v, v1, v2, b) ← pool.Pool.fail_loop self limits 0#usize
  ok { parts := v, gates := v1, attempts := v2, broken := b }

/-- [yedoma::pool::{yedoma::pool::Pool}::hold_gates]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.hold_gates_loop.body
  (batch1 : Array Std.U8 64#usize) (first : Std.Usize)
  (list : alloc.vec.Vec items.Gate) (self : pool.Pool) :
  Result (ControlFlow ((alloc.vec.Vec items.Gate) × pool.Pool) pool.Pool)
  := do
  let (o, list1) ← alloc.vec.Vec.pop Global list
  match o with
  | none => ok (done self)
  | some item =>
    let i := alloc.vec.Vec.len list1
    let i1 ← first + i
    let v ←
      alloc.vec.Vec.push self.gates
        ({
           «name» := { batch := batch1, index := i1 },
           item,
           state := pool.State.Free
         } : pool.Held items.Gate)
    ok (cont (list1, { self with gates := v }))

/-- [yedoma::pool::{yedoma::pool::Pool}::hold_gates]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.hold_gates_loop
  (list : alloc.vec.Vec items.Gate) (self : pool.Pool)
  (batch1 : Array Std.U8 64#usize) (first : Std.Usize) :
  Result pool.Pool
  := do
  loop
    (fun (list1, self1) => pool.Pool.hold_gates_loop.body batch1 first list1
      self1)
    (list, self)

/-- [yedoma::pool::{yedoma::pool::Pool}::hold_gates]:
    Source: 'yedoma/src/pool.rs' -/
@[reducible]
def _root_.yedoma.pool.Pool.hold_gates
  (self : pool.Pool) (batch1 : Array Std.U8 64#usize) (first : Std.Usize)
  (list : alloc.vec.Vec items.Gate) :
  Result pool.Pool
  := do
  pool.Pool.hold_gates_loop list self batch1 first

/-- [yedoma::pool::{yedoma::pool::Pool}::hold_part]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.hold_part
  (self : pool.Pool) («name» : items.Name) (part : Option items.Part) :
  Result pool.Pool
  := do
  match part with
  | none => ok self
  | some item =>
    let v ←
      alloc.vec.Vec.push self.parts
        ({ «name», item, state := pool.State.Locked } : pool.Held items.Part)
    ok { self with parts := v }

/-- [yedoma::pool::{yedoma::pool::Pool}::hold_parts]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.hold_parts_loop.body
  (batch1 : Array Std.U8 64#usize) (first : Std.Usize)
  (list : alloc.vec.Vec (Option items.Part)) (self : pool.Pool) :
  Result (ControlFlow ((alloc.vec.Vec (Option items.Part)) × pool.Pool)
    pool.Pool)
  := do
  let (o, list1) ← alloc.vec.Vec.pop Global list
  match o with
  | none => ok (done self)
  | some part =>
    let i := alloc.vec.Vec.len list1
    let i1 ← first + i
    let self1 ← pool.Pool.hold_part self { batch := batch1, index := i1 } part
    ok (cont (list1, self1))

/-- [yedoma::pool::{yedoma::pool::Pool}::hold_parts]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.hold_parts_loop
  (list : alloc.vec.Vec (Option items.Part)) (self : pool.Pool)
  (batch1 : Array Std.U8 64#usize) (first : Std.Usize) :
  Result pool.Pool
  := do
  loop
    (fun (list1, self1) => pool.Pool.hold_parts_loop.body batch1 first list1
      self1)
    (list, self)

/-- [yedoma::pool::{yedoma::pool::Pool}::hold_parts]:
    Source: 'yedoma/src/pool.rs' -/
@[reducible]
def _root_.yedoma.pool.Pool.hold_parts
  (self : pool.Pool) (batch1 : Array Std.U8 64#usize) (first : Std.Usize)
  (list : alloc.vec.Vec (Option items.Part)) :
  Result pool.Pool
  := do
  pool.Pool.hold_parts_loop list self batch1 first

/-- [yedoma::pool::{yedoma::pool::Pool}::take]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.take
  (self : pool.Pool) («name» : items.Name) :
  Result ((Option (pool.Held items.Part)) × pool.Pool)
  := do
  let s := alloc.vec.Vec.deref self.parts
  let o ← pool.find s «name»
  match o with
  | none => ok (none, self)
  | some i =>
    let (h, v) ← alloc.vec.Vec.swap_remove Global self.parts i
    ok (some h, { self with parts := v })

/-- [yedoma::pool::{yedoma::pool::Pool}::locked]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.locked
  (self : pool.Pool) (limits : rule.Limits) («name» : items.Name) :
  Result (Option Std.Usize)
  := do
  let s := alloc.vec.Vec.deref self.parts
  let o ← pool.find s «name»
  match o with
  | none => ok none
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) self.parts i
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq h.state pool.State.Locked
    if b
    then ok o
    else
      let i1 ← rule.LOCK
      let b1 ← rule.Limits.holds limits i1
      if b1
      then ok none
      else ok o

/-- [yedoma::pool::{yedoma::pool::Pool}::bind]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.bind
  (self : pool.Pool) (limits : rule.Limits) («name» : items.Name)
  (kept : items.Name) (fresh : items.Name) (low : Option items.Low) :
  Result pool.Pool
  := do
  let (fresh1, self1) ← pool.Pool.take self fresh
  let o ← pool.Pool.locked self1 limits kept
  match low with
  | none => ok self1
  | some low1 =>
    match fresh1 with
    | none => ok self1
    | some fresh2 =>
      match o with
      | none => ok self1
      | some i =>
        let (h, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (pool.Held items.Part)) self1.parts i
        let v ←
          alloc.vec.Vec.push self1.attempts
            ({
               «name»,
               low := low1,
               kept,
               fresh := fresh2.item,
               started := false
             } : pool.Attempt)
        let v1 := index_mut_back { h with state := (pool.State.Bound «name») }
        ok { self1 with parts := v1, attempts := v }

/-- [yedoma::pool::{yedoma::pool::Pool}::free_locked]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.free_locked_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (pool.Held items.Part)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (pool.Held items.Part))) (alloc.vec.Vec (pool.Held items.Part)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (pool.Held
        items.Part)) v i
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq h.state pool.State.Locked
    if b
    then
      let (h1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (pool.Held items.Part)) v i
      let v1 := index_mut_back { h1 with state := pool.State.Free }
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [yedoma::pool::{yedoma::pool::Pool}::free_locked]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.free_locked_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (pool.Held items.Part)) :
  Result (alloc.vec.Vec (pool.Held items.Part))
  := do
  loop
    (fun (iter1, v1) => pool.Pool.free_locked_loop.body iter1 v1)
    (iter, v)

/-- [yedoma::pool::{yedoma::pool::Pool}::free_locked]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.free_locked (self : pool.Pool) : Result pool.Pool := do
  let i := alloc.vec.Vec.len self.parts
  let v ←
    pool.Pool.free_locked_loop { start := 0#usize, «end» := i } self.parts
  ok { self with parts := v }

/-- [yedoma::pool::{yedoma::pool::Pool}::pass]: loop body 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop_body]
def _root_.yedoma.pool.Pool.pass_loop.body
  (limits : rule.Limits) (order : items.Order) (digest : Array Std.U8 64#usize)
  (attempts : alloc.vec.Vec (Option items.Low)) (self : pool.Pool) :
  Result (ControlFlow ((alloc.vec.Vec (Option items.Low)) × pool.Pool)
    pool.Pool)
  := do
  let (o, attempts1) ← alloc.vec.Vec.pop Global attempts
  match o with
  | none => ok (done self)
  | some low =>
    let k := alloc.vec.Vec.len attempts1
    let i ← items.Order.index order profile.Kind.Low k
    let n ← items.Order.name order digest k 0#usize
    let n1 ← items.Order.name order digest k 1#usize
    let self1 ←
      pool.Pool.bind self limits { batch := digest, index := i } n n1 low
    ok (cont (attempts1, self1))

/-- [yedoma::pool::{yedoma::pool::Pool}::pass]: loop 0:
    Source: 'yedoma/src/pool.rs' -/
@[rust_loop]
def _root_.yedoma.pool.Pool.pass_loop
  (attempts : alloc.vec.Vec (Option items.Low)) (self : pool.Pool)
  (limits : rule.Limits) (order : items.Order) (digest : Array Std.U8 64#usize)
  :
  Result pool.Pool
  := do
  loop
    (fun (attempts1, self1) => pool.Pool.pass_loop.body limits order digest
      attempts1 self1)
    (attempts, self)

/-- [yedoma::pool::{yedoma::pool::Pool}::pass]:
    Source: 'yedoma/src/pool.rs' -/
def _root_.yedoma.pool.Pool.pass
  (self : pool.Pool) (limits : rule.Limits) (order : items.Order)
  (made : items.Made) :
  Result pool.Pool
  := do
  let i ← items.Order.gate order 0#usize
  let self1 ← pool.Pool.hold_gates self made.digest i made.gates
  let i1 ← items.Order.index order profile.Kind.Kept 0#usize
  let self2 ← pool.Pool.hold_parts self1 made.digest i1 made.kept
  let i2 ← items.Order.index order profile.Kind.Fresh 0#usize
  let self3 ← pool.Pool.hold_parts self2 made.digest i2 made.fresh
  let self4 ← pool.Pool.pass_loop made.attempts self3 limits order made.digest
  pool.Pool.free_locked self4

end yedoma
