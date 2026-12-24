-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedStore.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::store::VERSION]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.store.VERSION : Std.U8 := 1#u8

/-- [gyre_helped::store::HOLDER]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.store.HOLDER : Std.U8 := 1#u8

/-- [gyre_helped::store::HELPER]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.store.HELPER : Std.U8 := 2#u8

/-- [gyre_helped::store::KID]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.store.KID : Std.Usize := 6#usize

/-- [gyre_helped::store::SHAPE]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.store.SHAPE : Result Std.Usize := store.KID + 64#usize

/-- [gyre_helped::store::RHO]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.store.RHO : Result Std.Usize := do let i ← store.SHAPE
                                                          i + 24#usize

/-- [gyre_helped::store::T]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.store.T : Result Std.Usize := do let i ← store.RHO
                                                        i + 32#usize

/-- [gyre_helped::store::HEAD]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible]
def _root_.gyre_helped.store.HEAD : Result Std.Usize := do
  let i ← 3#usize * key.N2
  let i1 ← store.T
  i1 + i

/-- [gyre_helped::store::ELEMENT]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.store.ELEMENT : Std.Usize := 33#usize

/-- [gyre_helped::store::TAIL]
    Source: 'gyre-helped/src/store.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.store.TAIL : Std.Usize := 64#usize

/-- [gyre_helped::store::holder_len]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.holder_len («public» : key.Public) : Result Std.Usize := do
  let i ← 256#usize * «public».holders
  let elements ← i + key.V_LEN
  let i1 ← 3#usize * key.N1
  let i2 ← store.HEAD
  let i3 ← i2 + i1
  let i4 ← store.ELEMENT * elements
  let i5 ← i3 + i4
  let i6 ← «public».holders + «public».helpers
  let i7 ← 32#usize * i6
  let i8 ← i5 + i7
  i8 + store.TAIL

/-- [gyre_helped::store::helper_len]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.helper_len («public» : key.Public) : Result Std.Usize := do
  let i ← store.ELEMENT * key.V_LEN
  let i1 ← i * «public».holders
  let i2 ← store.HEAD
  let i3 ← i2 + i1
  let i4 ← «public».holders + «public».helpers
  let i5 ← 32#usize * i4
  let i6 ← i3 + i5
  i6 + store.TAIL

/-- [gyre_helped::store::put_number]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.put_number_loop.body
  (value : Std.Usize) (iter : core.ops.range.Range Std.I32)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 8#i32 * i
    let i2 ← value >>> i1
    let i3 ← lift (UScalar.cast .U8 i2)
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [gyre_helped::store::put_number]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.put_number_loop
  (iter : core.ops.range.Range Std.I32) (value : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.put_number_loop.body value iter1 out1)
    (iter, out)

/-- [gyre_helped::store::put_number]:
    Source: 'gyre-helped/src/store.rs' -/
@[reducible]
def _root_.gyre_helped.store.put_number
  (value : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  store.put_number_loop { start := 0#i32, «end» := 4#i32 } value out

/-- [gyre_helped::store::get_number]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.get_number_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (value : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← ct.open core.marker.CopyU8 i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← 8#usize * i
    let i6 ← i4 <<< i5
    let value1 ← lift (value ||| i6)
    ok (cont (iter1, value1))

/-- [gyre_helped::store::get_number]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.get_number_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (value : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, value1) => store.get_number_loop.body bytes «at» iter1 value1)
    (iter, value)

/-- [gyre_helped::store::get_number]:
    Source: 'gyre-helped/src/store.rs' -/
@[reducible]
def _root_.gyre_helped.store.get_number
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.Usize := do
  store.get_number_loop { start := 0#usize, «end» := 4#usize } bytes «at»
    0#usize

/-- [gyre_helped::store::put_values]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.put_values_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let i3 ← Slice.index_usize values i
    let i4 ← i3 >>> 8#i32
    let i5 ← lift (UScalar.cast .U8 i4)
    let out2 ← alloc.vec.Vec.push out1 i5
    let i6 ← Slice.index_usize values i
    let i7 ← i6 >>> 16#i32
    let i8 ← lift (UScalar.cast .U8 i7)
    let out3 ← alloc.vec.Vec.push out2 i8
    ok (cont (iter1, out3))

/-- [gyre_helped::store::put_values]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.put_values_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.put_values_loop.body values iter1 out1)
    (iter, out)

/-- [gyre_helped::store::put_values]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.put_values
  (values : Slice Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  store.put_values_loop { start := 0#usize, «end» := i } values out

/-- [gyre_helped::store::get_value]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.get_value
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U32 := do
  let i ← Slice.index_usize bytes «at»
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← «at» + 1#usize
  let i3 ← Slice.index_usize bytes i2
  let i4 ← lift (UScalar.cast .U32 i3)
  let i5 ← i4 <<< 8#i32
  let i6 ← lift (i1 ||| i5)
  let i7 ← «at» + 2#usize
  let i8 ← Slice.index_usize bytes i7
  let i9 ← lift (UScalar.cast .U32 i8)
  let i10 ← i9 <<< 16#i32
  ok (i6 ||| i10)

/-- [gyre_helped::store::get_values]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.get_values_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← «at» + i1
    let i3 ← store.get_value bytes i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [gyre_helped::store::get_values]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.get_values_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => store.get_values_loop.body bytes «at» iter1 out1)
    (iter, out)

/-- [gyre_helped::store::get_values]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.get_values
  (bytes : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 count
  store.get_values_loop { start := 0#usize, «end» := count } bytes «at» out

/-- [gyre_helped::store::put_elements]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.put_elements_loop.body
  (elements : Slice (extension.Ext 11#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let e ← Slice.index_usize elements p
    let s ← lift (Array.to_slice e)
    let out1 ← store.put_values s out
    ok (cont (iter1, out1))

/-- [gyre_helped::store::put_elements]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.put_elements_loop
  (iter : core.ops.range.Range Std.Usize)
  (elements : Slice (extension.Ext 11#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.put_elements_loop.body elements iter1 out1)
    (iter, out)

/-- [gyre_helped::store::put_elements]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.put_elements
  (elements : Slice (extension.Ext 11#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len elements
  store.put_elements_loop { start := 0#usize, «end» := i } elements out

/-- [gyre_helped::store::get_element]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.get_element_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← «at» + i1
    let i3 ← store.get_value bytes i2
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [gyre_helped::store::get_element]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.get_element_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (out : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, out1) => store.get_element_loop.body bytes «at» iter1 out1)
    (iter, out)

/-- [gyre_helped::store::get_element]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.get_element
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (extension.Ext 11#usize)
  := do
  let out := Array.repeat 11#usize 0#u32
  let out1 ←
    store.get_element_loop { start := 0#usize, «end» := 11#usize } bytes «at»
      out
  ok out1

/-- [gyre_helped::store::get_elements]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.get_elements_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (extension.Ext 11#usize))) (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← store.ELEMENT * p
    let i1 ← «at» + i
    let e ← store.get_element bytes i1
    let out1 ← alloc.vec.Vec.push out e
    ok (cont (iter1, out1))

/-- [gyre_helped::store::get_elements]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.get_elements_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec (extension.Ext 11#usize)) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  loop
    (fun (iter1, out1) => store.get_elements_loop.body bytes «at» iter1 out1)
    (iter, out)

/-- [gyre_helped::store::get_elements]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.get_elements
  (bytes : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (extension.Ext 11#usize))
  := do
  let out := alloc.vec.Vec.with_capacity (extension.Ext 11#usize) count
  store.get_elements_loop { start := 0#usize, «end» := count } bytes «at» out

/-- [gyre_helped::store::put_lists]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.put_lists_loop.body
  (lists : Slice (alloc.vec.Vec (extension.Ext 11#usize)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize lists i
    let s := alloc.vec.Vec.deref v
    let out1 ← store.put_elements s out
    ok (cont (iter1, out1))

/-- [gyre_helped::store::put_lists]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.put_lists_loop
  (iter : core.ops.range.Range Std.Usize)
  (lists : Slice (alloc.vec.Vec (extension.Ext 11#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.put_lists_loop.body lists iter1 out1)
    (iter, out)

/-- [gyre_helped::store::put_lists]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.put_lists
  (lists : Slice (alloc.vec.Vec (extension.Ext 11#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len lists
  store.put_lists_loop { start := 0#usize, «end» := i } lists out

/-- [gyre_helped::store::get_lists]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.get_lists_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (extension.Ext 11#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (extension.Ext 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← store.ELEMENT * count
    let i2 ← i1 * i
    let i3 ← «at» + i2
    let v ← store.get_elements bytes i3 count
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [gyre_helped::store::get_lists]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.get_lists_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (count : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  loop
    (fun (iter1, out1) => store.get_lists_loop.body bytes «at» count iter1
      out1)
    (iter, out)

/-- [gyre_helped::store::get_lists]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.get_lists
  (bytes : Slice Std.U8) («at» : Std.Usize) (lists : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize)))
  := do
  let out :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec (extension.Ext 11#usize)) lists
  store.get_lists_loop { start := 0#usize, «end» := lists } bytes «at» count
    out

/-- [gyre_helped::store::put_keys]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.put_keys_loop.body
  (keys : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize keys i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [gyre_helped::store::put_keys]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.put_keys_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : Slice (Array Std.U8 32#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.put_keys_loop.body keys iter1 out1)
    (iter, out)

/-- [gyre_helped::store::put_keys]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.put_keys
  (keys : Slice (Array Std.U8 32#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len keys
  store.put_keys_loop { start := 0#usize, «end» := i } keys out

/-- [gyre_helped::store::get_keys]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.get_keys_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 32#usize * i
    let i2 ← «at» + i1
    let i3 ← 32#usize * i
    let i4 ← «at» + i3
    let i5 ← i4 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i2, «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [gyre_helped::store::get_keys]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.get_keys_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, out1) => store.get_keys_loop.body bytes «at» iter1 out1)
    (iter, out)

/-- [gyre_helped::store::get_keys]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.get_keys
  (bytes : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
      count
  store.get_keys_loop { start := 0#usize, «end» := count } bytes «at» out

/-- [gyre_helped::store::put_head]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.put_head_loop.body
  (shape : Array Std.Usize 6#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize shape i
    let out1 ← store.put_number i1 out
    ok (cont (iter1, out1))

/-- [gyre_helped::store::put_head]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.put_head_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (shape : Array Std.Usize 6#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.put_head_loop.body shape iter1 out1)
    (iter, out)

/-- [gyre_helped::store::put_head]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.put_head
  («public» : key.Public) (role : Std.U8) (me : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out store.VERSION
  let out2 ← alloc.vec.Vec.push out1 role
  let out3 ← store.put_number me out2
  let s ← lift (Array.to_slice «public».kid)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s
  let shape ← key.Public.shape «public»
  let out5 ←
    store.put_head_loop { start := 0#usize, «end» := 6#usize } out4 shape
  let s1 ← lift (Array.to_slice «public».rho)
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s1
  let s2 := alloc.vec.Vec.deref «public».t
  store.put_values s2 out6

/-- [gyre_helped::store::mark]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.mark («public» : key.Public) : Result (Array Std.U8 32#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 105#u8, 109#u8, 97#u8, 103#u8, 101#u8
        ]))
  let v ← image.image «public»
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
  hash.short s s2

/-- [gyre_helped::store::close]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.close
  (guard : Array Std.U8 32#usize) («public» : key.Public)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← store.mark «public»
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8
        ]))
  let s2 ← lift (Array.to_slice guard)
  let s3 := alloc.vec.Vec.deref out1
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ s2, s3 ]))
  let «seal» ← hash.short s1 s4
  let s5 ← lift (Array.to_slice «seal»)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s5
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) «seal»
  ok out2

/-- [gyre_helped::store::closed]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.closed
  (guard : Array Std.U8 32#usize) (bytes : Slice Std.U8) : Result Bool := do
  let i := Slice.len bytes
  let body ← i - 32#usize
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8
        ]))
  let s1 ← lift (Array.to_slice guard)
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := body }
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  let due ← hash.short s s3
  let s4 ← lift (Array.to_slice due)
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
      { start := body }
  let ok1 ← wire.same s4 s5
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) due
  ok ok1

/-- [gyre_helped::store::get_head]: loop body 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.store.get_head_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (shape : Array Std.Usize 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    6#usize)) (Array Std.Usize 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shape)
  | some i =>
    let i1 ← 4#usize * i
    let i2 ← store.SHAPE
    let i3 ← i2 + i1
    let i4 ← store.get_number bytes i3
    let a ← Array.update shape i i4
    ok (cont (iter1, a))

/-- [gyre_helped::store::get_head]: loop 0:
    Source: 'gyre-helped/src/store.rs' -/
@[rust_loop]
def _root_.gyre_helped.store.get_head_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (shape : Array Std.Usize 6#usize) :
  Result (Array Std.Usize 6#usize)
  := do
  loop
    (fun (iter1, shape1) => store.get_head_loop.body bytes iter1 shape1)
    (iter, shape)

/-- [gyre_helped::store::get_head]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.get_head
  (guard : Array Std.U8 32#usize) (bytes : Slice Std.U8) (role : Std.U8)
  (me : Std.Usize) (kid : Array Std.U8 64#usize) :
  Result (Option key.Public)
  := do
  let i := Slice.len bytes
  let i1 ← store.HEAD
  let i2 ← i1 + store.TAIL
  if i < i2
  then ok none
  else
    let b ← store.closed guard bytes
    if b
    then
      let i3 ← store.HEAD
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := i3 }
      ct.open_slice core.marker.CopyU8 s
      let i4 ← Slice.index_usize bytes 0#usize
      if i4 != store.VERSION
      then ok none
      else
        let i5 ← Slice.index_usize bytes 1#usize
        if i5 != role
        then ok none
        else
          let i6 ← store.get_number bytes 2#usize
          if i6 != me
          then ok none
          else
            let i7 ← store.SHAPE
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := store.KID, «end» := i7 }
            let s2 ← lift (Array.to_slice kid)
            let b1 ← wire.same s1 s2
            if b1
            then
              let shape := Array.repeat 6#usize 0#usize
              let shape1 ←
                store.get_head_loop { start := 0#usize, «end» := 6#usize }
                  bytes shape
              let rho := Array.repeat 32#usize 0#u8
              let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
              let i8 ← store.RHO
              let i9 ← store.T
              let s4 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                  { start := i8, «end» := i9 }
              let s5 ←
                core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
              let rho1 := to_slice_mut_back s5
              let i10 ← store.T
              let v ← store.get_values bytes i10 key.N2
              let s6 := alloc.vec.Vec.deref v
              let o ← key.Public.new rho1 s6 kid shape1
              let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let i11 := Slice.len bytes
                let tail ← i11 - store.TAIL
                let a ← store.mark val
                let s7 ← lift (Array.to_slice a)
                let i12 ← tail + 32#usize
                let s8 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                    { start := tail, «end» := i12 }
                let b2 ← wire.same s7 s8
                if b2
                then ok (some val)
                else ok none
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  key.Public residual
            else ok none
    else ok none

/-- [gyre_helped::store::{gyre_helped::key::HolderKey}::store]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.HolderKey.store
  (self : key.HolderKey) («public» : key.Public)
  (guard : Array Std.U8 32#usize) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let b ← key.HolderKey.serves self «public»
  if b
  then
    let i ← store.holder_len «public»
    let v := alloc.vec.Vec.with_capacity Std.U8 i
    let out ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v2 ← store.put_head «public» store.HOLDER self.me v1
    let s := alloc.vec.Vec.deref self.s1
    let out1 := deref_mut_back v2
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let v4 ← store.put_values s v3
    let s1 := alloc.vec.Vec.deref self.sigma
    let out2 := deref_mut_back1 v4
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out2
    let v6 ← store.put_lists s1 v5
    let s2 := alloc.vec.Vec.deref self.k
    let out3 := deref_mut_back2 v6
    let (v7, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out3
    let v8 ← store.put_elements s2 v7
    let s3 := alloc.vec.Vec.deref self.holders
    let out4 := deref_mut_back3 v8
    let (v9, deref_mut_back4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out4
    let v10 ← store.put_keys s3 v9
    let s4 := alloc.vec.Vec.deref self.helpers
    let out5 := deref_mut_back4 v10
    let (v11, deref_mut_back5) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out5
    let v12 ← store.put_keys s4 v11
    let out6 := deref_mut_back5 v12
    let (v13, deref_mut_back6) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out6
    let v14 ← store.close guard «public» v13
    let out7 := deref_mut_back6 v14
    ok (some out7)
  else ok none

/-- [gyre_helped::store::{gyre_helped::key::HolderKey}::load]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.HolderKey.load
  (guard : Array Std.U8 32#usize) (kid : Array Std.U8 64#usize)
  (me : Std.Usize) (bytes : Slice Std.U8) :
  Result (Option (key.Public × key.HolderKey))
  := do
  let o ← store.get_head guard bytes store.HOLDER me kid
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len bytes
    let i1 ← store.holder_len val
    if i != i1
    then ok none
    else
      let i2 ← 3#usize * key.N1
      let i3 ← store.HEAD
      let «at» ← i3 + i2
      let i4 ← store.ELEMENT * 256#usize
      let i5 ← i4 * val.holders
      let own ← «at» + i5
      let i6 ← store.ELEMENT * key.V_LEN
      let pairs ← own + i6
      let i7 ← store.HEAD
      let s1 ← store.get_values bytes i7 key.N1
      let sigma ← store.get_lists bytes «at» val.holders 256#usize
      let k ← store.get_elements bytes own key.V_LEN
      let holders ← store.get_keys bytes pairs val.holders
      let i8 ← 32#usize * val.holders
      let i9 ← pairs + i8
      let helpers ← store.get_keys bytes i9 val.helpers
      let o1 ← key.HolderKey.new val me s1 sigma k holders helpers
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (some (val, val1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (key.Public × key.HolderKey) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (key.Public × key.HolderKey) residual

/-- [gyre_helped::store::{gyre_helped::key::HelperKey}::store]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.HelperKey.store
  (self : key.HelperKey) («public» : key.Public)
  (guard : Array Std.U8 32#usize) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let b ← key.HelperKey.serves self «public»
  if b
  then
    let i ← store.helper_len «public»
    let v := alloc.vec.Vec.with_capacity Std.U8 i
    let out ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v2 ← store.put_head «public» store.HELPER self.me v1
    let s := alloc.vec.Vec.deref self.k
    let out1 := deref_mut_back v2
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let v4 ← store.put_lists s v3
    let s1 := alloc.vec.Vec.deref self.holders
    let out2 := deref_mut_back1 v4
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out2
    let v6 ← store.put_keys s1 v5
    let s2 := alloc.vec.Vec.deref self.peers
    let out3 := deref_mut_back2 v6
    let (v7, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out3
    let v8 ← store.put_keys s2 v7
    let out4 := deref_mut_back3 v8
    let (v9, deref_mut_back4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out4
    let v10 ← store.close guard «public» v9
    let out5 := deref_mut_back4 v10
    ok (some out5)
  else ok none

/-- [gyre_helped::store::{gyre_helped::key::HelperKey}::load]:
    Source: 'gyre-helped/src/store.rs' -/
def _root_.gyre_helped.store.HelperKey.load
  (guard : Array Std.U8 32#usize) (kid : Array Std.U8 64#usize)
  (me : Std.Usize) (bytes : Slice Std.U8) :
  Result (Option (key.Public × key.HelperKey))
  := do
  let o ← store.get_head guard bytes store.HELPER me kid
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len bytes
    let i1 ← store.helper_len val
    if i != i1
    then ok none
    else
      let i2 ← store.ELEMENT * key.V_LEN
      let i3 ← i2 * val.holders
      let i4 ← store.HEAD
      let pairs ← i4 + i3
      let i5 ← store.HEAD
      let k ← store.get_lists bytes i5 val.holders key.V_LEN
      let holders ← store.get_keys bytes pairs val.holders
      let i6 ← 32#usize * val.holders
      let i7 ← pairs + i6
      let peers ← store.get_keys bytes i7 val.helpers
      let o1 ← key.HelperKey.new val me k holders peers
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (some (val, val1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (key.Public × key.HelperKey) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (key.Public × key.HelperKey) residual

end gyre_helped
