-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.Adder
import Rust.NunatakStateless.Funs.Code
import Rust.NunatakStateless.Funs.CoreSrcArrayEquality
import Rust.NunatakStateless.Funs.CoreSrcOption
import Rust.NunatakStateless.Funs.CoreSrcSliceCmp
import Rust.NunatakStateless.Funs.CoreSrcTuple
import Rust.NunatakStateless.Funs.Lib
import Rust.NunatakStateless.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::link::read]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) Abort) × Std.Usize)
  := do
  let i := Slice.len bytes1
  if «at» > i
  then ok (core.result.Result.Err Abort.Malformed, «at»)
  else
    let i1 := Slice.len bytes1
    let i2 ← i1 - «at»
    if n > i2
    then ok (core.result.Result.Err Abort.Malformed, «at»)
    else
      let i3 ← «at» + n
      let out ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
          { start := «at», «end» := i3 }
      let at1 ← «at» + n
      ok (core.result.Result.Ok out, at1)

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Proof}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Proof.Insts.CoreCloneClone.clone
  (self : link.Proof) : Result link.Proof := do
  match self with
  | link.Proof.Cookie __self_0 =>
    let a ← core.array.CloneArray.clone core.clone.CloneU8 __self_0
    ok (link.Proof.Cookie a)
  | link.Proof.Pair __self_0 __self_1 =>
    let a ← core.array.CloneArray.clone core.clone.CloneU8 __self_0
    let a1 ← core.array.CloneArray.clone core.clone.CloneU8 __self_1
    ok (link.Proof.Pair a a1)

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Fact}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Fact.Insts.CoreCloneClone.clone
  (self : link.Fact) : Result link.Fact := do
  match self with
  | link.Fact.Rounding __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneU32.clone __self_0)
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 __self_1
    ok (link.Fact.Rounding i v)
  | link.Fact.Low __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneU32.clone __self_0)
    let i1 ← lift (core.clone.impls.CloneU32.clone __self_1)
    ok (link.Fact.Low i i1)
  | link.Fact.High __self_0 =>
    let i ← lift (core.clone.impls.CloneU32.clone __self_0)
    ok (link.Fact.High i)

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Given}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Given.Insts.CoreCloneClone.clone
  (self : link.Given) : Result link.Given := do
  let f ← link.Fact.Insts.CoreCloneClone.clone self.fact
  let p ← link.Proof.Insts.CoreCloneClone.clone self.proof
  ok { fact := f, proof := p }

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Given}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Given.Insts.CoreCloneClone : core.clone.Clone link.Given := {
  clone := link.Given.Insts.CoreCloneClone.clone
}

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Delivery}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Delivery.Insts.CoreCloneClone.clone
  (self : link.Delivery) : Result link.Delivery := do
  let a ←
    core.array.CloneArray.clone (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec core.clone.CloneU8)) self.inbox
  let a1 ←
    core.array.CloneArray.clone (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneArray 64#usize core.clone.CloneU8)) self.slots
  ok { inbox := a, slots := a1 }

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Delivery}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Delivery.Insts.CoreCloneClone : core.clone.Clone link.Delivery := {
  clone := link.Delivery.Insts.CoreCloneClone.clone
}

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Kind}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Kind.Insts.CoreCloneClone.clone
  (self : link.Kind) : Result link.Kind := do
  ok self

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Session}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.Insts.CoreCloneClone.clone
  (self : link.Session) : Result link.Session := do
  let k ← link.Kind.Insts.CoreCloneClone.clone self.kind
  let i ← lift (core.clone.impls.CloneU8.clone self.plan)
  let a ← core.array.CloneArray.clone core.clone.CloneUsize self.roles
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.message
  let v1 ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U32)) self.items
  ok { kind := k, plan := i, roles := a, message := v, items := v1 }

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::role_of]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.role_of
  (self : link.Session) (party1 : Std.Usize) : Result (Option adder.Role) := do
  let i ← Array.index_usize self.roles 0#usize
  if i = party1
  then ok (some adder.Role.Dealer)
  else
    let i1 ← Array.index_usize self.roles 1#usize
    if i1 = party1
    then ok (some adder.Role.First)
    else
      let i2 ← Array.index_usize self.roles 2#usize
      if i2 = party1
      then ok (some adder.Role.Second)
      else ok none

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Kind> for nunatak_stateless::link::Kind}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : link.Kind) (other : link.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::nonces]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Session.nonces_loop.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← alloc.vec.Vec.is_empty Global out
    if b
    then
      let (i1, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
          Std.U32)) v i
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else
      let i1 := alloc.vec.Vec.len out
      let i2 ← i1 - 1#usize
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
          i2
      let (i4, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
          Std.U32)) v i
      if i3 != i4
      then
        let (i5, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            Std.U32)) v i
        let out1 ← alloc.vec.Vec.push out i5
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::nonces]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Session.nonces_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => link.Session.nonces_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::nonces]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.nonces
  (self : link.Session) : Result (alloc.vec.Vec Std.U32) := do
  let i := alloc.vec.Vec.len self.items
  link.Session.nonces_loop { start := 0#usize, «end» := i } self.items
    (alloc.vec.Vec.new Std.U32)

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Fact> for nunatak_stateless::link::Fact}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Fact.Insts.CoreCmpPartialEqFact.eq
  (self : link.Fact) (other : link.Fact) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | link.Fact.Rounding __self_0 __self_1 =>
      match other with
      | link.Fact.Rounding __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
        if b
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_1
            __arg1_1
        else ok false
      | link.Fact.Low _ _ => fail panic
      | link.Fact.High _ => fail panic
    | link.Fact.Low __self_0 __self_1 =>
      match other with
      | link.Fact.Rounding _ _ => fail panic
      | link.Fact.Low __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
        if b
        then lift (core.cmp.impls.PartialEqU32.eq __self_1 __arg1_1)
        else ok false
      | link.Fact.High _ => fail panic
    | link.Fact.High __self_0 =>
      match other with
      | link.Fact.Rounding _ _ => fail panic
      | link.Fact.Low _ _ => fail panic
      | link.Fact.High __arg1_0 =>
        lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
  else ok false

/-- [nunatak_stateless::link::slot_hash]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.slot_hash
  (kd : Array Std.U8 64#usize) (encrypted : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice kd)
  let input ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let input1 ← code.string input encrypted
  let s1 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 115#u8, 108#u8, 111#u8, 116#u8 ]))
  let s2 := alloc.vec.Vec.deref input1
  oracle.view s1 s2

/-- [nunatak_stateless::link::slot_place]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.slot_place
  («from» : Std.Usize) («to» : Std.Usize) : Result Std.Usize := do
  let i ← 2#usize * «from»
  let to1 ← if «to» < «from»
            then ok «to»
            else «to» - 1#usize
  i + to1

/-- [nunatak_stateless::link::put_slot]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.put_slot
  (input : alloc.vec.Vec Std.U8) (slot : Option (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match slot with
  | none =>
    let s ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
    code.fixed input s
  | some h =>
    let s ← lift (Array.to_slice (Array.make 1#usize [ 1#u8 ]))
    let input1 ← code.fixed input s
    let s1 ← lift (Array.to_slice h)
    code.fixed input1 s1

/-- [nunatak_stateless::link::next_view]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.next_view_loop.body
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (input : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some i =>
    let o1 ← Array.index_usize slots i
    let input1 ← link.put_slot input o1
    ok (cont (iter1, input1))

/-- [nunatak_stateless::link::next_view]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.next_view_loop
  (iter : core.ops.range.Range Std.Usize)
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize)
  (input : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, input1) => link.next_view_loop.body slots iter1 input1)
    (iter, input)

/-- [nunatak_stateless::link::next_view]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.next_view
  (v : Array Std.U8 64#usize)
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice v)
  let input ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let input1 ←
    link.next_view_loop { start := 0#usize, «end» := 6#usize } slots input
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ 86#u8 ]))
  let s2 := alloc.vec.Vec.deref input1
  oracle.view s1 s2

/-- [nunatak_stateless::link::MAC_BYTES]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.link.MAC_BYTES : Std.Usize := 32#usize

/-- [nunatak_stateless::link::macs_from]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.macs_from_loop.body
  (packed : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (directed : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize)) (Array (Array Std.U8 32#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done directed)
  | some p =>
    let (a, index_mut_back) ← Array.index_mut_usize directed p
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i ← link.MAC_BYTES * p
    let i1 ← p + 1#usize
    let i2 ← link.MAC_BYTES * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) packed { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_stateless::link::macs_from]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.macs_from_loop
  (iter : core.ops.range.Range Std.Usize) (packed : Slice Std.U8)
  (directed : Array (Array Std.U8 32#usize) 4#usize) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  loop
    (fun (iter1, directed1) => link.macs_from_loop.body packed iter1 directed1)
    (iter, directed)

/-- [nunatak_stateless::link::macs_from]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.macs_from
  (packed : Slice Std.U8) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  let a := Array.repeat 32#usize 0#u8
  let directed := Array.repeat 4#usize a
  link.macs_from_loop { start := 0#usize, «end» := params.PARTIES } packed
    directed

/-- [nunatak_stateless::link::rounding_from]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.rounding_from_loop.body
  (packed : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let bit ← 3#usize * i
    let i1 ← bit / 8#usize
    let i2 ← Slice.index_usize packed i1
    let i3 ← bit % 8#usize
    let i4 ← i2 >>> i3
    let v ← lift (UScalar.cast .U16 i4)
    let i5 ← bit % 8#usize
    let v1 ←
      if i5 > 5#usize
      then
        do
        let i6 ← bit / 8#usize
        let i7 ← i6 + 1#usize
        let i8 ← Slice.index_usize packed i7
        let i9 ← lift (UScalar.cast .U16 i8)
        let i10 ← bit % 8#usize
        let i11 ← 8#usize - i10
        let i12 ← i9 <<< i11
        ok (v ||| i12)
      else ok v
    let i6 ← lift (v1 &&& 7#u16)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) g
        i
    let i7 ← lift (UScalar.cast .U8 i6)
    let g1 := index_mut_back i7
    ok (cont (iter1, g1))

/-- [nunatak_stateless::link::rounding_from]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.rounding_from_loop
  (iter : core.ops.range.Range Std.Usize) (packed : Slice Std.U8)
  (g : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, g1) => link.rounding_from_loop.body packed iter1 g1)
    (iter, g)

/-- [nunatak_stateless::link::rounding_from]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.rounding_from
  (packed : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let g ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.NONCE_LEN
  link.rounding_from_loop { start := 0#usize, «end» := params.NONCE_LEN }
    packed g

/-- [nunatak_stateless::link::ROUNDING_BYTES]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.link.ROUNDING_BYTES : Result Std.Usize := do
  let i ← params.NONCE_LEN * 3#usize
  i / 8#usize

/-- [nunatak_stateless::link::read_u32]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_u32
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Std.U32 Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read bytes1 «at» 4#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Slice.index_usize val 0#usize
    let i1 ← Slice.index_usize val 1#usize
    let i2 ← Slice.index_usize val 2#usize
    let i3 ← Slice.index_usize val 3#usize
    let i4 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i, i1, i2, i3 ]))
    ok (core.result.Result.Ok i4, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U32 (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::read_byte]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_byte
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Std.U8 Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read bytes1 «at» 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Slice.index_usize val 0#usize
    ok (core.result.Result.Ok i, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U8 (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Fact}::decode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Fact.decode
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result link.Fact Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read_byte bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, at2) ← link.read_u32 bytes1 at1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val with
      | 0#uscalar =>
        let i ← link.ROUNDING_BYTES
        let (r2, at3) ← link.read bytes1 at2 i
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let v ← link.rounding_from val2
          ok (core.result.Result.Ok (link.Fact.Rounding val1 v), at3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Fact (core.convert.FromSame Abort) residual
          ok (r3, at3)
      | 1#uscalar =>
        let (r2, at3) ← link.read_u32 bytes1 at2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (link.Fact.Low val1 val2), at3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Fact (core.convert.FromSame Abort) residual
          ok (r3, at3)
      | 2#uscalar => ok (core.result.Result.Ok (link.Fact.High val1), at2)
      | _ => ok (core.result.Result.Err Abort.Malformed, at2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.Fact (core.convert.FromSame Abort) residual
      ok (r2, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Fact (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::read_key]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_key
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result (Array Std.U8 32#usize) Abort) × Std.Usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (r, at1) ← link.read bytes1 «at» 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val
    let out1 := to_slice_mut_back s1
    ok (core.result.Result.Ok out1, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 32#usize) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::read_reported]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_reported
  (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec link.Reported) :
  Result ((core.result.Result Unit Abort) × Std.Usize × (alloc.vec.Vec
    link.Reported))
  := do
  let (r, at1) ← link.Fact.decode bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, at2) ← link.read_key bytes1 at1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← link.MAC_BYTES * params.PARTIES
      let (r2, at3) ← link.read bytes1 at2 i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let directed ← link.macs_from val2
        let out1 ←
          alloc.vec.Vec.push out ({ fact := val, cookie := val1, directed } :
            link.Reported)
        ok (core.result.Result.Ok (), at3, out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r3, at3, out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, at2, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, at1, out)

/-- [nunatak_stateless::link::REPORTS_CAP]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.link.REPORTS_CAP : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize params.NONCE_SPAN)
  let i1 ← params.MOST_ATTEMPTS + 1#usize
  i * i1

/-- [nunatak_stateless::link::read_report]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.read_report_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (out : alloc.vec.Vec link.Reported) (ok1 : Bool)
  (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec link.Reported) × Bool × Abort) (Std.Usize × (alloc.vec.Vec
    link.Reported) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», out, ok1, why))
  | some _ =>
    if ok1
    then
      let (step, at1, out1) ← link.read_reported bytes1 «at» out
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, at1, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, at1, out1, false, e))
    else ok (cont (iter1, «at», out, false, why))

/-- [nunatak_stateless::link::read_report]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.read_report_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec link.Reported) (ok1 : Bool)
  (why : Abort) :
  Result (Std.Usize × (alloc.vec.Vec link.Reported) × Bool × Abort)
  := do
  loop
    (fun (iter1, at1, out1, ok2, why1) => link.read_report_loop.body bytes1
      iter1 at1 out1 ok2 why1)
    (iter, «at», out, ok1, why)

/-- [nunatak_stateless::link::read_report]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_report
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec link.Reported) Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read_u32 bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    let i ← link.REPORTS_CAP
    if n > i
    then ok (core.result.Result.Err Abort.Malformed, at1)
    else
      let (at2, out, ok1, why) ←
        link.read_report_loop { start := 0#usize, «end» := n } bytes1 at1
          (alloc.vec.Vec.new link.Reported) true Abort.Malformed
      if ok1
      then ok (core.result.Result.Ok out, at2)
      else ok (core.result.Result.Err why, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec link.Reported) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::read_string]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_string
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (cap : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read_u32 bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    if n > cap
    then ok (core.result.Result.Err Abort.Malformed, at1)
    else link.read bytes1 at1 n
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Slice Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::read_optional]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_optional
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (cap : Std.Usize) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    Std.Usize)
  := do
  let (r, at1) ← link.read_byte bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar => ok (core.result.Result.Ok none, at1)
    | 1#uscalar =>
      let (r1, at2) ← link.read_string bytes1 at1 cap
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
        ok (core.result.Result.Ok (some v), at2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r2, at2)
    | _ => ok (core.result.Result.Err Abort.Malformed, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::ENCRYPTED_CAP]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.link.ENCRYPTED_CAP : Result Std.Usize := 1#usize <<< 19#i32

/-- [nunatak_stateless::link::read_messages]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_messages
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result (Array (Option (alloc.vec.Vec Std.U8)) 3#usize)
    Abort) × Std.Usize)
  := do
  let i ← link.ENCRYPTED_CAP
  let (r, at1) ← link.read_optional bytes1 «at» i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← link.ENCRYPTED_CAP
    let (r1, at2) ← link.read_optional bytes1 at1 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i2 ← link.ENCRYPTED_CAP
      let (r2, at3) ← link.read_optional bytes1 at2 i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok (Array.make 3#usize [ val, val1, val2 ]),
          at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (Option (alloc.vec.Vec Std.U8)) 3#usize)
            (core.convert.FromSame Abort) residual
        ok (r3, at3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array (Option (alloc.vec.Vec Std.U8)) 3#usize)
          (core.convert.FromSame Abort) residual
      ok (r2, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array (Option (alloc.vec.Vec Std.U8)) 3#usize) (core.convert.FromSame
        Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::read_view]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_view
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result (Array Std.U8 64#usize) Abort) × Std.Usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (r, at1) ← link.read bytes1 «at» 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val
    let out1 := to_slice_mut_back s1
    ok (core.result.Result.Ok out1, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Reply}::decode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Reply.decode
  (bytes1 : Slice Std.U8) : Result (core.result.Result link.Reply Abort) := do
  let (r, «at») ← link.read_view bytes1 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, at1) ← link.read_messages bytes1 «at»
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, at2) ← link.read_report bytes1 at1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i ← 1#usize <<< 16#i32
        let (r3, at3) ← link.read_optional bytes1 at2 i
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r4, at4) ← link.read_byte bytes1 at3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            if val4 > 1#u8
            then ok (core.result.Result.Err Abort.Malformed)
            else
              let i1 := Slice.len bytes1
              if at4 != i1
              then ok (core.result.Result.Err Abort.Malformed)
              else
                ok (core.result.Result.Ok
                  {
                    answers := val,
                    out := val1,
                    report := val2,
                    signature := val3,
                    done := (val4 = 1#u8)
                  })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Reply (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Reply (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.Reply (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Reply (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      link.Reply (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::link::MESSAGE_CAP]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.link.MESSAGE_CAP : Result Std.Usize := 1#usize <<< 16#i32

/-- [nunatak_stateless::link::formatted]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.formatted
  (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok none
  else
    let i1 := Slice.len message
    let i2 ← link.MESSAGE_CAP
    let i3 ← i2 - 2#usize
    let i4 := Slice.len ctx
    let i5 ← i3 - i4
    if i1 > i5
    then ok none
    else
      let i6 := Slice.len ctx
      let i7 ← lift (UScalar.cast .U8 i6)
      let y ←
        lift (Std.Array.to_slice (Array.make 2#usize [ 0#u8, i7 ] : Array
          Std.U8 2#usize))
      let ret := alloc.slice.Slice.into_vec y
      let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret ctx
      let ret2 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 message
      ok (some ret2)

/-- [nunatak_stateless::link::boxed]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.boxed
  (fresh : Array Std.U8 32#usize) : Result (Array Std.U8 32#usize) := do
  ok fresh

/-- [nunatak_stateless::link::put_string]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.put_string
  (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len data
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 data

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::encode]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Session.encode_loop0.body
  (a : Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::encode]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Session.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 3#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.Session.encode_loop0.body a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::encode]: loop body 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Session.encode_loop1.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let a1 ← lift (core.num.U32.to_le_bytes i2)
    let s1 ← lift (Array.to_slice a1)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::encode]: loop 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Session.encode_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.Session.encode_loop1.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::encode]: loop body 2:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Session.encode_loop2.body
  (a : Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::encode]: loop 2:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Session.encode_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 3#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.Session.encode_loop2.body a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::encode]: loop body 3:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Session.encode_loop3.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let a1 ← lift (core.num.U32.to_le_bytes i2)
    let s1 ← lift (Array.to_slice a1)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::encode]: loop 3:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Session.encode_loop3
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.Session.encode_loop3.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::encode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.encode
  (self : link.Session) : Result (alloc.vec.Vec Std.U8) := do
  let b ← link.Kind.Insts.CoreCmpPartialEqKind.eq self.kind link.Kind.Nonces
  if b
  then
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 0#u8
    let out1 ← alloc.vec.Vec.push out self.plan
    let out2 ←
      link.Session.encode_loop0 { start := 0#usize, «end» := 3#usize }
        self.roles out1
    let s := alloc.vec.Vec.deref self.message
    let out3 ← link.put_string out2 s
    let i := alloc.vec.Vec.len self.items
    let i1 ← lift (UScalar.cast .U32 i)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s1
    let i2 := alloc.vec.Vec.len self.items
    link.Session.encode_loop1 { start := 0#usize, «end» := i2 } self.items out4
  else
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 1#u8
    let out1 ← alloc.vec.Vec.push out self.plan
    let out2 ←
      link.Session.encode_loop2 { start := 0#usize, «end» := 3#usize }
        self.roles out1
    let s := alloc.vec.Vec.deref self.message
    let out3 ← link.put_string out2 s
    let i := alloc.vec.Vec.len self.items
    let i1 ← lift (UScalar.cast .U32 i)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s1
    let i2 := alloc.vec.Vec.len self.items
    link.Session.encode_loop3 { start := 0#usize, «end» := i2 } self.items out4

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::first_view]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.first_view
  (self : link.Session) (kd : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let fields ← link.Session.Insts.CoreCloneClone.clone self
  let s ← lift (Array.to_slice kd)
  let input ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let s1 ← lift (Array.to_slice mu)
  let input1 ← code.fixed input s1
  let v ←
    link.Session.encode { fields with message := (alloc.vec.Vec.new Std.U8) }
  let s2 := alloc.vec.Vec.deref v
  let input2 ← code.string input1 s2
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ 86#u8, 48#u8 ]))
  let s4 := alloc.vec.Vec.deref input2
  oracle.view s3 s4

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::plans]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.plans
  (self : link.Session) : Result (Option (Std.Usize × Std.Usize)) := do
  match self.plan with
  | 0#uscalar => ok (some (adder.NONCE_SERIAL, adder.COMMIT_SERIAL))
  | 1#uscalar => ok (some (adder.NONCE_PAIRS, adder.COMMIT_GROUPS))
  | _ => ok none

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::adder_plan]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.adder_plan
  (self : link.Session) : Result (Option Std.Usize) := do
  let o ← link.Session.plans self
  match o with
  | none => ok none
  | some p =>
    let (nonce, commit) := p
    let b ← link.Kind.Insts.CoreCmpPartialEqKind.eq self.kind link.Kind.Nonces
    if b
    then ok (some nonce)
    else ok (some commit)

/-- [nunatak_stateless::link::answers]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.answers
  (kd : Array Std.U8 64#usize) (request : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice kd)
  let input ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let input1 ← code.string input request
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        97#u8, 110#u8, 115#u8, 119#u8, 101#u8, 114#u8, 115#u8
        ]))
  let s2 := alloc.vec.Vec.deref input1
  oracle.view s1 s2

/-- [nunatak_stateless::link::{nunatak_stateless::link::Fact}::encode]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Fact.encode_loop.body
  (g : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (packed : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done packed)
  | some i =>
    let bit ← 3#usize * i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) g i
    let i2 ← lift (i1 &&& 7#u8)
    let v ← lift (UScalar.cast .U16 i2)
    let i3 ← bit % 8#usize
    let i4 ← v <<< i3
    let i5 ← lift (UScalar.cast .U8 i4)
    let i6 ← bit / 8#usize
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        packed i6
    let i8 ← lift (i7 ||| i5)
    let i9 ← bit % 8#usize
    if i9 > 5#usize
    then
      let i10 ← bit % 8#usize
      let i11 ← 8#usize - i10
      let i12 ← v >>> i11
      let i13 ← lift (UScalar.cast .U8 i12)
      let packed1 := index_mut_back i8
      let i14 ← bit / 8#usize
      let i15 ← i14 + 1#usize
      let (i16, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          packed1 i15
      let i17 ← lift (i16 ||| i13)
      let packed2 := index_mut_back1 i17
      ok (cont (iter1, packed2))
    else let packed1 := index_mut_back i8
         ok (cont (iter1, packed1))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Fact}::encode]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Fact.encode_loop
  (iter : core.ops.range.Range Std.Usize) (g : alloc.vec.Vec Std.U8)
  (packed : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, packed1) => link.Fact.encode_loop.body g iter1 packed1)
    (iter, packed)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Fact}::encode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Fact.encode (self : link.Fact) : Result (alloc.vec.Vec Std.U8) := do
  match self with
  | link.Fact.Rounding nu g =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 0#u8
    let a ← lift (core.num.U32.to_le_bytes nu)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let i ← link.ROUNDING_BYTES
    let packed ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    let packed1 ←
      link.Fact.encode_loop { start := 0#usize, «end» := params.NONCE_LEN } g
        packed
    let s1 := alloc.vec.Vec.deref packed1
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  | link.Fact.Low nu a =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 1#u8
    let a1 ← lift (core.num.U32.to_le_bytes nu)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let a2 ← lift (core.num.U32.to_le_bytes a)
    let s1 ← lift (Array.to_slice a2)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  | link.Fact.High nu =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 2#u8
    let a ← lift (core.num.U32.to_le_bytes nu)
    let s ← lift (Array.to_slice a)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [nunatak_stateless::link::{nunatak_stateless::link::Given}::encode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Given.encode
  (self : link.Given) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ← link.Fact.encode self.fact
  let s := alloc.vec.Vec.deref v
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  match self.proof with
  | link.Proof.Cookie c =>
    let out2 ← alloc.vec.Vec.push out1 0#u8
    let s1 ← lift (Array.to_slice c)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
  | link.Proof.Pair a b =>
    let out2 ← alloc.vec.Vec.push out1 1#u8
    let s1 ← lift (Array.to_slice a)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
    let s2 ← lift (Array.to_slice b)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2

/-- [nunatak_stateless::link::put_givens]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.put_givens_loop.body
  (given : Slice link.Given) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let g ← Slice.index_usize given i
    let out1 ← link.Given.encode g out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::link::put_givens]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.put_givens_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (given : Slice link.Given) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.put_givens_loop.body given iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::put_givens]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.put_givens
  (out : alloc.vec.Vec Std.U8) (given : Slice link.Given) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len given
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i2 := Slice.len given
  link.put_givens_loop { start := 0#usize, «end» := i2 } out1 given

/-- [nunatak_stateless::link::{nunatak_stateless::link::Delivery}::encode]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Delivery.encode_loop0.body
  (self : link.Delivery) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (link.Delivery × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let o1 ← Array.index_usize self.inbox i
    match o1 with
    | none => let out1 ← alloc.vec.Vec.push out 0#u8
              ok (cont (iter1, out1))
    | some m =>
      let out1 ← alloc.vec.Vec.push out 1#u8
      let s := alloc.vec.Vec.deref m
      let out2 ← link.put_string out1 s
      ok (cont (iter1, out2))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Delivery}::encode]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Delivery.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (self : link.Delivery)
  (out : alloc.vec.Vec Std.U8) :
  Result (link.Delivery × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => link.Delivery.encode_loop0.body self iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Delivery}::encode]: loop body 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Delivery.encode_loop1.body
  (self : link.Delivery) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ← Array.index_usize self.slots i
    match o1 with
    | none => let out1 ← alloc.vec.Vec.push out 0#u8
              ok (cont (iter1, out1))
    | some h =>
      let out1 ← alloc.vec.Vec.push out 1#u8
      let s ← lift (Array.to_slice h)
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
      ok (cont (iter1, out2))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Delivery}::encode]: loop 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Delivery.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (self : link.Delivery)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.Delivery.encode_loop1.body self iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Delivery}::encode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Delivery.encode
  (self : link.Delivery) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (self1, out1) ←
    link.Delivery.encode_loop0 { start := 0#usize, «end» := 3#usize } self out
  link.Delivery.encode_loop1 { start := 0#usize, «end» := 6#usize } self1 out1

/-- [nunatak_stateless::link::{nunatak_stateless::link::Request}::encode]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Request.encode_loop.body
  (ds : alloc.vec.Vec link.Delivery) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Delivery)
        ds i
    let out1 ← link.Delivery.encode d out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Request}::encode]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Request.encode_loop
  (iter : core.ops.range.Range Std.Usize) (ds : alloc.vec.Vec link.Delivery)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.Request.encode_loop.body ds iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Request}::encode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Request.encode
  (self : link.Request) (stamp : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice stamp)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  match self with
  | link.Request.Start s1 given =>
    let out1 ← alloc.vec.Vec.push out 0#u8
    let v ← link.Session.encode s1
    let s2 := alloc.vec.Vec.deref v
    let out2 ← link.put_string out1 s2
    let s3 := alloc.vec.Vec.deref given
    link.put_givens out2 s3
  | link.Request.Next v d =>
    let out1 ← alloc.vec.Vec.push out 1#u8
    let s1 ← lift (Array.to_slice v)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    link.Delivery.encode d out2
  | link.Request.Replay s1 given ds =>
    let out1 ← alloc.vec.Vec.push out 2#u8
    let v ← link.Session.encode s1
    let s2 := alloc.vec.Vec.deref v
    let out2 ← link.put_string out1 s2
    let s3 := alloc.vec.Vec.deref given
    let out3 ← link.put_givens out2 s3
    let i := alloc.vec.Vec.len ds
    let i1 ← lift (UScalar.cast .U32 i)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s4 ← lift (Array.to_slice a)
    let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s4
    let i2 := alloc.vec.Vec.len ds
    link.Request.encode_loop { start := 0#usize, «end» := i2 } ds out4

/-- [nunatak_stateless::link::stamp]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.stamp
  (fresh : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) (count : Std.U64) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice kd)
  let label ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let s1 ← lift (Array.to_slice mu)
  let label1 ← code.fixed label s1
  let a ← lift (core.num.U64.to_le_bytes count)
  let s2 ← lift (Array.to_slice a)
  let label2 ← code.fixed label1 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 115#u8, 116#u8, 97#u8, 109#u8, 112#u8 ]))
  let s4 := alloc.vec.Vec.deref label2
  let a1 ← oracle.derive fresh s3 s4
  ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a1

/-- [nunatak_stateless::link::{nunatak_stateless::link::Fact}::well_formed]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Fact.well_formed_loop.body
  (g : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) g i
    let i2 ← i1 >>> 3#i32
    let i3 ← lift (UScalar.cast .U32 i2)
    let bad1 ← lift (bad ||| i3)
    ok (cont (iter1, bad1))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Fact}::well_formed]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Fact.well_formed_loop
  (iter : core.ops.range.Range Std.Usize) (g : alloc.vec.Vec Std.U8)
  (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => link.Fact.well_formed_loop.body g iter1 bad1)
    (iter, bad)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Fact}::well_formed]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Fact.well_formed (self : link.Fact) : Result Bool := do
  match self with
  | link.Fact.Rounding _ g =>
    let i := alloc.vec.Vec.len g
    let bad ← lift (UScalar.cast_fromBool .U32 (i != params.NONCE_LEN))
    let i1 := alloc.vec.Vec.len g
    let bad1 ←
      link.Fact.well_formed_loop { start := 0#usize, «end» := i1 } g bad
    ok (bad1 = 0#u32)
  | link.Fact.Low _ _ => ok true
  | link.Fact.High _ => ok true

/-- [nunatak_stateless::link::NAME_BYTES]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.link.NAME_BYTES : Std.Usize := 64#usize

/-- [nunatak_stateless::link::UNNAMED]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.link.UNNAMED : Array Std.U8 64#usize := Array.repeat 64#usize 0#u8

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Kind}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Kind.Insts.CoreCloneClone : core.clone.Clone link.Kind := {
  clone := link.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::Copy for nunatak_stateless::link::Kind}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Kind.Insts.CoreMarkerCopy : core.marker.Copy link.Kind := {
  cloneInst := link.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Kind}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Kind := {
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Kind> for nunatak_stateless::link::Kind}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq link.Kind
  link.Kind := {
  eq := link.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Kind.Insts.CoreCmpPartialEqKind
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Kind}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Kind}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Kind.Insts.CoreCmpEq : core.cmp.Eq link.Kind := {
  partialEqInst := link.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := link.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Session}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Session.Insts.CoreCloneClone : core.clone.Clone link.Session := {
  clone := link.Session.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Session}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Session.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Session := {
}

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Session> for nunatak_stateless::link::Session}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.Insts.CoreCmpPartialEqSession.eq
  (self : link.Session) (other : link.Session) : Result Bool := do
  if self.plan = other.plan
  then
    let b ← link.Kind.Insts.CoreCmpPartialEqKind.eq self.kind other.kind
    if b
    then
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize
          self.roles other.roles
      if b1
      then
        let b2 ←
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8
            self.message other.message
        if b2
        then
          alloc.vec.partial_eq.PartialEqVec.eq (Pair.Insts.CoreCmpPartialEqPair
            core.cmp.PartialEqU32 core.cmp.PartialEqU32) self.items other.items
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Session> for nunatak_stateless::link::Session}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Session.Insts.CoreCmpPartialEqSession : core.cmp.PartialEq
  link.Session link.Session := {
  eq := link.Session.Insts.CoreCmpPartialEqSession.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Session.Insts.CoreCmpPartialEqSession
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Session}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Session) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Session}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Session.Insts.CoreCmpEq : core.cmp.Eq link.Session := {
  partialEqInst := link.Session.Insts.CoreCmpPartialEqSession
  assert_fields_are_eq := link.Session.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::link::number_at]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.number_at
  (packed : Slice Std.U8) («at» : Std.Usize) : Result Std.U32 := do
  let i ← Slice.index_usize packed «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize packed i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize packed i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize packed i5
  ok (core.num.U32.from_le_bytes (Array.make 4#usize [ i, i2, i4, i6 ]))

/-- [nunatak_stateless::link::items_from]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.items_from_loop.body
  (packed : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (items : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × Std.U32))) (alloc.vec.Vec (Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done items)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← link.number_at packed i1
    let i3 ← 8#usize * i
    let i4 ← i3 + 4#usize
    let i5 ← link.number_at packed i4
    let items1 ← alloc.vec.Vec.push items (i2, i5)
    ok (cont (iter1, items1))

/-- [nunatak_stateless::link::items_from]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.items_from_loop
  (iter : core.ops.range.Range Std.Usize) (packed : Slice Std.U8)
  (items : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, items1) => link.items_from_loop.body packed iter1 items1)
    (iter, items)

/-- [nunatak_stateless::link::items_from]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.items_from
  (packed : Slice Std.U8) (count : Std.Usize) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  let items := alloc.vec.Vec.with_capacity (Std.U32 × Std.U32) count
  link.items_from_loop { start := 0#usize, «end» := count } packed items

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::decode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.decode
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result link.Session Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read_byte bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar =>
      let (r1, at2) ← link.read_byte bytes1 at1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r2, at3) ← link.read bytes1 at2 3#usize
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i ← Slice.index_usize val2 0#usize
          let i1 ← lift (UScalar.cast .Usize i)
          let i2 ← Slice.index_usize val2 1#usize
          let i3 ← lift (UScalar.cast .Usize i2)
          let i4 ← Slice.index_usize val2 2#usize
          let i5 ← lift (UScalar.cast .Usize i4)
          let i6 ← link.MESSAGE_CAP
          let (r3, at4) ← link.read_string bytes1 at3 i6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 val3
            let (r4, at5) ← link.read_u32 bytes1 at4
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let count ← lift (UScalar.cast .Usize val4)
              let i7 ← lift (UScalar.cast .Usize params.NONCE_SPAN)
              let i8 ← i7 * params.MOST_ATTEMPTS
              if count > i8
              then ok (core.result.Result.Err Abort.Malformed, at5)
              else
                let i9 ← 8#usize * count
                let (r5, at6) ← link.read bytes1 at5 i9
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let items ← link.items_from val5 count
                  ok (core.result.Result.Ok
                    {
                      kind := link.Kind.Nonces,
                      plan := val1,
                      roles := (Array.make 3#usize [ i1, i3, i5 ]),
                      message,
                      items
                    }, at6)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r6 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      link.Session (core.convert.FromSame Abort) residual
                  ok (r6, at6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  link.Session (core.convert.FromSame Abort) residual
              ok (r5, at5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                link.Session (core.convert.FromSame Abort) residual
            ok (r4, at4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Session (core.convert.FromSame Abort) residual
          ok (r3, at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Session (core.convert.FromSame Abort) residual
        ok (r2, at2)
    | 1#uscalar =>
      let (r1, at2) ← link.read_byte bytes1 at1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r2, at3) ← link.read bytes1 at2 3#usize
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i ← Slice.index_usize val2 0#usize
          let i1 ← lift (UScalar.cast .Usize i)
          let i2 ← Slice.index_usize val2 1#usize
          let i3 ← lift (UScalar.cast .Usize i2)
          let i4 ← Slice.index_usize val2 2#usize
          let i5 ← lift (UScalar.cast .Usize i4)
          let i6 ← link.MESSAGE_CAP
          let (r3, at4) ← link.read_string bytes1 at3 i6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 val3
            let (r4, at5) ← link.read_u32 bytes1 at4
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let count ← lift (UScalar.cast .Usize val4)
              let i7 ← lift (UScalar.cast .Usize params.NONCE_SPAN)
              let i8 ← i7 * params.MOST_ATTEMPTS
              if count > i8
              then ok (core.result.Result.Err Abort.Malformed, at5)
              else
                let i9 ← 8#usize * count
                let (r5, at6) ← link.read bytes1 at5 i9
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let items ← link.items_from val5 count
                  ok (core.result.Result.Ok
                    {
                      kind := link.Kind.Attempts,
                      plan := val1,
                      roles := (Array.make 3#usize [ i1, i3, i5 ]),
                      message,
                      items
                    }, at6)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r6 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      link.Session (core.convert.FromSame Abort) residual
                  ok (r6, at6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  link.Session (core.convert.FromSame Abort) residual
              ok (r5, at5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                link.Session (core.convert.FromSame Abort) residual
            ok (r4, at4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Session (core.convert.FromSame Abort) residual
          ok (r3, at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Session (core.convert.FromSame Abort) residual
        ok (r2, at2)
    | _ => ok (core.result.Result.Err Abort.Malformed, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Session (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::valid]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Session.valid_loop0.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (increasing : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done increasing)
  | some i =>
    let i1 ← i - 1#usize
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i1
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    if increasing
    then
      let (i2, i3) := p
      let (i4, i5) := c
      if i2 < i4
      then ok (cont (iter1, true))
      else
        if i2 = i4
        then ok (cont (iter1, i3 < i5))
        else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::valid]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Session.valid_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (increasing : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, increasing1) => link.Session.valid_loop0.body v iter1
      increasing1)
    (iter, increasing)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::valid]: loop body 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Session.valid_loop1.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    if ok1
    then
      let (i1, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
          Std.U32)) v i
      if i1 < params.LIMIT
      then
        let (_, i2) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            Std.U32)) v i
        ok (cont (iter1, i2 = 0#u32))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::valid]: loop 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Session.valid_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => link.Session.valid_loop1.body v iter1 ok2)
    (iter, ok1)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::valid]: loop body 2:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Session.valid_loop2.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (least : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) (run : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let (nu, a) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let (iter2, ok2) ←
      if ok1
      then
        if nu < params.LIMIT
        then
          do
          let b : Bool ←
            if a < params.LIMIT
            then do
                 let i1 ← least + params.NONCE_SPAN
                 ok (nu < i1)
            else ok false
          ok (iter1, b)
        else ok (iter1, false)
      else ok (iter1, false)
    let (ok3, run1) ←
      if i > 0#usize
      then
        do
        let i1 ← i - 1#usize
        let (i2, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            Std.U32)) v i1
        if i2 = nu
        then
          let ok4 : Bool ←
            if ok2
            then
              do
              let i3 ← i - 1#usize
              let (_, i4) ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  (Std.U32 × Std.U32)) v i3
              let i5 ← i4 + 1#u32
              ok (i5 = a)
            else ok false
          let run2 ← run + 1#usize
          ok (ok4, run2)
        else ok (ok2, 1#usize)
      else ok (ok2, 1#usize)
    if ok3
    then ok (cont (iter2, run1 <= params.MOST_ATTEMPTS, run1))
    else ok (cont (iter2, false, run1))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::valid]: loop 2:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Session.valid_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (least : Std.U32) (ok1 : Bool)
  (run : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2, run1) => link.Session.valid_loop2.body v least iter1 ok2
      run1)
    (iter, ok1, run)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::valid]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.valid (self : link.Session) : Result Bool := do
  let i ← Array.index_usize self.roles 0#usize
  let roles : Bool ←
    if i < params.PARTIES
    then
      do
      let i1 ← Array.index_usize self.roles 1#usize
      if i1 < params.PARTIES
      then
        let i2 ← Array.index_usize self.roles 2#usize
        if i2 < params.PARTIES
        then
          let i3 ← Array.index_usize self.roles 0#usize
          let i4 ← Array.index_usize self.roles 1#usize
          if i3 != i4
          then
            let i5 ← Array.index_usize self.roles 0#usize
            let i6 ← Array.index_usize self.roles 2#usize
            if i5 != i6
            then
              let i7 ← Array.index_usize self.roles 1#usize
              let i8 ← Array.index_usize self.roles 2#usize
              ok (i7 != i8)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  if roles
  then
    let o ← link.Session.plans self
    let b := core.option.Option.is_none o
    if b
    then ok false
    else
      let b1 ← alloc.vec.Vec.is_empty Global self.items
      if b1
      then ok false
      else
        let i1 := alloc.vec.Vec.len self.items
        let increasing ←
          link.Session.valid_loop0 { start := 1#usize, «end» := i1 } 
            self.items true
        if increasing
        then
          let b2 ←
            link.Kind.Insts.CoreCmpPartialEqKind.eq self.kind link.Kind.Nonces
          if b2
          then
            let i2 := alloc.vec.Vec.len self.items
            let i3 := alloc.vec.Vec.len self.items
            link.Session.valid_loop1 { start := 0#usize, «end» := i3 }
              self.items (i2 <= params.MOST_NONCES)
          else
            let (least, _) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (Std.U32 × Std.U32)) self.items 0#usize
            let i2 := alloc.vec.Vec.len self.items
            link.Session.valid_loop2 { start := 0#usize, «end» := i2 }
              self.items least true 1#usize
        else ok false
  else ok false

/-- [nunatak_stateless::link::{nunatak_stateless::link::Session}::fourth]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Session.fourth (self : link.Session) : Result Std.Usize := do
  let i ← Array.index_usize self.roles 0#usize
  let i1 ← 6#usize - i
  let i2 ← Array.index_usize self.roles 1#usize
  let i3 ← i1 - i2
  let i4 ← Array.index_usize self.roles 2#usize
  i3 - i4

/-- [nunatak_stateless::link::link_label]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.link_label
  (v : Array Std.U8 64#usize) («from» : Std.Usize) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice v)
  let label ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let i ← lift (UScalar.cast .U32 «from»)
  let label1 ← code.number label i
  let i1 ← lift (UScalar.cast .U32 «to»)
  code.number label1 i1

/-- [nunatak_stateless::link::link_mac]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.link_mac
  (pair : Array Std.U8 32#usize) (label : Slice Std.U8)
  (encrypted : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let input ← code.fixed (alloc.vec.Vec.new Std.U8) label
  let input1 ← code.string input encrypted
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 108#u8, 105#u8, 110#u8, 107#u8 ]))
  let s1 := alloc.vec.Vec.deref input1
  oracle.mac pair s s1

/-- [nunatak_stateless::link::encrypt]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.encrypt_loop.body
  (plain : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize plain i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i
    let i3 ← lift (i2 ^^^ i1)
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [nunatak_stateless::link::encrypt]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.encrypt_loop
  (iter : core.ops.range.Range Std.Usize) (plain : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.encrypt_loop.body plain iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::encrypt]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.encrypt
  (pair : Array Std.U8 32#usize) (v : Array Std.U8 64#usize)
  («from» : Std.Usize) («to» : Std.Usize) (plain : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let label ← link.link_label v «from» «to»
  let s ← lift (Array.to_slice (Array.make 3#usize [ 112#u8, 97#u8, 100#u8 ]))
  let s1 := alloc.vec.Vec.deref label
  let pad ← oracle.prf pair s s1
  let i := Slice.len plain
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze pad s2
  let i1 := Slice.len plain
  let out1 := deref_mut_back s3
  let out2 ← link.encrypt_loop { start := 0#usize, «end» := i1 } plain out1
  let s4 := alloc.vec.Vec.deref label
  let s5 := alloc.vec.Vec.deref out2
  let tag ← link.link_mac pair s4 s5
  let s6 ← lift (Array.to_slice tag)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s6
  let s7 := alloc.vec.Vec.deref out3
  ct.open_slice core.marker.CopyU8 s7
  ok out3

/-- [nunatak_stateless::link::decrypt]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.decrypt_loop0.body
  (encrypted : Slice Std.U8) (n : Std.Usize) (tag : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (diff : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done diff)
  | some i =>
    let i1 ← Array.index_usize tag i
    let i2 ← n + i
    let i3 ← Slice.index_usize encrypted i2
    let i4 ← lift (i1 ^^^ i3)
    let diff1 ← lift (diff ||| i4)
    ok (cont (iter1, diff1))

/-- [nunatak_stateless::link::decrypt]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.decrypt_loop0
  (iter : core.ops.range.Range Std.Usize) (encrypted : Slice Std.U8)
  (n : Std.Usize) (tag : Array Std.U8 32#usize) (diff : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, diff1) => link.decrypt_loop0.body encrypted n tag iter1 diff1)
    (iter, diff)

/-- [nunatak_stateless::link::decrypt]: loop body 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.decrypt_loop1.body
  (encrypted : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize encrypted i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i
    let i3 ← lift (i2 ^^^ i1)
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [nunatak_stateless::link::decrypt]: loop 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.decrypt_loop1
  (iter : core.ops.range.Range Std.Usize) (encrypted : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.decrypt_loop1.body encrypted iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::decrypt]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.decrypt
  (pair : Array Std.U8 32#usize) (v : Array Std.U8 64#usize)
  («from» : Std.Usize) («to» : Std.Usize) (encrypted : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len encrypted
  if i < link.MAC_BYTES
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len encrypted
    let n ← i1 - link.MAC_BYTES
    let label ← link.link_label v «from» «to»
    let s := alloc.vec.Vec.deref label
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) encrypted
        { «end» := n }
    let tag ← link.link_mac pair s s1
    let diff ←
      link.decrypt_loop0 { start := 0#usize, «end» := link.MAC_BYTES }
        encrypted n tag 0#u8
    let b ← ct.open core.core.marker.CopyBool (diff != 0#u8)
    if b
    then ok (core.result.Result.Err Abort.Link)
    else
      let s2 ←
        lift (Array.to_slice (Array.make 3#usize [ 112#u8, 97#u8, 100#u8 ]))
      let s3 := alloc.vec.Vec.deref label
      let pad ← oracle.prf pair s2 s3
      let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 n
      let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let (_, s5) ← mldsa.keccak.Stream.squeeze pad s4
      let out1 := deref_mut_back s5
      let out2 ←
        link.decrypt_loop1 { start := 0#usize, «end» := n } encrypted out1
      ok (core.result.Result.Ok out2)

/-- [nunatak_stateless::link::encrypt_named]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.encrypt_named
  (pair : Array Std.U8 32#usize) («name» : Array Std.U8 64#usize)
  (v : Array Std.U8 64#usize) («from» : Std.Usize) («to» : Std.Usize)
  (plain : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let encrypted ← link.encrypt pair v «from» «to» plain
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 «name»
      link.UNNAMED
  if b
  then ok encrypted
  else
    let s ← lift (Array.to_slice «name»)
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let s1 := alloc.vec.Vec.deref encrypted
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [nunatak_stateless::link::decrypt_named]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.decrypt_named
  (pair : Array Std.U8 32#usize) («name» : Array Std.U8 64#usize)
  (v : Array Std.U8 64#usize) («from» : Std.Usize) («to» : Std.Usize)
  (message : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 «name»
      link.UNNAMED
  if b
  then link.decrypt pair v «from» «to» message
  else
    let i := Slice.len message
    if i < link.NAME_BYTES
    then ok (core.result.Result.Err Abort.Link)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
          { «end» := link.NAME_BYTES }
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) «name» ()
      let b1 ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s s1
      if b1
      then ok (core.result.Result.Err Abort.Link)
      else
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
            { start := link.NAME_BYTES }
        link.decrypt pair v «from» «to» s2

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Delivery}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Delivery.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Delivery := {
}

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Delivery> for nunatak_stateless::link::Delivery}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Delivery.Insts.CoreCmpPartialEqDelivery.eq
  (self : link.Delivery) (other : link.Delivery) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq
      (core.option.Option.Insts.CoreCmpPartialEqOption (core.cmp.PartialEqVec
      core.cmp.PartialEqU8)) self.inbox other.inbox
  if b
  then
    core.array.equality.PartialEqArray.eq
      (core.option.Option.Insts.CoreCmpPartialEqOption
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8))
      self.slots other.slots
  else ok false

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Delivery> for nunatak_stateless::link::Delivery}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Delivery.Insts.CoreCmpPartialEqDelivery : core.cmp.PartialEq
  link.Delivery link.Delivery := {
  eq := link.Delivery.Insts.CoreCmpPartialEqDelivery.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Delivery.Insts.CoreCmpPartialEqDelivery
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Delivery}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Delivery.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Delivery) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Delivery}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Delivery.Insts.CoreCmpEq : core.cmp.Eq link.Delivery := {
  partialEqInst := link.Delivery.Insts.CoreCmpPartialEqDelivery
  assert_fields_are_eq := link.Delivery.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::link::SESSION_CAP]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.link.SESSION_CAP : Result Std.Usize := 1#usize <<< 17#i32

/-- [nunatak_stateless::link::read_slot]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_slot
  (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (slots : Array (Option (Array Std.U8 64#usize)) 6#usize) (i : Std.Usize) :
  Result ((core.result.Result Unit Abort) × Std.Usize × (Array (Option (Array
    Std.U8 64#usize)) 6#usize))
  := do
  let (r, at1) ← link.read_byte bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar =>
      let slots1 ← Array.update slots i none
      ok (core.result.Result.Ok (), at1, slots1)
    | 1#uscalar =>
      let (r1, at2) ← link.read_view bytes1 at1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let slots1 ← Array.update slots i (some val1)
        ok (core.result.Result.Ok (), at2, slots1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, at2, slots)
    | _ => ok (core.result.Result.Err Abort.Malformed, at1, slots)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, at1, slots)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Delivery}::decode]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Delivery.decode_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (slots : Array (Option (Array Std.U8 64#usize)) 6#usize)
  (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Array
    (Option (Array Std.U8 64#usize)) 6#usize) × Bool × Abort) (Std.Usize ×
    (Array (Option (Array Std.U8 64#usize)) 6#usize) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», slots, ok1, why))
  | some i =>
    if ok1
    then
      let (step, at1, slots1) ← link.read_slot bytes1 «at» slots i
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, at1, slots1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, at1, slots1, false, e))
    else ok (cont (iter1, «at», slots, false, why))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Delivery}::decode]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Delivery.decode_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) (slots : Array (Option (Array Std.U8 64#usize)) 6#usize)
  (ok1 : Bool) (why : Abort) :
  Result (Std.Usize × (Array (Option (Array Std.U8 64#usize)) 6#usize) × Bool ×
    Abort)
  := do
  loop
    (fun (iter1, at1, slots1, ok2, why1) => link.Delivery.decode_loop.body
      bytes1 iter1 at1 slots1 ok2 why1)
    (iter, «at», slots, ok1, why)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Delivery}::decode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Delivery.decode
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result link.Delivery Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read_messages bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let slots := Array.repeat 6#usize none
    let (at2, slots1, ok1, why) ←
      link.Delivery.decode_loop { start := 0#usize, «end» := 6#usize } bytes1
        at1 slots true Abort.Malformed
    if ok1
    then ok (core.result.Result.Ok { inbox := val, slots := slots1 }, at2)
    else ok (core.result.Result.Err why, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Delivery (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Fact}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Fact.Insts.CoreCloneClone : core.clone.Clone link.Fact := {
  clone := link.Fact.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Fact}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Fact.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Fact := {
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Fact> for nunatak_stateless::link::Fact}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Fact.Insts.CoreCmpPartialEqFact : core.cmp.PartialEq link.Fact
  link.Fact := {
  eq := link.Fact.Insts.CoreCmpPartialEqFact.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Fact.Insts.CoreCmpPartialEqFact
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Fact}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Fact.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Fact) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Fact}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Fact.Insts.CoreCmpEq : core.cmp.Eq link.Fact := {
  partialEqInst := link.Fact.Insts.CoreCmpPartialEqFact
  assert_fields_are_eq := link.Fact.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::link::fact_code]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.fact_code
  (kd : Array Std.U8 64#usize) (mu : Array Std.U8 64#usize) (fact : link.Fact)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice kd)
  let input ← code.fixed (alloc.vec.Vec.new Std.U8) s
  let s1 ← lift (Array.to_slice mu)
  let input1 ← code.fixed input s1
  let v ← link.Fact.encode fact
  let s2 := alloc.vec.Vec.deref v
  code.string input1 s2

/-- [nunatak_stateless::link::cookie]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.cookie
  (key : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) (fact : link.Fact) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 111#u8, 107#u8, 105#u8, 101#u8 ]))
  let v ← link.fact_code kd mu fact
  let s1 := alloc.vec.Vec.deref v
  oracle.mac key s s1

/-- [nunatak_stateless::link::directed]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.directed
  (pair : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) («from» : Std.Usize) («to» : Std.Usize)
  (fact : link.Fact) :
  Result (Array Std.U8 32#usize)
  := do
  let input ← link.fact_code kd mu fact
  let i ← lift (UScalar.cast .U32 «from»)
  let input1 ← code.number input i
  let i1 ← lift (UScalar.cast .U32 «to»)
  let input2 ← code.number input1 i1
  let s ←
    lift (Array.to_slice (Array.make 4#usize [ 102#u8, 97#u8, 99#u8, 116#u8 ]))
  let s1 := alloc.vec.Vec.deref input2
  oracle.mac pair s s1

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Proof}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Proof.Insts.CoreCloneClone : core.clone.Clone link.Proof := {
  clone := link.Proof.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Proof}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Proof.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Proof := {
}

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Proof> for nunatak_stateless::link::Proof}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Proof.Insts.CoreCmpPartialEqProof.eq
  (self : link.Proof) (other : link.Proof) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | link.Proof.Cookie __self_0 =>
      match other with
      | link.Proof.Cookie __arg1_0 =>
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | link.Proof.Pair _ _ => fail panic
    | link.Proof.Pair __self_0 __self_1 =>
      match other with
      | link.Proof.Cookie _ => fail panic
      | link.Proof.Pair __arg1_0 __arg1_1 =>
        let b ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 __self_0
            __arg1_0
        if b
        then
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 __self_1
            __arg1_1
        else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Proof> for nunatak_stateless::link::Proof}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Proof.Insts.CoreCmpPartialEqProof : core.cmp.PartialEq link.Proof
  link.Proof := {
  eq := link.Proof.Insts.CoreCmpPartialEqProof.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Proof.Insts.CoreCmpPartialEqProof
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Proof}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Proof.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Proof) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Proof}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Proof.Insts.CoreCmpEq : core.cmp.Eq link.Proof := {
  partialEqInst := link.Proof.Insts.CoreCmpPartialEqProof
  assert_fields_are_eq := link.Proof.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Given}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Given.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Given := {
}

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Given> for nunatak_stateless::link::Given}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Given.Insts.CoreCmpPartialEqGiven.eq
  (self : link.Given) (other : link.Given) : Result Bool := do
  let b ← link.Fact.Insts.CoreCmpPartialEqFact.eq self.fact other.fact
  if b
  then link.Proof.Insts.CoreCmpPartialEqProof.eq self.proof other.proof
  else ok false

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Given> for nunatak_stateless::link::Given}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Given.Insts.CoreCmpPartialEqGiven : core.cmp.PartialEq link.Given
  link.Given := {
  eq := link.Given.Insts.CoreCmpPartialEqGiven.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Given.Insts.CoreCmpPartialEqGiven
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Given}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Given.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Given) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Given}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Given.Insts.CoreCmpEq : core.cmp.Eq link.Given := {
  partialEqInst := link.Given.Insts.CoreCmpPartialEqGiven
  assert_fields_are_eq := link.Given.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::link::{nunatak_stateless::link::Given}::decode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Given.decode
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result link.Given Abort) × Std.Usize)
  := do
  let (r, at1) ← link.Fact.decode bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, at2) ← link.read_byte bytes1 at1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | 0#uscalar =>
        let (r2, at3) ← link.read_key bytes1 at2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok
            { fact := val, proof := (link.Proof.Cookie val2) }, at3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Given (core.convert.FromSame Abort) residual
          ok (r3, at3)
      | 1#uscalar =>
        let (r2, at3) ← link.read_key bytes1 at2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r3, at4) ← link.read_key bytes1 at3
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            ok (core.result.Result.Ok
              { fact := val, proof := (link.Proof.Pair val2 val3) }, at4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                link.Given (core.convert.FromSame Abort) residual
            ok (r4, at4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Given (core.convert.FromSame Abort) residual
          ok (r3, at3)
      | _ => ok (core.result.Result.Err Abort.Malformed, at2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.Given (core.convert.FromSame Abort) residual
      ok (r2, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Given (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Reported}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Reported.Insts.CoreCloneClone.clone
  (self : link.Reported) : Result link.Reported := do
  let f ← link.Fact.Insts.CoreCloneClone.clone self.fact
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.cookie
  let a1 ←
    core.array.CloneArray.clone (core.clone.CloneArray 32#usize
      core.clone.CloneU8) self.directed
  ok { fact := f, cookie := a, directed := a1 }

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Reported}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Reported.Insts.CoreCloneClone : core.clone.Clone link.Reported := {
  clone := link.Reported.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Reported}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Reported.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Reported := {
}

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Reported> for nunatak_stateless::link::Reported}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Reported.Insts.CoreCmpPartialEqReported.eq
  (self : link.Reported) (other : link.Reported) : Result Bool := do
  let b ← link.Fact.Insts.CoreCmpPartialEqFact.eq self.fact other.fact
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.cookie
        other.cookie
    if b1
    then
      core.array.equality.PartialEqArray.eq (Array.Insts.CoreCmpPartialEqArray
        32#usize core.cmp.PartialEqU8) self.directed other.directed
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Reported> for nunatak_stateless::link::Reported}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Reported.Insts.CoreCmpPartialEqReported : core.cmp.PartialEq
  link.Reported link.Reported := {
  eq := link.Reported.Insts.CoreCmpPartialEqReported.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Reported.Insts.CoreCmpPartialEqReported
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Reported}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Reported.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Reported) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Reported}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Reported.Insts.CoreCmpEq : core.cmp.Eq link.Reported := {
  partialEqInst := link.Reported.Insts.CoreCmpPartialEqReported
  assert_fields_are_eq := link.Reported.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Request}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Request.Insts.CoreCloneClone.clone
  (self : link.Request) : Result link.Request := do
  match self with
  | link.Request.Start __self_0 __self_1 =>
    let s ← link.Session.Insts.CoreCloneClone.clone __self_0
    let v ← alloc.vec.CloneVec.clone link.Given.Insts.CoreCloneClone __self_1
    ok (link.Request.Start s v)
  | link.Request.Next __self_0 __self_1 =>
    let a ← core.array.CloneArray.clone core.clone.CloneU8 __self_0
    let d ← link.Delivery.Insts.CoreCloneClone.clone __self_1
    ok (link.Request.Next a d)
  | link.Request.Replay __self_0 __self_1 __self_2 =>
    let s ← link.Session.Insts.CoreCloneClone.clone __self_0
    let v ← alloc.vec.CloneVec.clone link.Given.Insts.CoreCloneClone __self_1
    let v1 ←
      alloc.vec.CloneVec.clone link.Delivery.Insts.CoreCloneClone __self_2
    ok (link.Request.Replay s v v1)

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Request}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Request.Insts.CoreCloneClone : core.clone.Clone link.Request := {
  clone := link.Request.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Request}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Request.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Request := {
}

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Request> for nunatak_stateless::link::Request}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Request.Insts.CoreCmpPartialEqRequest.eq
  (self : link.Request) (other : link.Request) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | link.Request.Start __self_0 __self_1 =>
      match other with
      | link.Request.Start __arg1_0 __arg1_1 =>
        let b ← link.Session.Insts.CoreCmpPartialEqSession.eq __self_0 __arg1_0
        if b
        then
          alloc.vec.partial_eq.PartialEqVec.eq
            link.Given.Insts.CoreCmpPartialEqGiven __self_1 __arg1_1
        else ok false
      | link.Request.Next _ _ => fail panic
      | link.Request.Replay _ _ _ => fail panic
    | link.Request.Next __self_0 __self_1 =>
      match other with
      | link.Request.Start _ _ => fail panic
      | link.Request.Next __arg1_0 __arg1_1 =>
        let b ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 __self_0
            __arg1_0
        if b
        then link.Delivery.Insts.CoreCmpPartialEqDelivery.eq __self_1 __arg1_1
        else ok false
      | link.Request.Replay _ _ _ => fail panic
    | link.Request.Replay __self_0 __self_1 __self_2 =>
      match other with
      | link.Request.Start _ _ => fail panic
      | link.Request.Next _ _ => fail panic
      | link.Request.Replay __arg1_0 __arg1_1 __arg1_2 =>
        let b ← link.Session.Insts.CoreCmpPartialEqSession.eq __self_0 __arg1_0
        if b
        then
          let b1 ←
            alloc.vec.partial_eq.PartialEqVec.eq
              link.Given.Insts.CoreCmpPartialEqGiven __self_1 __arg1_1
          if b1
          then
            alloc.vec.partial_eq.PartialEqVec.eq
              link.Delivery.Insts.CoreCmpPartialEqDelivery __self_2 __arg1_2
          else ok false
        else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Request> for nunatak_stateless::link::Request}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Request.Insts.CoreCmpPartialEqRequest : core.cmp.PartialEq
  link.Request link.Request := {
  eq := link.Request.Insts.CoreCmpPartialEqRequest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Request.Insts.CoreCmpPartialEqRequest
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Request}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Request.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Request) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Request}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Request.Insts.CoreCmpEq : core.cmp.Eq link.Request := {
  partialEqInst := link.Request.Insts.CoreCmpPartialEqRequest
  assert_fields_are_eq := link.Request.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::link::FACTS_CAP]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.link.FACTS_CAP : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize params.LIMIT)
  5#usize * i

/-- [nunatak_stateless::link::ROUNDS_CAP]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.link.ROUNDS_CAP : Std.Usize := 12#usize

/-- [nunatak_stateless::link::read_session]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_session
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result link.Session Abort) × Std.Usize)
  := do
  let i ← link.SESSION_CAP
  let (r, at1) ← link.read_string bytes1 «at» i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, place) ← link.Session.decode val 0#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 := Slice.len val
      if place != i1
      then ok (core.result.Result.Err Abort.Malformed, at1)
      else ok (core.result.Result.Ok val1, at1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.Session (core.convert.FromSame Abort) residual
      ok (r2, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Session (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::read_given]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_given
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (out : alloc.vec.Vec link.Given) :
  Result ((core.result.Result Unit Abort) × Std.Usize × (alloc.vec.Vec
    link.Given))
  := do
  let (r, at1) ← link.Given.decode bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out1 ← alloc.vec.Vec.push out val
    ok (core.result.Result.Ok (), at1, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, at1, out)

/-- [nunatak_stateless::link::read_givens]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.read_givens_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (out : alloc.vec.Vec link.Given) (ok1 : Bool)
  (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec link.Given) × Bool × Abort) (Std.Usize × (alloc.vec.Vec
    link.Given) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», out, ok1, why))
  | some _ =>
    if ok1
    then
      let (step, at1, out1) ← link.read_given bytes1 «at» out
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, at1, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, at1, out1, false, e))
    else ok (cont (iter1, «at», out, false, why))

/-- [nunatak_stateless::link::read_givens]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.read_givens_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec link.Given) (ok1 : Bool)
  (why : Abort) :
  Result (Std.Usize × (alloc.vec.Vec link.Given) × Bool × Abort)
  := do
  loop
    (fun (iter1, at1, out1, ok2, why1) => link.read_givens_loop.body bytes1
      iter1 at1 out1 ok2 why1)
    (iter, «at», out, ok1, why)

/-- [nunatak_stateless::link::read_givens]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_givens
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec link.Given) Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read_u32 bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    let i ← link.FACTS_CAP
    if n > i
    then ok (core.result.Result.Err Abort.Malformed, at1)
    else
      let out := alloc.vec.Vec.with_capacity link.Given n
      let (at2, out1, ok1, why) ←
        link.read_givens_loop { start := 0#usize, «end» := n } bytes1 at1 out
          true Abort.Malformed
      if ok1
      then ok (core.result.Result.Ok out1, at2)
      else ok (core.result.Result.Err why, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec link.Given) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::read_delivery]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_delivery
  (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec link.Delivery) :
  Result ((core.result.Result Unit Abort) × Std.Usize × (alloc.vec.Vec
    link.Delivery))
  := do
  let (r, at1) ← link.Delivery.decode bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out1 ← alloc.vec.Vec.push out val
    ok (core.result.Result.Ok (), at1, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, at1, out)

/-- [nunatak_stateless::link::read_deliveries]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.read_deliveries_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) (out : alloc.vec.Vec link.Delivery) (ok1 : Bool)
  (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec link.Delivery) × Bool × Abort) (Std.Usize × (alloc.vec.Vec
    link.Delivery) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», out, ok1, why))
  | some _ =>
    if ok1
    then
      let (step, at1, out1) ← link.read_delivery bytes1 «at» out
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, at1, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, at1, out1, false, e))
    else ok (cont (iter1, «at», out, false, why))

/-- [nunatak_stateless::link::read_deliveries]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.read_deliveries_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec link.Delivery) (ok1 : Bool)
  (why : Abort) :
  Result (Std.Usize × (alloc.vec.Vec link.Delivery) × Bool × Abort)
  := do
  loop
    (fun (iter1, at1, out1, ok2, why1) => link.read_deliveries_loop.body bytes1
      iter1 at1 out1 ok2 why1)
    (iter, «at», out, ok1, why)

/-- [nunatak_stateless::link::read_deliveries]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_deliveries
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec link.Delivery) Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read_u32 bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← lift (UScalar.cast .Usize val)
    if n > link.ROUNDS_CAP
    then ok (core.result.Result.Err Abort.Malformed, at1)
    else
      let out := alloc.vec.Vec.with_capacity link.Delivery n
      let (at2, out1, ok1, why) ←
        link.read_deliveries_loop { start := 0#usize, «end» := n } bytes1 at1
          out true Abort.Malformed
      if ok1
      then ok (core.result.Result.Ok out1, at2)
      else ok (core.result.Result.Err why, at2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec link.Delivery) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::read_request]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_request
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result link.Request Abort) × Std.Usize)
  := do
  let (r, at1) ← link.read_byte bytes1 «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar =>
      let (r1, at2) ← link.read_session bytes1 at1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r2, at3) ← link.read_givens bytes1 at2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (link.Request.Start val1 val2), at3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Request (core.convert.FromSame Abort) residual
          ok (r3, at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Request (core.convert.FromSame Abort) residual
        ok (r2, at2)
    | 1#uscalar =>
      let (r1, at2) ← link.read_view bytes1 at1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r2, at3) ← link.Delivery.decode bytes1 at2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (link.Request.Next val1 val2), at3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Request (core.convert.FromSame Abort) residual
          ok (r3, at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Request (core.convert.FromSame Abort) residual
        ok (r2, at2)
    | 2#uscalar =>
      let (r1, at2) ← link.read_session bytes1 at1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r2, at3) ← link.read_givens bytes1 at2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (r3, at4) ← link.read_deliveries bytes1 at3
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            ok (core.result.Result.Ok (link.Request.Replay val1 val2 val3),
              at4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                link.Request (core.convert.FromSame Abort) residual
            ok (r4, at4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.Request (core.convert.FromSame Abort) residual
          ok (r3, at3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.Request (core.convert.FromSame Abort) residual
        ok (r2, at2)
    | _ => ok (core.result.Result.Err Abort.Malformed, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Request (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Request}::decode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Request.decode
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result link.Request Abort)
  := do
  let (r, «at») ← link.read_key bytes1 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, at1) ← link.read_request bytes1 «at»
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len bytes1
      if at1 != i
      then ok (core.result.Result.Err Abort.Malformed)
      else ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Request (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      link.Request (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Reply}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Reply.Insts.CoreCloneClone.clone
  (self : link.Reply) : Result link.Reply := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.answers
  let a1 ←
    core.array.CloneArray.clone (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec core.clone.CloneU8)) self.out
  let v ←
    alloc.vec.CloneVec.clone link.Reported.Insts.CoreCloneClone self.report
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneallocvecVec
      core.clone.CloneU8) self.signature
  let b ← lift (core.clone.impls.CloneBool.clone self.done)
  ok { answers := a, out := a1, report := v, signature := o, done := b }

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Reply}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Reply.Insts.CoreCloneClone : core.clone.Clone link.Reply := {
  clone := link.Reply.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Reply}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Reply.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Reply := {
}

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Reply> for nunatak_stateless::link::Reply}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Reply.Insts.CoreCmpPartialEqReply.eq
  (self : link.Reply) (other : link.Reply) : Result Bool := do
  if self.done = other.done
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.answers
        other.answers
    if b
    then
      let b1 ←
        core.array.equality.PartialEqArray.eq
          (core.option.Option.Insts.CoreCmpPartialEqOption
          (core.cmp.PartialEqVec core.cmp.PartialEqU8)) self.out other.out
      if b1
      then
        let b2 ←
          alloc.vec.partial_eq.PartialEqVec.eq
            link.Reported.Insts.CoreCmpPartialEqReported self.report
            other.report
        if b2
        then
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            (core.cmp.PartialEqVec core.cmp.PartialEqU8) self.signature
            other.signature
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Reply> for nunatak_stateless::link::Reply}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Reply.Insts.CoreCmpPartialEqReply : core.cmp.PartialEq link.Reply
  link.Reply := {
  eq := link.Reply.Insts.CoreCmpPartialEqReply.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Reply.Insts.CoreCmpPartialEqReply
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Reply}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Reply.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Reply) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Reply}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Reply.Insts.CoreCmpEq : core.cmp.Eq link.Reply := {
  partialEqInst := link.Reply.Insts.CoreCmpPartialEqReply
  assert_fields_are_eq := link.Reply.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::link::{impl core::default::Default for nunatak_stateless::link::Reply}::default]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Reply.Insts.CoreDefaultDefault.default : Result link.Reply := do
  let a := Array.repeat 64#usize 0#u8
  ok
    {
      answers := a,
      out := (Array.make 3#usize [ none, none, none ]),
      report := (alloc.vec.Vec.new link.Reported),
      signature := none,
      done := false
    }

/-- Trait implementation: [nunatak_stateless::link::{impl core::default::Default for nunatak_stateless::link::Reply}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Reply.Insts.CoreDefaultDefault : core.default.Default link.Reply := {
  default := link.Reply.Insts.CoreDefaultDefault.default
}

/-- [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Stop}::clone]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Stop.Insts.CoreCloneClone.clone
  (self : link.Stop) : Result link.Stop := do
  ok self

/-- Trait implementation: [nunatak_stateless::link::{impl core::clone::Clone for nunatak_stateless::link::Stop}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Stop.Insts.CoreCloneClone : core.clone.Clone link.Stop := {
  clone := link.Stop.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::Copy for nunatak_stateless::link::Stop}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Stop.Insts.CoreMarkerCopy : core.marker.Copy link.Stop := {
  cloneInst := link.Stop.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::link::{impl core::marker::StructuralPartialEq for nunatak_stateless::link::Stop}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Stop.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq link.Stop := {
}

/-- [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Stop> for nunatak_stateless::link::Stop}::eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Stop.Insts.CoreCmpPartialEqStop.eq
  (self : link.Stop) (other : link.Stop) : Result Bool := do
  let b ← Abort.Insts.CoreCmpPartialEqAbort.eq self.reason other.reason
  if b
  then
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.answers
      other.answers
  else ok false

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::PartialEq<nunatak_stateless::link::Stop> for nunatak_stateless::link::Stop}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
impl_def link.Stop.Insts.CoreCmpPartialEqStop : core.cmp.PartialEq link.Stop
  link.Stop := {
  eq := link.Stop.Insts.CoreCmpPartialEqStop.eq
  ne := core.cmp.PartialEq.ne.trait_default
    link.Stop.Insts.CoreCmpPartialEqStop
}

/-- [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Stop}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Stop.Insts.CoreCmpEq.assert_fields_are_eq
  (self : link.Stop) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::link::{impl core::cmp::Eq for nunatak_stateless::link::Stop}]
    Source: 'nunatak-stateless/src/link.rs' -/
@[reducible]
def _root_.nunatak_stateless.link.Stop.Insts.CoreCmpEq : core.cmp.Eq link.Stop := {
  partialEqInst := link.Stop.Insts.CoreCmpPartialEqStop
  assert_fields_are_eq := link.Stop.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::link::STOP_BYTES]
    Source: 'nunatak-stateless/src/link.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.link.STOP_BYTES : Std.Usize := 65#usize

/-- [nunatak_stateless::link::{nunatak_stateless::link::Stop}::encode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Stop.encode (self : link.Stop) : Result (alloc.vec.Vec Std.U8) := do
  let out := alloc.vec.Vec.with_capacity Std.U8 link.STOP_BYTES
  let i := read_discriminant self.reason
  let i1 ← lift (IScalar.hcast .U8 i)
  let out1 ← alloc.vec.Vec.push out i1
  let s ← lift (Array.to_slice self.answers)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

/-- [nunatak_stateless::link::reason_of]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.reason_of
  (code1 : Std.U8) : Result (core.result.Result Abort Abort) := do
  match code1 with
  | 0#uscalar => ok (core.result.Result.Ok Abort.Malformed)
  | 1#uscalar => ok (core.result.Result.Ok Abort.Order)
  | 2#uscalar => ok (core.result.Result.Ok Abort.Link)
  | 3#uscalar => ok (core.result.Result.Ok Abort.Fact)
  | 4#uscalar => ok (core.result.Result.Ok Abort.Proof)
  | 5#uscalar => ok (core.result.Result.Ok Abort.Tag)
  | 6#uscalar => ok (core.result.Result.Ok Abort.Claim)
  | 7#uscalar => ok (core.result.Result.Ok Abort.Verify)
  | 8#uscalar => ok (core.result.Result.Ok Abort.Cache)
  | 9#uscalar => ok (core.result.Result.Ok Abort.Key)
  | 10#uscalar => ok (core.result.Result.Ok Abort.Unapproved)
  | _ => ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Stop}::decode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Stop.decode
  (bytes1 : Slice Std.U8) : Result (core.result.Result link.Stop Abort) := do
  let (r, «at») ← link.read_byte bytes1 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← link.reason_of val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, at1) ← link.read_view bytes1 «at»
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i := Slice.len bytes1
        if at1 != i
        then ok (core.result.Result.Err Abort.Malformed)
        else ok (core.result.Result.Ok { reason := val1, answers := val2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.Stop (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.Stop (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      link.Stop (core.convert.FromSame Abort) residual

/-- [nunatak_stateless::link::{nunatak_stateless::link::Reply}::encode]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Reply.encode_loop0.body
  (a : Array (Option (alloc.vec.Vec Std.U8)) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ← Array.index_usize a i
    match o1 with
    | none => let out1 ← alloc.vec.Vec.push out 0#u8
              ok (cont (iter1, out1))
    | some m =>
      let out1 ← alloc.vec.Vec.push out 1#u8
      let s := alloc.vec.Vec.deref m
      let out2 ← link.put_string out1 s
      ok (cont (iter1, out2))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Reply}::encode]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Reply.encode_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Option (alloc.vec.Vec Std.U8)) 3#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.Reply.encode_loop0.body a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Reply}::encode]: loop body 2:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Reply.encode_loop1_loop0.body
  (v : alloc.vec.Vec link.Reported) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Reported)
        v i
    let a ← Array.index_usize r.directed p
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Reply}::encode]: loop 2:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Reply.encode_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec link.Reported)
  (out : alloc.vec.Vec Std.U8) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.Reply.encode_loop1_loop0.body v i iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Reply}::encode]: loop body 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.Reply.encode_loop1.body
  (v : alloc.vec.Vec link.Reported) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Reported)
        v i
    let v1 ← link.Fact.encode r.fact
    let s := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice link.Reported)
        v i
    let s1 ← lift (Array.to_slice r1.cookie)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let out3 ←
      link.Reply.encode_loop1_loop0
        { start := 0#usize, «end» := params.PARTIES } v out2 i
    ok (cont (iter1, out3))

/-- [nunatak_stateless::link::{nunatak_stateless::link::Reply}::encode]: loop 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.Reply.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec link.Reported)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.Reply.encode_loop1.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::{nunatak_stateless::link::Reply}::encode]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.Reply.encode (self : link.Reply) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.answers)
  let out ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
      Std.U8) s
  let out1 ←
    link.Reply.encode_loop0 { start := 0#usize, «end» := 3#usize } self.out out
  let i := alloc.vec.Vec.len self.report
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s1 ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let i2 := alloc.vec.Vec.len self.report
  let out3 ←
    link.Reply.encode_loop1 { start := 0#usize, «end» := i2 } self.report out2
  let out4 ←
    match self.signature with
    | none => alloc.vec.Vec.push out3 0#u8
    | some s2 =>
      do
      let out5 ← alloc.vec.Vec.push out3 1#u8
      let s3 := alloc.vec.Vec.deref s2
      link.put_string out5 s3
  let i3 ← lift (UScalar.cast_fromBool .U8 self.done)
  alloc.vec.Vec.push out4 i3

/-- [nunatak_stateless::link::pack]: loop body 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.pack_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (acc : Std.U64) («have» : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
    ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32))
  := do
  if «have» >= 8#u32
  then
    let i ← lift (UScalar.cast .U8 acc)
    let out1 ← alloc.vec.Vec.push out i
    let acc1 ← acc >>> 8#i32
    let have1 ← «have» - 8#u32
    ok (cont (out1, acc1, have1))
  else ok (done (out, acc, «have»))

/-- [nunatak_stateless::link::pack]: loop 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.pack_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (acc : Std.U64) («have» : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
  := do
  loop
    (fun (out1, acc1, have1) => link.pack_loop0_loop0.body out1 acc1 have1)
    (out, acc, «have»)

/-- [nunatak_stateless::link::pack]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.pack_loop0.body
  (values : Slice Std.U32) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (acc : Std.U64) («have» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.U32) ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, acc, «have»))
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< «have»
    let acc1 ← lift (acc ||| i3)
    let have1 ← «have» + bits
    let (out1, acc2, have2) ← link.pack_loop0_loop0 out acc1 have1
    ok (cont (iter1, out1, acc2, have2))

/-- [nunatak_stateless::link::pack]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.pack_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (bits : Std.U32) (out : alloc.vec.Vec Std.U8) (acc : Std.U64)
  («have» : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
  := do
  loop
    (fun (iter1, out1, acc1, have1) => link.pack_loop0.body values bits iter1
      out1 acc1 have1)
    (iter, out, acc, «have»)

/-- [nunatak_stateless::link::pack]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.pack
  (values : Slice Std.U32) (bits : Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let (out1, acc, «have») ←
    link.pack_loop0 { start := 0#usize, «end» := i } values bits out 0#u64
      0#u32
  if «have» > 0#u32
  then let i1 ← lift (UScalar.cast .U8 acc)
       alloc.vec.Vec.push out1 i1
  else ok out1

/-- [nunatak_stateless::link::packed_len]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.packed_len
  (count : Std.Usize) (bits : Std.U32) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize bits)
  let i1 ← count * i
  core.num.Usize.div_ceil i1 8#usize

/-- [nunatak_stateless::link::unpacked]: loop body 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.unpacked_loop0_loop0.body
  (packed : Slice Std.U8) (bits : Std.U32) (acc : Std.U64) («have» : Std.U32)
  (next : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.U32 × Std.Usize) (Std.U64 × Std.U32 ×
    Std.Usize))
  := do
  if «have» < bits
  then
    let i ← Slice.index_usize packed next
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< «have»
    let acc1 ← lift (acc ||| i2)
    let next1 ← next + 1#usize
    let have1 ← «have» + 8#u32
    ok (cont (acc1, have1, next1))
  else ok (done (acc, «have», next))

/-- [nunatak_stateless::link::unpacked]: loop 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.unpacked_loop0_loop0
  (packed : Slice Std.U8) (bits : Std.U32) (acc : Std.U64) («have» : Std.U32)
  (next : Std.Usize) :
  Result (Std.U64 × Std.U32 × Std.Usize)
  := do
  loop
    (fun (acc1, have1, next1) => link.unpacked_loop0_loop0.body packed bits
      acc1 have1 next1)
    (acc, «have», next)

/-- [nunatak_stateless::link::unpacked]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.unpacked_loop0.body
  (packed : Slice Std.U8) (bits : Std.U32) (mask : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (acc : Std.U64) («have» : Std.U32) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U64 × Std.U32 × Std.Usize) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (acc1, have1, next1) ←
      link.unpacked_loop0_loop0 packed bits acc «have» next
    let i1 ← lift (acc1 &&& mask)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i2 ← lift (UScalar.cast .U32 i1)
    let acc2 ← acc1 >>> bits
    let have2 ← have1 - bits
    let out1 := index_mut_back i2
    ok (cont (iter1, out1, acc2, have2, next1))

/-- [nunatak_stateless::link::unpacked]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.unpacked_loop0
  (iter : core.ops.range.Range Std.Usize) (packed : Slice Std.U8)
  (bits : Std.U32) (out : alloc.vec.Vec Std.U32) (acc : Std.U64)
  («have» : Std.U32) (next : Std.Usize) (mask : Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1, acc1, have1, next1) => link.unpacked_loop0.body packed
      bits mask iter1 out1 acc1 have1 next1)
    (iter, out, acc, «have», next)

/-- [nunatak_stateless::link::unpacked]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.unpacked
  (packed : Slice Std.U8) (count : Std.Usize) (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
  let i ← 1#u64 <<< bits
  let mask ← i - 1#u64
  link.unpacked_loop0 { start := 0#usize, «end» := count } packed bits out
    0#u64 0#u32 0#usize mask

/-- [nunatak_stateless::link::unpack]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.unpack
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize)
  (bits : Std.U32) :
  Result ((core.result.Result (alloc.vec.Vec Std.U32) Abort) × Std.Usize)
  := do
  let i ← link.packed_len count bits
  let (r, at1) ← link.read bytes1 «at» i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← link.unpacked val count bits
    ok (core.result.Result.Ok v, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::words_bytes]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.words_bytes_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize words i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::link::words_bytes]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.words_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => link.words_bytes_loop.body words iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::words_bytes]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.words_bytes
  (words : Slice Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len words
  link.words_bytes_loop { start := 0#usize, «end» := i } words out

/-- [nunatak_stateless::link::words_from]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.words_from_loop.body
  (packed : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) packed { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let b1 := to_slice_mut_back s2
    let i4 ← lift (core.num.U64.from_le_bytes b1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [nunatak_stateless::link::words_from]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.words_from_loop
  (iter : core.ops.range.Range Std.Usize) (packed : Slice Std.U8)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => link.words_from_loop.body packed iter1 out1)
    (iter, out)

/-- [nunatak_stateless::link::words_from]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.words_from
  (packed : Slice Std.U8) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  link.words_from_loop { start := 0#usize, «end» := count } packed out

/-- [nunatak_stateless::link::read_words]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.read_words
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) Abort) × Std.Usize)
  := do
  let i ← 8#usize * count
  let (r, at1) ← link.read bytes1 «at» i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← link.words_from val count
    ok (core.result.Result.Ok v, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U64) (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak_stateless::link::eta_mac]: loop body 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.eta_mac_loop0_loop0.body
  (data : Slice Std.U8) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (block : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done block)
  | some i =>
    let i1 ← 32#usize * b
    let i2 ← i1 + i
    let i3 := Slice.len data
    let i4 ←
      if i2 < i3
      then do
           let i5 ← 32#usize * b
           let i6 ← i5 + i
           Slice.index_usize data i6
      else ok 0#u8
    let a ← Array.update block i i4
    ok (cont (iter1, a))

/-- [nunatak_stateless::link::eta_mac]: loop 1:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.eta_mac_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (data : Slice Std.U8)
  (block : Array Std.U8 32#usize) (b : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, block1) => link.eta_mac_loop0_loop0.body data b iter1 block1)
    (iter, block)

/-- [nunatak_stateless::link::eta_mac]: loop body 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.link.eta_mac_loop0.body
  (data : Slice Std.U8) (delta : nunatak.field.Gf256)
  (iter : core.ops.range.Range Std.Usize) (sum : nunatak.field.Gf256)
  (block : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × nunatak.field.Gf256 ×
    (Array Std.U8 32#usize)) nunatak.field.Gf256)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let block1 ←
      link.eta_mac_loop0_loop0 { start := 0#usize, «end» := 32#usize } data
        block b
    let s ← lift (Array.to_slice block1)
    let o1 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes s
    let g ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.zero
    let g1 ← lift (core.option.Option.unwrap_or o1 g)
    let g2 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.add sum g1
    let sum1 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.mul g2 delta
    ok (cont (iter1, sum1, block1))

/-- [nunatak_stateless::link::eta_mac]: loop 0:
    Source: 'nunatak-stateless/src/link.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.link.eta_mac_loop0
  (iter : core.ops.range.Range Std.Usize) (data : Slice Std.U8)
  (delta : nunatak.field.Gf256) (sum : nunatak.field.Gf256)
  (block : Array Std.U8 32#usize) :
  Result nunatak.field.Gf256
  := do
  loop
    (fun (iter1, sum1, block1) => link.eta_mac_loop0.body data delta iter1 sum1
      block1)
    (iter, sum, block)

/-- [nunatak_stateless::link::eta_mac]:
    Source: 'nunatak-stateless/src/link.rs' -/
def _root_.nunatak_stateless.link.eta_mac
  (key : Array Std.U8 32#usize) (v : Array Std.U8 64#usize)
  (data : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        101#u8, 116#u8, 97#u8, 45#u8, 109#u8, 97#u8, 99#u8
        ]))
  let s1 ← lift (Array.to_slice v)
  let s2 ← oracle.prf key s s1
  let (delta, s3) ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.draw s2
  let (beta, _) ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.draw s3
  let sum ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.zero
  let i := Slice.len data
  let blocks ← core.num.Usize.div_ceil i 32#usize
  let block := Array.repeat 32#usize 0#u8
  let sum1 ←
    link.eta_mac_loop0 { start := 0#usize, «end» := blocks } data delta sum
      block
  let length := Array.repeat 32#usize 0#u8
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) length
      { «end» := 8#usize }
  let i1 := Slice.len data
  let i2 ← lift (UScalar.cast .U64 i1)
  let a ← lift (core.num.U64.to_le_bytes i2)
  let s5 ← lift (Array.to_slice a)
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
  let length1 := index_mut_back s6
  let s7 ← lift (Array.to_slice length1)
  let o ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes s7
  let g ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.zero
  let g1 ← lift (core.option.Option.unwrap_or o g)
  let g2 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.add sum1 g1
  let g3 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.mul g2 delta
  let sum2 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.add g3 beta
  let out := Array.repeat 32#usize 0#u8
  let (s8, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s9 ← nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes sum2 s8
  ok (to_slice_mut_back s9)

end nunatak_stateless
