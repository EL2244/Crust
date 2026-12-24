-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.CoreSrcArrayEquality
import Rust.SeedEngine.Funs.Hash
import Rust.SeedEngine.Funs.Keys
import Rust.SeedEngine.Funs.Sealed
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::name::{seed_engine::name::Salt}::draw]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Salt.draw
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize)
  (fresh : Array Std.U8 64#usize) :
  Result name.Salt
  := do
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice kid)
  let s2 ← lift (Array.to_slice keys1.name)
  let i ← lift (UScalar.cast .U8 keys1.me)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let bytes ← hash.digest (Rust.toStr "seed-engine/salt") s4
  let s5 ← lift (Array.to_slice fresh)
  let b ← keys.blank s5
  let setup1 ←
    if b
    then
      do
      let i1 ← Array.index_usize keys1.name 0#usize
      let i2 ← lift (i1 ^^^ 1#u8)
      Array.update keys1.name 0#usize i2
    else ok keys1.name
  let a ←
    ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) bytes
  ok { kid, setup := setup1, bytes := a, print := none }

/-- [seed_engine::name::{seed_engine::name::Salt}::sealed]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Salt.sealed
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize)
  (share : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result name.Salt Abort) × keys.Keys)
  := do
  let (o, keys2) ← sealed.Keys.next_salt keys1 kid share fresh
  let r ← core.option.Option.ok_or o Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← sealed.Keys.print keys2
    ok (core.result.Result.Ok
      { kid, setup := keys2.name, bytes := val, print := o1 }, keys2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        name.Salt (core.convert.FromSame Abort) residual
    ok (r1, keys2)

/-- [seed_engine::name::{seed_engine::name::Salt}::bytes]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Salt.impl.bytes
  (self : name.Salt) : Result (Array Std.U8 64#usize) := do
  ok self.bytes

/-- [seed_engine::name::key_name]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.key_name
  (last : Array Std.U8 64#usize) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice last)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  hash.digest (Rust.toStr "seed-engine/keyname") s1

/-- [seed_engine::name::item]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.item
  (rid : Array Std.U8 64#usize) (index : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice rid)
  let a ← lift (core.num.U16.to_le_bytes index)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  hash.digest (Rust.toStr "seed-engine/item") s2

/-- [seed_engine::name::run]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.run (request : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ request ]))
  hash.digest (Rust.toStr "seed-engine/run") s

/-- [seed_engine::name::HEAD]
    Source: 'seed-engine/src/name.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.name.HEAD : Std.Usize := 140#usize

/-- [seed_engine::name::number]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.number (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U32 := do
  let i ← Slice.index_usize b «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize b i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize b i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize b i5
  ok (core.num.U32.from_le_bytes (Array.make 4#usize [ i, i2, i4, i6 ]))

/-- [seed_engine::name::digest]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.digest
  (b : Slice Std.U8) («at» : Std.Usize) : Result (Array Std.U8 64#usize) := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + 64#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [seed_engine::name::{impl core::clone::Clone for seed_engine::name::Request}::clone]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Request.Insts.CoreCloneClone.clone
  (self : name.Request) : Result name.Request := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.kid
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.setup
  let i ← lift (core.clone.impls.CloneU32.clone self.preparers)
  let i1 ← lift (core.clone.impls.CloneU32.clone self.outsiders)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.body
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize
      core.clone.CloneU8) self.salts
  ok
    {
      kid := a,
      setup := a1,
      preparers := i,
      outsiders := i1,
      body := v,
      salts := v1
    }

/-- Trait implementation: [seed_engine::name::{impl core::clone::Clone for seed_engine::name::Request}]
    Source: 'seed-engine/src/name.rs' -/
@[reducible]
def _root_.seed_engine.name.Request.Insts.CoreCloneClone : core.clone.Clone name.Request := {
  clone := name.Request.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::name::{impl core::marker::StructuralPartialEq for seed_engine::name::Request}]
    Source: 'seed-engine/src/name.rs' -/
@[reducible]
def _root_.seed_engine.name.Request.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq name.Request := {
}

/-- [seed_engine::name::{impl core::cmp::PartialEq<seed_engine::name::Request> for seed_engine::name::Request}::eq]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Request.Insts.CoreCmpPartialEqRequest.eq
  (self : name.Request) (other : name.Request) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.kid
      other.kid
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.setup
        other.setup
    if b1
    then
      if self.preparers = other.preparers
      then
        if self.outsiders = other.outsiders
        then
          let b2 ←
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 
              self.body other.body
          if b2
          then
            alloc.vec.partial_eq.PartialEqVec.eq
              (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
              self.salts other.salts
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::name::{impl core::cmp::PartialEq<seed_engine::name::Request> for seed_engine::name::Request}]
    Source: 'seed-engine/src/name.rs' -/
@[reducible]
impl_def name.Request.Insts.CoreCmpPartialEqRequest : core.cmp.PartialEq
  name.Request name.Request := {
  eq := name.Request.Insts.CoreCmpPartialEqRequest.eq
  ne := core.cmp.PartialEq.ne.trait_default
    name.Request.Insts.CoreCmpPartialEqRequest
}

/-- [seed_engine::name::{impl core::cmp::Eq for seed_engine::name::Request}::assert_fields_are_eq]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Request.Insts.CoreCmpEq.assert_fields_are_eq
  (self : name.Request) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::name::{impl core::cmp::Eq for seed_engine::name::Request}]
    Source: 'seed-engine/src/name.rs' -/
@[reducible]
def _root_.seed_engine.name.Request.Insts.CoreCmpEq : core.cmp.Eq name.Request := {
  partialEqInst := name.Request.Insts.CoreCmpPartialEqRequest
  assert_fields_are_eq := name.Request.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::name::{seed_engine::name::Request}::encode]: loop body 0:
    Source: 'seed-engine/src/name.rs' -/
@[rust_loop_body]
def _root_.seed_engine.name.Request.encode_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [seed_engine::name::{seed_engine::name::Request}::encode]: loop 0:
    Source: 'seed-engine/src/name.rs' -/
@[rust_loop]
def _root_.seed_engine.name.Request.encode_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => name.Request.encode_loop.body v iter1 out1)
    (iter, out)

/-- [seed_engine::name::{seed_engine::name::Request}::encode]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Request.encode
  (self : name.Request) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.body
  let i1 ← name.HEAD + i
  let i2 := alloc.vec.Vec.len self.salts
  let i3 ← 64#usize * i2
  let i4 ← i1 + i3
  let out := alloc.vec.Vec.with_capacity Std.U8 i4
  let s ← lift (Array.to_slice self.kid)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice self.setup)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let a ← lift (core.num.U32.to_le_bytes self.preparers)
  let s2 ← lift (Array.to_slice a)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let a1 ← lift (core.num.U32.to_le_bytes self.outsiders)
  let s3 ← lift (Array.to_slice a1)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
  let i5 := alloc.vec.Vec.len self.body
  let i6 ← lift (UScalar.cast .U32 i5)
  let a2 ← lift (core.num.U32.to_le_bytes i6)
  let s4 ← lift (Array.to_slice a2)
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s4
  let s5 := alloc.vec.Vec.deref self.body
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s5
  let i7 := alloc.vec.Vec.len self.salts
  name.Request.encode_loop { start := 0#usize, «end» := i7 } self.salts out6

/-- [seed_engine::name::{seed_engine::name::Request}::decode]: loop body 0:
    Source: 'seed-engine/src/name.rs' -/
@[rust_loop_body]
def _root_.seed_engine.name.Request.decode_loop.body
  (bytes : Slice Std.U8) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (salts : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done salts)
  | some i =>
    let i1 ← name.HEAD + len
    let i2 ← 64#usize * i
    let i3 ← i1 + i2
    let a ← name.digest bytes i3
    let salts1 ← alloc.vec.Vec.push salts a
    ok (cont (iter1, salts1))

/-- [seed_engine::name::{seed_engine::name::Request}::decode]: loop 0:
    Source: 'seed-engine/src/name.rs' -/
@[rust_loop]
def _root_.seed_engine.name.Request.decode_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (len : Std.Usize) (salts : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, salts1) => name.Request.decode_loop.body bytes len iter1
      salts1)
    (iter, salts)

/-- [seed_engine::name::{seed_engine::name::Request}::decode]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Request.decode
  (bytes : Slice Std.U8) : Result (core.result.Result name.Request Abort) := do
  let i := Slice.len bytes
  if i < name.HEAD
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let preparers ← name.number bytes 128#usize
    let outsiders ← name.number bytes 132#usize
    let i1 ← name.number bytes 136#usize
    let len ← lift (UScalar.cast .Usize i1)
    let i2 ← lift (preparers ||| outsiders)
    let i3 ← core.num.U32.count_ones i2
    let count ← lift (UScalar.cast .Usize i3)
    let i4 := Slice.len bytes
    let i5 ← i4 - name.HEAD
    if len > i5
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i6 := Slice.len bytes
      let i7 ← i6 - name.HEAD
      let i8 ← i7 - len
      let i9 ← 64#usize * count
      if i8 != i9
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let salts := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) count
        let salts1 ←
          name.Request.decode_loop { start := 0#usize, «end» := count } bytes
            len salts
        let i10 ← name.HEAD + len
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := name.HEAD, «end» := i10 }
        let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let a ← name.digest bytes 0#usize
        let a1 ← name.digest bytes 64#usize
        ok (core.result.Result.Ok
          { kid := a, setup := a1, preparers, outsiders, body, salts := salts1
          })

/-- [seed_engine::name::{seed_engine::name::Request}::name]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Request.name
  (self : name.Request) (held : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let bytes ← name.Request.encode self
  let i := alloc.vec.Vec.len bytes
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let s1 := alloc.vec.Vec.deref bytes
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, held ]))
  hash.digest (Rust.toStr "seed-engine/name") s2

/-- [seed_engine::name::{seed_engine::name::Request}::fits]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Request.fits
  (self : name.Request) (keys1 : keys.Keys) (salt : name.Salt) :
  Result (core.result.Result Unit Abort)
  := do
  let targets ← lift (self.preparers ||| self.outsiders)
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.kid
      salt.kid
  let good : Bool ←
    if b
    then
      do
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.setup
          salt.setup
      if b1
      then
        let b2 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
            self.setup keys1.name
        if b2
        then
          let i ← lift (self.preparers &&& self.outsiders)
          if i = 0#u32
          then
            let i1 ← targets >>> keys1.terms.n
            if i1 = 0#u32
            then
              let i2 ← targets >>> keys1.me
              let i3 ← lift (i2 &&& 1#u32)
              if i3 = 1#u32
              then
                let i4 ← core.num.U32.count_ones self.preparers
                let i5 ← lift (UScalar.cast .Usize i4)
                let i6 ← 2#usize * keys1.terms.f
                if i5 > i6
                then
                  let i7 := alloc.vec.Vec.len self.salts
                  let i8 ← core.num.U32.count_ones targets
                  let i9 ← lift (UScalar.cast .Usize i8)
                  ok (i7 = i9)
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  if good
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::name::{seed_engine::name::Request}::admits]:
    Source: 'seed-engine/src/name.rs' -/
def _root_.seed_engine.name.Request.admits
  (self : name.Request) (keys1 : keys.Keys) (salt : name.Salt) :
  Result (core.result.Result Unit Abort)
  := do
  let r ← name.Request.fits self keys1 salt
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← lift (self.preparers ||| self.outsiders)
    let i1 ← 1#u32 <<< keys1.me
    let i2 ← i1 - 1#u32
    let before ← lift (i &&& i2)
    let i3 ← core.num.U32.count_ones before
    let i4 ← lift (UScalar.cast .Usize i3)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.salts i4
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a salt.bytes
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

end seed_engine
