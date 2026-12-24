-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.NunatakStatelessKeygen.Funs.Bytes
import Rust.NunatakStatelessKeygen.Funs.KeygenKey
import Rust.NunatakStatelessKeygen.Funs.KeygenSeeds
import Rust.NunatakStatelessKeygen.Funs.KeygenWire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::keygen::published::{impl core::clone::Clone for nunatak_stateless::keygen::published::Published}::clone]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.Published.Insts.CoreCloneClone.clone
  (self : keygen.published.Published) : Result keygen.published.Published := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.kd
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.rho
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.t
  let v1 ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × (alloc.vec.Vec
      Std.U8))) self.finals
  ok { kd := a, rho := a1, t := v, finals := v1 }

/-- Trait implementation: [nunatak_stateless::keygen::published::{impl core::clone::Clone for nunatak_stateless::keygen::published::Published}]
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.published.Published.Insts.CoreCloneClone : core.clone.Clone
  keygen.published.Published := {
  clone := keygen.published.Published.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::keygen::published::{impl core::marker::StructuralPartialEq for nunatak_stateless::keygen::published::Published}]
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.published.Published.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.published.Published := {
}

/-- [nunatak_stateless::keygen::published::{impl core::cmp::PartialEq<nunatak_stateless::keygen::published::Published> for nunatak_stateless::keygen::published::Published}::eq]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.Published.Insts.CoreCmpPartialEqPublished.eq
  (self : keygen.published.Published) (other : keygen.published.Published) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.kd other.kd
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.rho
        other.rho
    if b1
    then
      let b2 ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 self.t
          other.t
      if b2
      then
        alloc.vec.partial_eq.PartialEqVec.eq (Pair.Insts.CoreCmpPartialEqPair
          core.cmp.PartialEqUsize (core.cmp.PartialEqVec core.cmp.PartialEqU8))
          self.finals other.finals
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::keygen::published::{impl core::cmp::PartialEq<nunatak_stateless::keygen::published::Published> for nunatak_stateless::keygen::published::Published}]
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[reducible]
impl_def keygen.published.Published.Insts.CoreCmpPartialEqPublished :
  core.cmp.PartialEq keygen.published.Published keygen.published.Published := {
  eq := keygen.published.Published.Insts.CoreCmpPartialEqPublished.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.published.Published.Insts.CoreCmpPartialEqPublished
}

/-- [nunatak_stateless::keygen::published::{impl core::cmp::Eq for nunatak_stateless::keygen::published::Published}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.Published.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.published.Published) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::keygen::published::{impl core::cmp::Eq for nunatak_stateless::keygen::published::Published}]
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.published.Published.Insts.CoreCmpEq : core.cmp.Eq
  keygen.published.Published := {
  partialEqInst := keygen.published.Published.Insts.CoreCmpPartialEqPublished
  assert_fields_are_eq :=
    keygen.published.Published.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::keygen::published::{nunatak_stateless::keygen::published::Published}::of]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.Published.of
  (kd : Array Std.U8 64#usize) (replies : Slice (alloc.vec.Vec Std.U32))
  (finals : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result keygen.published.Published
  := do
  let v ← Slice.index_usize replies 2#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) v { start := keygen.key.VALUES }
  let rho ← keygen.key.rho_of s
  let v1 ← Slice.index_usize replies 3#usize
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v1
  let v3 ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × (alloc.vec.Vec
      Std.U8))) finals
  ok { kd, rho, t := v2, finals := v3 }

/-- [nunatak_stateless::keygen::published::public_key]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.published.public_key_loop0.body
  (t : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (polys : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done polys)
  | some i =>
    let i1 ← Slice.index_usize t i
    let i2 ← i / 256#usize
    let i3 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize polys i2
    let a1 ← Array.update a i3 i1
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_stateless::keygen::published::public_key]: loop 0:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.published.public_key_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Slice Std.U32)
  (polys : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, polys1) => keygen.published.public_key_loop0.body t iter1
      polys1)
    (iter, polys)

/-- [nunatak_stateless::keygen::published::public_key]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.published.public_key_loop1.body
  (polys : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (t0 : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t0)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let a ← Array.index_usize polys i1
    let i3 ← Array.index_usize a i2
    let i4 ← mldsa.ring.centre i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        t0 i
    let t01 := index_mut_back i4
    ok (cont (iter1, t01))

/-- [nunatak_stateless::keygen::published::public_key]: loop 1:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.published.public_key_loop1
  (iter : core.ops.range.Range Std.Usize)
  (polys : Array (Array Std.U32 256#usize) 8#usize)
  (t0 : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, t01) => keygen.published.public_key_loop1.body polys iter1
      t01)
    (iter, t0)

/-- [nunatak_stateless::keygen::published::public_key]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.public_key
  (rho : Array Std.U8 32#usize) (t : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.I32))
  := do
  let a := Array.repeat 256#usize 0#u32
  let polys := Array.repeat 8#usize a
  let polys1 ←
    keygen.published.public_key_loop0
      { start := 0#usize, «end» := params.COMMIT_LEN } t polys
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.PK_LEN
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut polys1)
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let (s2, s3) ← mldsa.sign.split_public mldsa.params.Set.MlDsa65 rho s s1
  let t0 ← alloc.vec.from_elem core.clone.CloneI32 0#i32 params.COMMIT_LEN
  let pk1 := deref_mut_back s3
  let polys2 := to_slice_mut_back s2
  let t01 ←
    keygen.published.public_key_loop1
      { start := 0#usize, «end» := params.COMMIT_LEN } polys2 t0
  ok (pk1, t01)

/-- [nunatak_stateless::keygen::published::{nunatak_stateless::keygen::published::Published}::signed_by]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.published.Published.signed_by_loop.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i =>
    if fits
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
      ok (cont (iter1, i1 < mldsa.ring.Q))
    else ok (cont (iter1, false))

/-- [nunatak_stateless::keygen::published::{nunatak_stateless::keygen::published::Published}::signed_by]: loop 0:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.published.Published.signed_by_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => keygen.published.Published.signed_by_loop.body v
      iter1 fits1)
    (iter, fits)

/-- [nunatak_stateless::keygen::published::{nunatak_stateless::keygen::published::Published}::signed_by]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.Published.signed_by
  (self : keygen.published.Published) (purpose : keygen.seeds.Purpose)
  (count : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← keygen.seeds.Purpose.well_formed purpose
  let (self1, fits) ←
    if b
    then let i := alloc.vec.Vec.len self.t
         ok (self, decide (i = params.COMMIT_LEN))
    else ok (self, false)
  let i := alloc.vec.Vec.len self1.t
  let fits1 ←
    keygen.published.Published.signed_by_loop { start := 0#usize, «end» := i }
      self1.t fits
  let s := alloc.vec.Vec.deref self1.t
  let body ← keygen.key.final_body self1.kd self1.rho s
  if fits1
  then
    let a ← keygen.seeds.Purpose.digest purpose
    let s1 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 102#u8, 105#u8, 110#u8, 97#u8, 108#u8 ]))
    let s2 := alloc.vec.Vec.deref body
    let b1 ← keygen.seeds.enough purpose.identities a self1.finals s1 s2 count
    if b1
    then
      let s3 := alloc.vec.Vec.deref self1.t
      let (v, _) ← keygen.published.public_key self1.rho s3
      ok (some v)
    else ok none
  else ok none

/-- [nunatak_stateless::keygen::published::{nunatak_stateless::keygen::published::Published}::proved]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.Published.proved
  (self : keygen.published.Published) (purpose : keygen.seeds.Purpose) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i ← keygen.seeds.FAULTS + 1#usize
  keygen.published.Published.signed_by self purpose i

/-- [nunatak_stateless::keygen::published::{nunatak_stateless::keygen::published::Published}::ready]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.Published.ready
  (self : keygen.published.Published) (purpose : keygen.seeds.Purpose) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i ← keygen.seeds.QUORUM
  keygen.published.Published.signed_by self purpose i

/-- [nunatak_stateless::keygen::published::{nunatak_stateless::keygen::published::Published}::encode]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.Published.encode
  (self : keygen.published.Published) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.kd)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice self.rho)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 := alloc.vec.Vec.deref self.t
  let out2 ← keygen.wire.put_values s2 out1
  keygen.wire.put_sigs self.finals out2

/-- [nunatak_stateless::keygen::published::{nunatak_stateless::keygen::published::Published}::decode]:
    Source: 'nunatak-stateless/src/keygen/published.rs' -/
def _root_.nunatak_stateless.keygen.published.Published.decode
  (bytes1 : Slice Std.U8) :
  Result (core.result.Result keygen.published.Published Abort)
  := do
  let r ← bytes.Reader.new bytes1
  let (r1, r2) ← bytes.Reader.view r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← bytes.Reader.key r2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← keygen.wire.read_values r4 params.COMMIT_LEN
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r7, r8) ← keygen.wire.read_sigs r6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let b ← bytes.Reader.done r8
          if b
          then
            ok (core.result.Result.Ok
              { kd := val, rho := val1, t := val2, finals := val3 })
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keygen.published.Published (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          keygen.published.Published (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.published.Published (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.published.Published (core.convert.FromSame Abort) residual

end nunatak_stateless
