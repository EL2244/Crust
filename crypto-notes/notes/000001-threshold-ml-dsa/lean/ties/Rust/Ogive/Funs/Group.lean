-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Describe
import Rust.Ogive.Funs.Nonce
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.RimeSrcParts
import Rust.Ogive.Funs.Score
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::group::unsigned]: loop body 1:
    Source: 'ogive/src/group.rs' -/
@[rust_loop_body]
def _root_.ogive.group.unsigned_loop0_loop0.body
  (p : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize p l
    let i1 ← Array.index_usize a i
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out l
    let i2 ← lift (IScalar.hcast .U32 i1)
    let a2 ← Array.update a1 i i2
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [ogive::group::unsigned]: loop 1:
    Source: 'ogive/src/group.rs' -/
@[rust_loop]
def _root_.ogive.group.unsigned_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice (Array Std.I32 256#usize))
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (l : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => group.unsigned_loop0_loop0.body p l iter1 out1)
    (iter, out)

/-- [ogive::group::unsigned]: loop body 0:
    Source: 'ogive/src/group.rs' -/
@[rust_loop_body]
def _root_.ogive.group.unsigned_loop0.body
  (p : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      group.unsigned_loop0_loop0 { start := 0#usize, «end» := 256#usize } p out
        l
    ok (cont (iter1, out1))

/-- [ogive::group::unsigned]: loop 0:
    Source: 'ogive/src/group.rs' -/
@[rust_loop]
def _root_.ogive.group.unsigned_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice (Array Std.I32 256#usize))
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => group.unsigned_loop0.body p iter1 out1)
    (iter, out)

/-- [ogive::group::unsigned]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.unsigned
  (p : Slice (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i := Slice.len p
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let i1 := Slice.len p
  group.unsigned_loop0 { start := 0#usize, «end» := i1 } p out

/-- [ogive::group::signed]: loop body 1:
    Source: 'ogive/src/group.rs' -/
@[rust_loop_body]
def _root_.ogive.group.signed_loop0_loop0.body
  (p : Slice (Array Std.U32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize p l
    let i1 ← Array.index_usize a i
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out l
    let i2 ← lift (UScalar.hcast .I32 i1)
    let a2 ← Array.update a1 i i2
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [ogive::group::signed]: loop 1:
    Source: 'ogive/src/group.rs' -/
@[rust_loop]
def _root_.ogive.group.signed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice (Array Std.U32 256#usize))
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) (l : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, out1) => group.signed_loop0_loop0.body p l iter1 out1)
    (iter, out)

/-- [ogive::group::signed]: loop body 0:
    Source: 'ogive/src/group.rs' -/
@[rust_loop_body]
def _root_.ogive.group.signed_loop0.body
  (p : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      group.signed_loop0_loop0 { start := 0#usize, «end» := 256#usize } p out l
    ok (cont (iter1, out1))

/-- [ogive::group::signed]: loop 0:
    Source: 'ogive/src/group.rs' -/
@[rust_loop]
def _root_.ogive.group.signed_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice (Array Std.U32 256#usize))
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, out1) => group.signed_loop0.body p iter1 out1)
    (iter, out)

/-- [ogive::group::signed]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.signed
  (p : Slice (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#i32
  let i := Slice.len p
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i
  let i1 := Slice.len p
  group.signed_loop0 { start := 0#usize, «end» := i1 } p out

/-- [ogive::group::{ogive::group::Group}::steer]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Group.steer
  (self : group.Group) (mu : Array Std.U8 64#usize)
  (w : Slice (Array Std.U32 256#usize)) :
  Result (Option group.Pick)
  := do
  match self.steering with
  | group.Steering.Tight t =>
    let o ← all_live.steer.steer t self.terms.row.hid mu w
    match o with
    | none => ok none
    | some p =>
      let a ← mldsa.ring.centred p.c
      ok (some { offset := p.offset, w1 := p.w1, ctilde := p.hash, c := a })
  | group.Steering.Wide t =>
    let v ← group.signed w
    let s := alloc.vec.Vec.deref v
    let o ← rime.parts.steer 65#u8 t self.terms.row.hid mu s
    match o with
    | none => ok none
    | some p =>
      let ctilde := Array.repeat 48#usize 0#u8
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut ctilde)
      let s2 := alloc.vec.Vec.deref p.ctilde
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
      let s4 := alloc.vec.Vec.deref p.w1
      let v1 ← group.unsigned s4
      let ctilde1 := to_slice_mut_back s3
      ok (some { offset := p.shift, w1 := v1, ctilde := ctilde1, c := p.c })

/-- [ogive::group::{ogive::group::Group}::serves]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Group.serves (self : group.Group) (s : Std.U16) : Result Bool := do
  describe.Terms.serves self.terms s

/-- [ogive::group::{ogive::group::Group}::form]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Group.form (self : group.Group) : Result params.Form := do
  ok self.terms.form

/-- [ogive::group::{ogive::group::Group}::row]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Group.row (self : group.Group) : Result params.Row := do
  ok self.terms.row

/-- [ogive::group::{impl core::clone::Clone for ogive::group::Pick}::clone]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Pick.Insts.CoreCloneClone.clone
  (self : group.Pick) : Result group.Pick := do
  let i ← lift (core.clone.impls.CloneU32.clone self.offset)
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneU32) self.w1
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.ctilde
  let a1 ← core.array.CloneArray.clone core.clone.CloneI32 self.c
  ok { offset := i, w1 := v, ctilde := a, c := a1 }

/-- Trait implementation: [ogive::group::{impl core::clone::Clone for ogive::group::Pick}]
    Source: 'ogive/src/group.rs' -/
@[reducible]
def _root_.ogive.group.Pick.Insts.CoreCloneClone : core.clone.Clone group.Pick := {
  clone := group.Pick.Insts.CoreCloneClone.clone
}

/-- [ogive::group::matrix]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.matrix
  (rho : Array Std.U8 32#usize) :
  Result (core.result.Result mldsa.ring.Matrix Abort)
  := do
  let (a, good) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 rho
  if good
  then ok (core.result.Result.Ok a)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [ogive::group::public_key]: loop body 1:
    Source: 'ogive/src/group.rs' -/
@[rust_loop_body]
def _root_.ogive.group.public_key_loop0_loop0.body
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize))) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) t l
    let v ← Slice.index_usize images a
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v l
    let a3 ← mldsa.ring.add_assign a1 a2
    let t1 := index_mut_back a3
    ok (cont (iter1, t1))

/-- [ogive::group::public_key]: loop 1:
    Source: 'ogive/src/group.rs' -/
@[rust_loop]
def _root_.ogive.group.public_key_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize)))
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) (a : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => group.public_key_loop0_loop0.body images a iter1 t1)
    (iter, t)

/-- [ogive::group::public_key]: loop body 0:
    Source: 'ogive/src/group.rs' -/
@[rust_loop_body]
def _root_.ogive.group.public_key_loop0.body
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some a =>
    let t1 ←
      group.public_key_loop0_loop0 { start := 0#usize, «end» := params.K2 }
        images t a
    ok (cont (iter1, t1))

/-- [ogive::group::public_key]: loop 0:
    Source: 'ogive/src/group.rs' -/
@[rust_loop]
def _root_.ogive.group.public_key_loop0
  (iter : core.ops.range.Range Std.Usize)
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize)))
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => group.public_key_loop0.body images iter1 t1)
    (iter, t)

/-- [ogive::group::public_key]: loop body 2:
    Source: 'ogive/src/group.rs' -/
@[rust_loop_body]
def _root_.ogive.group.public_key_loop1.body
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t0 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t0)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) t l
    let (_, a1) ← mldsa.round.power2rounds a
    let t01 ← alloc.vec.Vec.push t0 a1
    ok (cont (iter1, t01))

/-- [ogive::group::public_key]: loop 2:
    Source: 'ogive/src/group.rs' -/
@[rust_loop]
def _root_.ogive.group.public_key_loop1
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, t01) => group.public_key_loop1.body t iter1 t01)
    (iter, t0)

/-- [ogive::group::public_key]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.public_key
  (rho : Array Std.U8 32#usize)
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      params.K2
  let i ← mldsa.params.Set.pk_len mldsa.params.Set.MlDsa65
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 := Slice.len images
  let t1 ← group.public_key_loop0 { start := 0#usize, «end» := i1 } images t
  let t0 ←
    group.public_key_loop1 { start := 0#usize, «end» := params.K2 } t1
      (alloc.vec.Vec.new (Array Std.I32 256#usize))
  let (s, _) ← lift (alloc.vec.Vec.deref_mut t1)
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let (_, s2) ← mldsa.sign.split_public mldsa.params.Set.MlDsa65 rho s s1
  let pk1 := deref_mut_back s2
  ok (pk1, t0)

/-- [ogive::group::{ogive::group::Group}::new]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Group.new
  (terms : describe.Terms) (did : Array Std.U8 64#usize)
  (gid : Array Std.U8 64#usize) (rho : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← group.matrix rho
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref images
    let (pk, t0) ← group.public_key rho s
    let s1 := alloc.vec.Vec.deref pk
    let tr ← mldsa.hash.tr s1
    let s2 := alloc.vec.Vec.deref pk
    let o ←
      mldsa.verify.PublicKey.with_matrix mldsa.params.Set.MlDsa65 s2 val tr
    match o with
    | none => ok (core.result.Result.Err Abort.Nobody)
    | some key =>
      let b ←
        params.Form.Insts.CoreCmpPartialEqForm.eq terms.form params.Form.Three
      let steering ←
        if b
        then
          do
          let s3 := alloc.vec.Vec.deref t0
          let t ← all_live.steer.table val s3
          ok (group.Steering.Tight t)
        else
          do
          let m ← rime.parts.expand_a 65#u8 rho
          let s3 := alloc.vec.Vec.deref t0
          let s4 ← rime.parts.steering m s3
          ok (group.Steering.Wide s4)
      let s3 ← nonce.Sampler.new terms.row
      let s4 ← score.Scale.new terms.row
      let i ← 64#u64 * terms.row.v
      let a ← rime.parts.trials i
      let t ← describe.Terms.Insts.CoreCloneClone.clone terms
      ok (core.result.Result.Ok
        {
          terms := t,
          did,
          gid,
          sid,
          ids,
          images,
          a := val,
          pk,
          tr,
          «public» := key,
          steering,
          sampler := s3,
          scale := s4,
          trials := a
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

/-- [ogive::group::{ogive::group::Group}::public_key]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Group.public_key (self : group.Group) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [ogive::group::{ogive::group::Group}::gid]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Group.impl.gid
  (self : group.Group) : Result (Array Std.U8 64#usize) := do
  ok self.gid

/-- [ogive::group::{ogive::group::Group}::description_id]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Group.description_id
  (self : group.Group) : Result (Array Std.U8 64#usize) := do
  ok self.did

/-- [ogive::group::{ogive::group::Group}::approvers]:
    Source: 'ogive/src/group.rs' -/
def _root_.ogive.group.Group.approvers (self : group.Group) : Result Std.Usize := do
  ok (core.convert.num.FromUsizeU16.from self.terms.t)

end ogive
