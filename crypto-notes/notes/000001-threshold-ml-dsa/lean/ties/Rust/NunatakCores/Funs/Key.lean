-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::key::SLOTS]
    Source: 'nunatak-cores/src/key.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.key.SLOTS : Std.Usize := 256#usize

/-- [nunatak_cores::key::slot]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.slot_loop0.body
  (first : Slice (Array Std.U32 256#usize)) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize first i
    let i1 ← Array.index_usize a s
    let a1 ← Array.update out i i1
    ok (cont (iter1, a1))

/-- [nunatak_cores::key::slot]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.slot_loop0
  (iter : core.ops.range.Range Std.Usize)
  (first : Slice (Array Std.U32 256#usize)) (s : Std.Usize)
  (out : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, out1) => key.slot_loop0.body first s iter1 out1)
    (iter, out)

/-- [nunatak_cores::key::slot]: loop body 1:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.slot_loop1.body
  (second : Slice (Array Std.U32 256#usize)) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize second i
    let i1 ← Array.index_usize a s
    let i2 ← 5#usize + i
    let a1 ← Array.update out i2 i1
    ok (cont (iter1, a1))

/-- [nunatak_cores::key::slot]: loop 1:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.slot_loop1
  (iter : core.ops.range.Range Std.Usize)
  (second : Slice (Array Std.U32 256#usize)) (s : Std.Usize)
  (out : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, out1) => key.slot_loop1.body second s iter1 out1)
    (iter, out)

/-- [nunatak_cores::key::slot]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.slot
  (first : Slice (Array Std.U32 256#usize))
  (second : Slice (Array Std.U32 256#usize)) (s : Std.Usize) :
  Result seed_engine.fq.F
  := do
  let out := Array.repeat 11#usize 0#u32
  let out1 ← key.slot_loop0 { start := 0#usize, «end» := 5#usize } first s out
  let out2 ←
    key.slot_loop1 { start := 0#usize, «end» := 6#usize } second s out1
  ok out2

/-- [nunatak_cores::key::{impl core::clone::Clone for nunatak_cores::key::Group}::clone]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Group.Insts.CoreCloneClone.clone
  (self : key.Group) : Result key.Group := do
  let p ← profile.Profile.Insts.CoreCloneClone.clone self.profile
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.holders
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.kid
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.pk
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.tr
  let m ← mldsa.ring.Matrix.Insts.CoreCloneClone.clone self.a
  let a3 ←
    core.array.CloneArray.clone (core.clone.CloneArray 256#usize
      core.clone.CloneU32) self.t
  ok
    { profile := p, holders := a, kid := a1, pk := v, tr := a2, a := m, t := a3
    }

/-- [nunatak_cores::key::put_polys]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.put_polys_loop.body
  (values1 : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize values1 i
    let s ← lift (Array.to_slice a)
    let out1 ← seed_engine.wire.put_values out s 23#usize
    ok (cont (iter1, out1))

/-- [nunatak_cores::key::put_polys]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.put_polys_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values1 : Slice (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.put_polys_loop.body values1 iter1 out1)
    (iter, out)

/-- [nunatak_cores::key::put_polys]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.put_polys
  (out : alloc.vec.Vec Std.U8) (values1 : Slice (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values1
  key.put_polys_loop { start := 0#usize, «end» := i } out values1

/-- [nunatak_cores::key::POLY]
    Source: 'nunatak-cores/src/key.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.key.POLY : Std.Usize := 736#usize

/-- [nunatak_cores::key::GROUP_BYTES]
    Source: 'nunatak-cores/src/key.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.key.GROUP_BYTES : Result Std.Usize := do
  let i ← 4#usize + 64#usize
  let i1 ← i + 64#usize
  let i2 ← i1 + 32#usize
  let i3 ← 6#usize * key.POLY
  i2 + i3

/-- [nunatak_cores::key::{nunatak_cores::key::Group}::encode]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Group.encode (self : key.Group) : Result (alloc.vec.Vec Std.U8) := do
  let i ← key.GROUP_BYTES
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let a ← profile.Profile.encode self.profile
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice self.holders)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ← lift (Array.to_slice self.kid)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.pk { «end» := 32#usize }
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
  let s4 ← lift (Array.to_slice self.t)
  key.put_polys out4 s4

/-- [nunatak_cores::key::{nunatak_cores::key::Group}::new]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Group.new
  (profile1 : profile.Profile) (holders : Array Std.U8 64#usize)
  (kid : Array Std.U8 64#usize) (rho : Array Std.U8 32#usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Option key.Group)
  := do
  let (a, whole) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 rho
  let i ← mldsa.params.Set.pk_len mldsa.params.Set.MlDsa65
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s, _) ← lift (Array.to_slice_mut t)
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let (_, s2) ← mldsa.sign.split_public mldsa.params.Set.MlDsa65 rho s s1
  let pk1 := deref_mut_back s2
  let s3 := alloc.vec.Vec.deref pk1
  let tr ← mldsa.hash.tr s3
  if whole
  then ok (some { profile := profile1, holders, kid, pk := pk1, tr, a, t })
  else ok none

/-- [nunatak_cores::key::scaled]: loop body 1:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.scaled_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.fq.F)
    seed_engine.fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← if i < 5#usize
             then ok 8#u32
             else mldsa.ring.Q - 16#u32
    let i3 ← mldsa.ring.mul i1 i2
    let a ← Array.update x i i3
    ok (cont (iter1, a))

/-- [nunatak_cores::key::scaled]: loop 1:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.scaled_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.fq.F) :
  Result seed_engine.fq.F
  := do
  loop
    (fun (iter1, x1) => key.scaled_loop0_loop0.body iter1 x1)
    (iter, x)

/-- [nunatak_cores::key::scaled]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.scaled_loop0.body
  (s1 : Slice (Array Std.U32 256#usize)) (s2 : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F)) (alloc.vec.Vec seed_engine.fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let x ← key.slot s1 s2 s
    let x1 ←
      key.scaled_loop0_loop0
        { start := 0#usize, «end» := seed_engine.fq.DEGREE } x
    let out1 ← alloc.vec.Vec.push out x1
    let _ ←
      zeroize.Zeroize.Blanket.zeroize
        seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes x1
    ok (cont (iter1, out1))

/-- [nunatak_cores::key::scaled]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.scaled_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s1 : Slice (Array Std.U32 256#usize)) (s2 : Slice (Array Std.U32 256#usize))
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, out1) => key.scaled_loop0.body s1 s2 iter1 out1)
    (iter, out)

/-- [nunatak_cores::key::scaled]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.scaled
  (s1 : Slice (Array Std.U32 256#usize)) (s2 : Slice (Array Std.U32 256#usize))
  :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  let out := alloc.vec.Vec.with_capacity seed_engine.fq.F key.SLOTS
  key.scaled_loop0 { start := 0#usize, «end» := key.SLOTS } s1 s2 out

/-- [nunatak_cores::key::put_ks]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.put_ks_loop.body
  (values1 : Slice seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize values1 i
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [nunatak_cores::key::put_ks]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.put_ks_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values1 : Slice seed_engine.k.K) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.put_ks_loop.body values1 iter1 out1)
    (iter, out)

/-- [nunatak_cores::key::put_ks]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.put_ks
  (out : alloc.vec.Vec Std.U8) (values1 : Slice seed_engine.k.K) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values1
  key.put_ks_loop { start := 0#usize, «end» := i } out values1

/-- [nunatak_cores::key::put_fs]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.put_fs_loop.body
  (values1 : Slice seed_engine.fq.F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize values1 i
    let out1 ← seed_engine.wire.put_f out f
    ok (cont (iter1, out1))

/-- [nunatak_cores::key::put_fs]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.put_fs_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values1 : Slice seed_engine.fq.F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.put_fs_loop.body values1 iter1 out1)
    (iter, out)

/-- [nunatak_cores::key::put_fs]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.put_fs
  (out : alloc.vec.Vec Std.U8) (values1 : Slice seed_engine.fq.F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values1
  key.put_fs_loop { start := 0#usize, «end» := i } out values1

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::put_vectors]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.put_vectors
  (self : key.Share) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref self.s1
  let out1 ← key.put_polys out s
  let s1 := alloc.vec.Vec.deref self.s2
  let out2 ← key.put_polys out1 s1
  let s2 := alloc.vec.Vec.deref self.tag
  let out3 ← key.put_fs out2 s2
  let s3 := alloc.vec.Vec.deref self.bit_tag
  let out4 ← key.put_ks out3 s3
  let s4 := alloc.vec.Vec.deref self.tags
  let out5 ← key.put_fs out4 s4
  let s5 := alloc.vec.Vec.deref self.bit_tags
  let out6 ← key.put_ks out5 s5
  let s6 := alloc.vec.Vec.deref self.sigmas
  key.put_fs out6 s6

/-- [nunatak_cores::key::vector_bytes]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.vector_bytes (p : profile.Profile) : Result Std.Usize := do
  let v ← profile.Profile.words p
  let words ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
      p.slots
  let i ← 11#usize * key.POLY
  let i1 ← key.SLOTS + words
  let i2 ← 32#usize * i1
  let i3 ← i + i2
  let i4 ← 32#usize * p.n
  let i5 ← 2#usize * key.SLOTS
  let i6 ← i5 + words
  let i7 ← i4 * i6
  i3 + i7

/-- [nunatak_cores::key::{impl core::ops::drop::Drop for nunatak_cores::key::Share}::drop]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.Insts.CoreOpsDropDrop.drop
  (self : key.Share) : Result key.Share := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.s1
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.s2
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) self.tag
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.bit_tag
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) self.tags
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.bit_tags
  let v6 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) self.sigmas
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.setup
  ok
    {
      self
        with
        s1 := v,
        s2 := v1,
        tag := v2,
        bit_tag := v3,
        tags := v4,
        bit_tags := v5,
        sigmas := v6,
        own := a,
        setup := a1
    }

/-- [nunatak_cores::key::lists]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.lists
  (terms : seed_engine.keys.Terms) (kems : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i := Slice.len kems
  if i != terms.n
  then ok false
  else
    let o ← seed_engine.setup.holders kems
    match o with
    | none => ok false
    | some digest =>
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 digest
        terms.holders

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::matches]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.matches
  (self : key.Share) (keys : seed_engine.keys.Keys) : Result Bool := do
  let b ← seed_engine.sealed.Keys.sealed keys
  let kind : Bool ←
    if self.group.profile.sealed = b
    then
      do
      let s ← seed_engine.keys.Keys.family keys
      core.slice.Slice.is_empty s
    else ok false
  if kind
  then
    let b1 ← profile.Profile.fits self.group.profile keys.terms
    if b1
    then
      let b2 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
          keys.terms.holders self.group.holders
      if b2
      then ok (keys.me = self.me)
      else ok false
    else ok false
  else ok false

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::derive_own]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.derive_own
  (self : key.Share) (keys : seed_engine.keys.Keys) :
  Result ((core.result.Result Unit seed_engine.Abort) × key.Share)
  := do
  let i ← key.vector_bytes self.group.profile
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let held ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) held
  let v2 ← key.Share.put_vectors self v1
  let v3 ← key.Group.encode self.group
  let s := alloc.vec.Vec.deref v3
  let held1 := deref_mut_back v2
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) held1
  let s1 := alloc.vec.Vec.deref v4
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let a ← seed_engine.hash.digest (Rust.toStr "nunatak-cores/share") s2
  let named ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut self.own)
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) named
  let o ← seed_engine.sealed.Keys.own keys a1
  let r ← core.option.Option.ok_or o seed_engine.Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) val
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let a3 := to_slice_mut_back s5
    ok (core.result.Result.Ok (), { self with own := a3 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    let a2 := to_slice_mut_back s3
    ok (r1, { self with own := a2 })

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::stored_bytes]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.stored_bytes (self : key.Share) : Result Std.Usize := do
  let i ← key.GROUP_BYTES
  let i1 ← i + 162#usize
  let i2 ← key.vector_bytes self.group.profile
  i1 + i2

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::body]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.body
  (self : key.Share) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i ← key.Share.stored_bytes self
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← key.Group.encode self.group
  let s := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let out1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let i1 ← lift (UScalar.cast .U8 self.me)
  let v5 ← alloc.vec.Vec.push v4 i1
  let out2 := deref_mut_back1 v5
  let (v6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.own ()
  let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s1
  let out3 := deref_mut_back2 v7
  let (v8, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let v9 ← key.Share.put_vectors self v8
  let out4 := deref_mut_back3 v9
  let (v10, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out4
  let a ← seed_engine.keys.Origin.encode self.origin
  let s2 ← lift (Array.to_slice a)
  let v11 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v10 s2
  ok (deref_mut_back4 v11)

/-- [nunatak_cores::key::bound]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.bound
  (share : key.Share) (stored : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let z ← key.Share.body share
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, stored ]))
  let a ← seed_engine.hash.digest (Rust.toStr "nunatak-cores/keys") s1
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::bind]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.bind
  (self : key.Share) (origin : seed_engine.keys.Origin) (stored : Slice Std.U8)
  :
  Result key.Share
  := do
  let digest ← key.bound { self with origin } stored
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut self.setup)
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      digest
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let a1 := to_slice_mut_back s2
  ok { self with origin, setup := a1 }

/-- [nunatak_cores::key::secret_k]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.secret_k_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← «at» + i1
    let i3 ← i + 1#usize
    let i4 ← 32#usize * i3
    let i5 ← «at» + i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i2, «end» := i5 }
    let k ← seed_engine.k.K.decode s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) out i
    let out1 := index_mut_back k
    ok (cont (iter1, out1))

/-- [nunatak_cores::key::secret_k]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.secret_k_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => key.secret_k_loop.body b «at» iter1 out1)
    (iter, out)

/-- [nunatak_cores::key::secret_k]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.secret_k
  (b : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  let out ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO count
  key.secret_k_loop { start := 0#usize, «end» := count } b «at» out

/-- [nunatak_cores::key::secret_residues]: loop body 1:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.secret_residues_loop0_loop0.body
  (b : Slice Std.U8) (held : Std.U64) («have» : Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize × Std.Usize) (Std.U64 × Std.Usize ×
    Std.Usize))
  := do
  if «have» < 23#usize
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let at1 ← «at» + 1#usize
    let have1 ← «have» + 8#usize
    ok (cont (held1, have1, at1))
  else ok (done (held, «have», «at»))

/-- [nunatak_cores::key::secret_residues]: loop 1:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.secret_residues_loop0_loop0
  (b : Slice Std.U8) (held : Std.U64) («have» : Std.Usize) («at» : Std.Usize) :
  Result (Std.U64 × Std.Usize × Std.Usize)
  := do
  loop
    (fun (held1, have1, at1) => key.secret_residues_loop0_loop0.body b held1
      have1 at1)
    (held, «have», «at»)

/-- [nunatak_cores::key::secret_residues]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.secret_residues_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) («over» : Std.U32) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.U32 × Std.U64 × Std.Usize × Std.Usize) ((Slice Std.U32) × Std.U32 ×
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «over», held))
  | some i =>
    let (held1, have1, at1) ←
      key.secret_residues_loop0_loop0 b held «have» «at»
    let i1 ← lift (UScalar.cast .U32 held1)
    let i2 ← 1#u32 <<< 23#i32
    let i3 ← i2 - 1#u32
    let i4 ← lift (i1 &&& i3)
    let out1 ← Slice.update out i i4
    let i5 ← mldsa.ring.Q - 1#u32
    let i6 ← Slice.index_usize out1 i
    let i7 ← lift (core.num.U32.wrapping_sub i5 i6)
    let i8 ← i7 >>> 31#i32
    let over1 ← lift («over» ||| i8)
    let held2 ← held1 >>> 23#i32
    let have2 ← have1 - 23#usize
    ok (cont (iter1, out1, over1, held2, have2, at1))

/-- [nunatak_cores::key::secret_residues]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.secret_residues_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Slice Std.U32) («over» : Std.U32) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result ((Slice Std.U32) × Std.U32 × Std.U64)
  := do
  loop
    (fun (iter1, out1, over1, held1, have1, at1) =>
      key.secret_residues_loop0.body b iter1 out1 over1 held1 have1 at1)
    (iter, out, «over», held, «have», «at»)

/-- [nunatak_cores::key::secret_residues]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.secret_residues
  (b : Slice Std.U8) («at» : Std.Usize) (out : Slice Std.U32) («over» : Std.U32)
  :
  Result ((Slice Std.U32) × Std.U32)
  := do
  let i := Slice.len out
  let (out1, over1, held) ←
    key.secret_residues_loop0 { start := 0#usize, «end» := i } b out «over» 0#u64
      0#usize «at»
  let i1 ← lift (UScalar.cast .U32 held)
  let over2 ← lift (over1 ||| i1)
  ok (out1, over2)

/-- [nunatak_cores::key::secret_f]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.secret_f_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 ×
    (alloc.vec.Vec seed_engine.fq.F)) ((alloc.vec.Vec seed_engine.fq.F) ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «over»))
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← «at» + i1
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.fq.F) out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut f)
    let (s1, over1) ← key.secret_residues b i2 s «over»
    let a := to_slice_mut_back s1
    let out1 := index_mut_back a
    ok (cont (iter1, over1, out1))

/-- [nunatak_cores::key::secret_f]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.secret_f_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  («over» : Std.U32) (out : alloc.vec.Vec seed_engine.fq.F) :
  Result ((alloc.vec.Vec seed_engine.fq.F) × Std.U32)
  := do
  loop
    (fun (iter1, over1, out1) => key.secret_f_loop.body b «at» iter1 over1
      out1)
    (iter, «over», out)

/-- [nunatak_cores::key::secret_f]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.secret_f
  (b : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) («over» : Std.U32) :
  Result ((alloc.vec.Vec seed_engine.fq.F) × Std.U32)
  := do
  let out ←
    alloc.vec.from_elem seed_engine.fq.F.Insts.CoreCloneClone
      seed_engine.fq.F.ZERO count
  key.secret_f_loop { start := 0#usize, «end» := count } b «at» «over» out

/-- [nunatak_cores::key::secret_polys]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.secret_polys_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («over» : Std.U32) (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 ×
    (alloc.vec.Vec (Array Std.U32 256#usize))) ((alloc.vec.Vec (Array Std.U32
    256#usize)) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «over»))
  | some i =>
    let i1 ← key.POLY * i
    let i2 ← «at» + i1
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (s1, over1) ← key.secret_residues b i2 s «over»
    let a1 := to_slice_mut_back s1
    let out1 := index_mut_back a1
    ok (cont (iter1, over1, out1))

/-- [nunatak_cores::key::secret_polys]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.secret_polys_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  («over» : Std.U32) (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × Std.U32)
  := do
  loop
    (fun (iter1, over1, out1) => key.secret_polys_loop.body b «at» iter1 over1
      out1)
    (iter, «over», out)

/-- [nunatak_cores::key::secret_polys]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.secret_polys
  (b : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) («over» : Std.U32) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × Std.U32)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      count
  key.secret_polys_loop { start := 0#usize, «end» := count } b «at» «over» out

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::of_vectors]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.of_vectors
  (group : key.Group) (me : Std.Usize) (own : Array Std.U8 32#usize)
  (b : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let v ← profile.Profile.words group.profile
  let words ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
      group.profile.slots
  if me >= group.profile.n
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i := Slice.len b
    let i1 ← key.vector_bytes group.profile
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let «at» ← 11#usize * key.POLY
      let i2 ← key.SLOTS + words
      let i3 ← 32#usize * i2
      let tags ← «at» + i3
      let i4 ← key.SLOTS + words
      let i5 ← group.profile.n * key.SLOTS
      let i6 ← i4 + i5
      let i7 ← 32#usize * i6
      let bit_tags ← «at» + i7
      let (v1, «over») ← key.secret_polys b 0#usize 5#usize 0#u32
      let i8 ← 5#usize * key.POLY
      let (v2, over1) ← key.secret_polys b i8 6#usize «over»
      let (v3, over2) ← key.secret_f b «at» key.SLOTS over1
      let i9 ← 32#usize * key.SLOTS
      let i10 ← «at» + i9
      let v4 ← key.secret_k b i10 words
      let i11 ← group.profile.n * key.SLOTS
      let (v5, over3) ← key.secret_f b tags i11 over2
      let i12 ← group.profile.n * words
      let v6 ← key.secret_k b bit_tags i12
      let i13 ← 32#usize * group.profile.n
      let i14 ← i13 * words
      let i15 ← bit_tags + i14
      let i16 ← group.profile.n * key.SLOTS
      let (v7, over4) ← key.secret_f b i15 i16 over3
      let a := Array.repeat 64#usize 0#u8
      let b1 ← ct.open core.core.marker.CopyBool (over4 != 0#u32)
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        ok (core.result.Result.Ok
          {
            group,
            me,
            s1 := v1,
            s2 := v2,
            tag := v3,
            bit_tag := v4,
            tags := v5,
            bit_tags := v6,
            sigmas := v7,
            own,
            origin := seed_engine.keys.Origin.Run,
            setup := a
          })

/-- [nunatak_cores::key::own_key]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.own_key
  (fresh : Array Std.U8 32#usize) (kid : Array Std.U8 64#usize)
  (me : Std.Usize) (vectors : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice kid)
  let i ← lift (UScalar.cast .U8 me)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, vectors ]))
  let s4 ← seed_engine.hash.oracle (Rust.toStr "nunatak-cores/own") s3
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  ok (to_slice_mut_back s6)

/-- [nunatak_cores::key::profile_of]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.profile_of
  (b : Slice Std.U8) :
  Result (core.result.Result profile.Profile seed_engine.Abort)
  := do
  let i := Slice.len b
  if i != 4#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← Slice.index_usize b 0#usize
    if i1 >= 128#u8
    then
      let i2 ← Slice.index_usize b 0#usize
      let i3 ← i2 - 128#u8
      let i4 ← Slice.index_usize b 1#usize
      let i5 ← Slice.index_usize b 2#usize
      let i6 ← Slice.index_usize b 3#usize
      let s ← lift (Array.to_slice (Array.make 4#usize [ i3, i4, i5, i6 ]))
      let r ← key.profile_of s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let p ← profile.Profile.with_seals val
        ok (core.result.Result.Ok p)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          profile.Profile (core.convert.FromSame seed_engine.Abort) residual
    else
      let i2 ← Slice.index_usize b 0#usize
      let i3 ← lift (i2 &&& 1#u8)
      let form ←
        if i3 = 0#u8
        then ok profile.Form.Exact
        else ok profile.Form.Coarse
      let i4 ← Slice.index_usize b 1#usize
      let i5 ← lift (UScalar.cast .Usize i4)
      let f ← lift (i5 &&& 31#usize)
      let i6 ← Slice.index_usize b 3#usize
      let i7 ← lift (UScalar.cast .Usize i6)
      let stages ← lift (i7 &&& 7#usize)
      let i8 ← Slice.index_usize b 3#usize
      let row ←
        if i8 < 8#u8
        then
          do
          let i9 ← Slice.index_usize b 2#usize
          let i10 ← lift (UScalar.cast .Usize i9)
          profile.Profile.row form f i10 stages
        else profile.Profile.packed form f stages
      let r ← core.option.Option.ok_or row seed_engine.Abort.Order
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i9 ← Slice.index_usize b 0#usize
        let i10 ← lift (UScalar.cast .Usize i9)
        let i11 ← i10 >>> 1#i32
        let o ← profile.Profile.approved_by val i11
        match o with
        | none => ok (core.result.Result.Err seed_engine.Abort.Order)
        | some p =>
          let a ← profile.Profile.encode p
          let b1 ←
            Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU8 a
              b
          if b1
          then ok (core.result.Result.Ok p)
          else ok (core.result.Result.Err seed_engine.Abort.Order)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          profile.Profile (core.convert.FromSame seed_engine.Abort) residual
partial_fixpoint

/-- [nunatak_cores::key::{nunatak_cores::key::Group}::decode]: loop body 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.key.Group.decode_loop.body
  (values1 : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize t i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        values1 { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_cores::key::{nunatak_cores::key::Group}::decode]: loop 0:
    Source: 'nunatak-cores/src/key.rs' -/
@[rust_loop]
def _root_.nunatak_cores.key.Group.decode_loop
  (iter : core.ops.range.Range Std.Usize) (values1 : alloc.vec.Vec Std.U32)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, t1) => key.Group.decode_loop.body values1 iter1 t1)
    (iter, t)

/-- [nunatak_cores::key::{nunatak_cores::key::Group}::decode]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Group.decode
  (b : Slice Std.U8) :
  Result (core.result.Result key.Group seed_engine.Abort)
  := do
  let i := Slice.len b
  let i1 ← key.GROUP_BYTES
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := 4#usize }
    let r ← key.profile_of s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := 164#usize }
      let r1 ← seed_engine.wire.take_residues s1 1536#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let holders := Array.repeat 64#usize 0#u8
        let kid := Array.repeat 64#usize 0#u8
        let rho := Array.repeat 32#usize 0#u8
        let a := Array.repeat 256#usize 0#u32
        let t := Array.repeat 6#usize a
        let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut holders)
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 4#usize, «end» := 68#usize }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
        let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut kid)
        let s6 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 68#usize, «end» := 132#usize }
        let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
        let (s8, to_slice_mut_back2) ← lift (Array.to_slice_mut rho)
        let s9 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 132#usize, «end» := 164#usize }
        let s10 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s8 s9
        let rho1 := to_slice_mut_back2 s10
        let kid1 := to_slice_mut_back1 s7
        let holders1 := to_slice_mut_back s4
        let t1 ←
          key.Group.decode_loop { start := 0#usize, «end» := 6#usize } val1 t
        let o ← key.Group.new val holders1 kid1 rho1 t1
        core.option.Option.ok_or o seed_engine.Abort.Malformed
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Group (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Group (core.convert.FromSame seed_engine.Abort) residual

/-- [nunatak_cores::key::recorded]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.recorded
  (keys : seed_engine.keys.Keys) (dealer : Option (Slice Std.U8))
  (kems : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let «from» ←
    match dealer with
    | none => ok seed_engine.keys.Origin.Run
    | some key1 => seed_engine.keys.Origin.of key1
  let o ← seed_engine.keys.Keys.impl.origin keys
  let b ← seed_engine.keys.Origin.Insts.CoreCmpPartialEqOrigin.eq o «from»
  let b1 ← key.lists keys.terms kems
  ok (b && b1)

/-- Trait implementation: [nunatak_cores::key::{impl core::clone::Clone for nunatak_cores::key::Group}]
    Source: 'nunatak-cores/src/key.rs' -/
@[reducible]
def _root_.nunatak_cores.key.Group.Insts.CoreCloneClone : core.clone.Clone key.Group := {
  clone := key.Group.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::key::{impl core::ops::drop::Drop for nunatak_cores::key::Share}]
    Source: 'nunatak-cores/src/key.rs' -/
@[reducible]
def _root_.nunatak_cores.key.Share.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.Share := {
  drop := key.Share.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_cores::key::{nunatak_cores::key::Group}::pk]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Group.impl.pk (self : key.Group) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [nunatak_cores::key::{nunatak_cores::key::Group}::tr]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Group.impl.tr (self : key.Group) : Result (Array Std.U8 64#usize) := do
  ok self.tr

/-- [nunatak_cores::key::{nunatak_cores::key::Group}::matrix]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Group.matrix (self : key.Group) : Result mldsa.ring.Matrix := do
  ok self.a

/-- [nunatak_cores::key::{nunatak_cores::key::Group}::t]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Group.impl.t
  (self : key.Group) : Result (Array (Array Std.U32 256#usize) 6#usize) := do
  ok self.t

/-- [nunatak_cores::key::STACK]
    Source: 'nunatak-cores/src/key.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.key.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::group]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.impl.group (self : key.Share) : Result key.Group := do
  ok self.group

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::me]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.impl.me (self : key.Share) : Result Std.Usize := do
  ok self.me

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::encode]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.encode
  (self : key.Share) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let out ← key.Share.body self
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.setup ()
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
  ok (deref_mut_back v1)

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::decode]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.decode
  (b : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let i := Slice.len b
  let i1 ← key.GROUP_BYTES
  let i2 ← i1 + 162#usize
  if i < i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i3 ← key.GROUP_BYTES
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b { «end» := i3 }
    let r ← key.Group.decode s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a := Array.repeat 32#usize 0#u8
      let own ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let (a1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) own
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
      let i4 ← key.GROUP_BYTES
      let i5 ← i4 + 1#usize
      let i6 ← key.GROUP_BYTES
      let i7 ← i6 + 33#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := i5, «end» := i7 }
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
      let i8 ← key.GROUP_BYTES
      let i9 ← Slice.index_usize b i8
      let me ← lift (UScalar.cast .Usize i9)
      let i10 := Slice.len b
      let «end» ← i10 - 129#usize
      let a2 := to_slice_mut_back s3
      let own1 := deref_mut_back a2
      let a3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) own1
      let i11 ← key.GROUP_BYTES
      let i12 ← i11 + 33#usize
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := i12, «end» }
      let r1 ← key.Share.of_vectors val me a3 s4
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i13 ← «end» + 65#usize
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := «end», «end» := i13 }
        let r2 ← seed_engine.keys.Origin.decode s5
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut val1.setup)
          let i14 ← «end» + 65#usize
          let s7 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := i14 }
          let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
          let a4 := to_slice_mut_back1 s8
          ok (core.result.Result.Ok { val1 with origin := val2, setup := a4 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Share (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::fits]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.fits
  (self : key.Share) (keys : seed_engine.keys.Keys) : Result Bool := do
  let b ← key.Share.matches self keys
  if b
  then
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.setup ()
    let z ← seed_engine.keys.Keys.digest keys
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let z1 ← key.bound self s1
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    seed_engine.hash.same s s2
  else ok false

/-- [nunatak_cores::key::{nunatak_cores::key::Share}::report]:
    Source: 'nunatak-cores/src/key.rs' -/
def _root_.nunatak_cores.key.Share.report
  (self : key.Share) (keys : seed_engine.keys.Keys) :
  Result (Option seed_engine.keys.Report)
  := do
  let b ← key.Share.fits self keys
  if b
  then
    let a ← profile.Profile.encode self.group.profile
    let s ← lift (Array.to_slice a)
    let r ←
      seed_engine.keys.Report.of keys self.group.kid self.group.tr s
        self.origin
    ok (some r)
  else ok none

end nunatak_cores
