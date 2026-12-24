-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::key::GROUP_BYTES]
    Source: 'frazil/src/key.rs' -/
@[global_simps, irreducible]
def _root_.frazil.key.GROUP_BYTES : Result Std.Usize := do
  let i ← 3#usize * 64#usize
  let i1 ← profile.PROFILE_BYTES + i
  let i2 ← i1 + 32#usize
  let i3 ← 6#usize * 736#usize
  i2 + i3

/-- [frazil::key::STACK]
    Source: 'frazil/src/key.rs' -/
@[global_simps, irreducible]
def _root_.frazil.key.STACK : Result Std.Usize := 1#usize <<< 16#i32

/-- [frazil::key::CAPS]
    Source: 'frazil/src/key.rs' -/
@[global_simps, irreducible]
def _root_.frazil.key.CAPS : Array Std.U64 2#usize :=
  Array.make 2#usize [ 138100#u64, 1912958658#u64 ]

/-- [frazil::key::{impl core::clone::Clone for frazil::key::Group}::clone]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Group.Insts.CoreCloneClone.clone
  (self : key.Group) : Result key.Group := do
  let p ← profile.Profile.Insts.CoreCloneClone.clone self.profile
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.holders
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.setup
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.kid
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.pk
  let a3 ←
    core.array.CloneArray.clone (core.clone.CloneArray 256#usize
      core.clone.CloneU32) self.t
  let m ← mldsa.ring.Matrix.Insts.CoreCloneClone.clone self.a
  let a4 ← core.array.CloneArray.clone core.clone.CloneU8 self.tr
  ok
    {
      profile := p,
      holders := a,
      setup := a1,
      kid := a2,
      pk := v,
      t := a3,
      a := m,
      tr := a4
    }

/-- Trait implementation: [frazil::key::{impl core::clone::Clone for frazil::key::Group}]
    Source: 'frazil/src/key.rs' -/
@[reducible]
def _root_.frazil.key.Group.Insts.CoreCloneClone : core.clone.Clone key.Group := {
  clone := key.Group.Insts.CoreCloneClone.clone
}

/-- [frazil::key::{frazil::key::Group}::new]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Group.new
  (p : profile.Profile) (names : Array (Array Std.U8 64#usize) 3#usize)
  (rho : Array Std.U8 32#usize) (t : Array (Array Std.U32 256#usize) 6#usize) :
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
  let holders ← Array.index_usize names 0#usize
  let setup ← Array.index_usize names 1#usize
  let kid ← Array.index_usize names 2#usize
  if whole
  then ok (some { profile := p, holders, setup, kid, pk := pk1, t, a, tr })
  else ok none

/-- [frazil::key::{frazil::key::Group}::pk]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Group.impl.pk (self : key.Group) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [frazil::key::{frazil::key::Group}::t]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Group.impl.t
  (self : key.Group) : Result (Array (Array Std.U32 256#usize) 6#usize) := do
  ok self.t

/-- [frazil::key::{frazil::key::Group}::matrix]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Group.matrix (self : key.Group) : Result mldsa.ring.Matrix := do
  ok self.a

/-- [frazil::key::{frazil::key::Group}::tr]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Group.impl.tr (self : key.Group) : Result (Array Std.U8 64#usize) := do
  ok self.tr

/-- [frazil::key::{frazil::key::Group}::encode]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Group.encode (self : key.Group) : Result (alloc.vec.Vec Std.U8) := do
  let i ← key.GROUP_BYTES
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let a ← profile.Profile.encode self.profile
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice self.holders)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ← lift (Array.to_slice self.setup)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 ← lift (Array.to_slice self.kid)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.pk { «end» := 32#usize }
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s4
  let s5 ← lift (Array.to_slice self.t)
  let s6 ← core.slice.SliceArray.as_flattened s5
  seed_engine.wire.put_values out5 s6 23#usize

/-- [frazil::key::{frazil::key::Group}::decode]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Group.decode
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
        { «end» := profile.PROFILE_BYTES }
    let o ← profile.Profile.decode s
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some profile1 =>
      let a := Array.repeat 64#usize 0#u8
      let names := Array.repeat 3#usize a
      let rho := Array.repeat 32#usize 0#u8
      let a1 := Array.repeat 256#usize 0#u32
      let t := Array.repeat 6#usize a1
      let b1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := profile.PROFILE_BYTES }
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut names)
      let (s2, as_flattened_mut_back) ←
        core.slice.SliceArray.as_flattened_mut s1
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b1
          { «end» := 192#usize }
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
      let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut rho)
      let s6 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b1
          { start := 192#usize, «end» := 224#usize }
      let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
      let (s8, to_slice_mut_back2) ← lift (Array.to_slice_mut t)
      let (s9, as_flattened_mut_back1) ←
        core.slice.SliceArray.as_flattened_mut s8
      let s10 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b1
          { start := 224#usize }
      let r ← seed_engine.wire.take_residues s10 1536#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s11 := alloc.vec.Vec.deref val
        let s12 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s9 s11
        let s13 := as_flattened_mut_back s4
        let names1 := to_slice_mut_back s13
        let a2 ← Array.index_usize names1 0#usize
        let a3 ← Array.index_usize names1 1#usize
        let a4 ← Array.index_usize names1 2#usize
        let rho1 := to_slice_mut_back1 s7
        let s14 := as_flattened_mut_back1 s12
        let t1 := to_slice_mut_back2 s14
        let o1 ←
          key.Group.new profile1 (Array.make 3#usize [ a2, a3, a4 ]) rho1 t1
        core.option.Option.ok_or o1 seed_engine.Abort.Malformed
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Group (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil::key::{impl core::ops::drop::Drop for frazil::key::Share}::drop]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.Insts.CoreOpsDropDrop.drop
  (self : key.Share) : Result key.Share := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.lanes
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.ring
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.gamma
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.keys
  ok { self with own := a, lanes := v, ring := v1, gamma := v2, keys := a1 }

/-- Trait implementation: [frazil::key::{impl core::ops::drop::Drop for frazil::key::Share}]
    Source: 'frazil/src/key.rs' -/
@[reducible]
def _root_.frazil.key.Share.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.Share := {
  drop := key.Share.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::key::vector_bytes]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.vector_bytes (p : profile.Profile) : Result Std.Usize := do
  let i ← profile.Profile.stored_lanes p
  let i1 ← i * 3680#usize
  let s ← profile.Profile.small p
  let i2 ← s.m * profile.BOTH
  let i3 ← profile.Profile.held p
  let i4 ← seed_engine.wire.bytes i2 i3
  let i5 ← p.slots * i4
  let i6 ← i1 + i5
  let i7 ← seed_engine.wire.bytes profile.GAMMA 49#usize
  i6 + i7

/-- [frazil::key::read]: loop body 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop_body]
def _root_.frazil.key.read_loop.body
  (bound : Std.U64) (out : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← bound - 1#u64
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i3 ← lift (core.num.U64.wrapping_sub i1 i2)
    let i4 ← i3 >>> 63#i32
    let over1 ← lift («over» ||| i4)
    ok (cont (iter1, over1))

/-- [frazil::key::read]: loop 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop]
def _root_.frazil.key.read_loop
  (iter : core.ops.range.Range Std.Usize) (bound : Std.U64) («over» : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => key.read_loop.body bound out iter1 over1)
    (iter, «over»)

/-- [frazil::key::read]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.read
  (b : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) (bits : Std.Usize)
  (bound : Std.U64) («over» : Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × Std.Usize × Std.U64)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let len ← seed_engine.wire.bytes count bits
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let i ← «at» + len
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := «at», «end» := i }
  let s2 ← seed_engine.wire.add_wide s s1 bits true
  let out1 := deref_mut_back s2
  let over1 ←
    key.read_loop { start := 0#usize, «end» := count } bound «over» out1
  let at1 ← «at» + len
  ok (out1, at1, over1)

/-- [frazil::key::read_lane]: loop body 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop_body]
def _root_.frazil.key.read_lane_loop.body
  (wide : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (lane : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) wide
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        lane i
    let i2 ← lift (UScalar.cast .U32 i1)
    let lane1 := index_mut_back i2
    ok (cont (iter1, lane1))

/-- [frazil::key::read_lane]: loop 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop]
def _root_.frazil.key.read_lane_loop
  (iter : core.ops.range.Range Std.Usize)
  (wide : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (lane : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, lane1) => key.read_lane_loop.body wide iter1 lane1)
    (iter, lane)

/-- [frazil::key::read_lane]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.read_lane
  (b : Slice Std.U8) («at» : Std.Usize) («over» : Std.U64) :
  Result ((alloc.vec.Vec Std.U32) × Std.Usize × Std.U64)
  := do
  let i ← Array.index_usize profile.PLACES 0#usize
  let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let (v, at1, over1) ← key.read b «at» i 23#usize i1 «over»
  let wide ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 ← Array.index_usize profile.PLACES 0#usize
  let lane ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let i3 := alloc.vec.Vec.len lane
  let lane1 ← key.read_lane_loop { start := 0#usize, «end» := i3 } wide lane
  ok (lane1, at1, over1)

/-- [frazil::key::{frazil::key::Share}::put_vectors]: loop body 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop_body]
def _root_.frazil.key.Share.put_vectors_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v s
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← seed_engine.wire.put_values out s1 23#usize
    ok (cont (iter1, out1))

/-- [frazil::key::{frazil::key::Share}::put_vectors]: loop 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop]
def _root_.frazil.key.Share.put_vectors_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.Share.put_vectors_loop0.body v iter1 out1)
    (iter, out)

/-- [frazil::key::{frazil::key::Share}::put_vectors]: loop body 1:
    Source: 'frazil/src/key.rs' -/
@[rust_loop_body]
def _root_.frazil.key.Share.put_vectors_loop1.body
  (g : key.Group) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v s
    let s1 := alloc.vec.Vec.deref v1
    let i ← profile.Profile.held g.profile
    let out1 ← seed_engine.wire.put_wide out s1 i
    ok (cont (iter1, out1))

/-- [frazil::key::{frazil::key::Share}::put_vectors]: loop 1:
    Source: 'frazil/src/key.rs' -/
@[rust_loop]
def _root_.frazil.key.Share.put_vectors_loop1
  (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.Share.put_vectors_loop1.body g v iter1 out1)
    (iter, out)

/-- [frazil::key::{frazil::key::Share}::put_vectors]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.put_vectors
  (self : key.Share) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.lanes
  let out1 ←
    key.Share.put_vectors_loop0 { start := 0#usize, «end» := i } self.lanes out
  let i1 := alloc.vec.Vec.len self.ring
  let out2 ←
    key.Share.put_vectors_loop1 { start := 0#usize, «end» := i1 } self.group
      self.ring out1
  let s := alloc.vec.Vec.deref self.gamma
  seed_engine.wire.put_wide out2 s 49#usize

/-- [frazil::key::bound]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.bound
  (share : key.Share) (keys : seed_engine.keys.Keys) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← key.vector_bytes share.group.profile
  let i1 ← i + 8#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let vectors ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors
  let v2 ← key.Share.put_vectors share v1
  let group ← key.Group.encode share.group
  let i2 ← lift (UScalar.cast .U8 keys.me)
  let b ← seed_engine.sealed.Keys.sealed keys
  if b
  then
    let s := alloc.vec.Vec.deref group
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
    let vectors1 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) vectors1
    let s3 := alloc.vec.Vec.deref v3
    let z ← seed_engine.keys.Keys.digest keys
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
    seed_engine.hash.digest (Rust.toStr "frazil/keys") s5
  else
    let s := alloc.vec.Vec.deref group
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
    let vectors1 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) vectors1
    let s3 := alloc.vec.Vec.deref v3
    let z ← seed_engine.keys.Keys.encode keys
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s4 := alloc.vec.Vec.deref v4
    let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
    seed_engine.hash.digest (Rust.toStr "frazil/keys") s5

/-- [frazil::key::{frazil::key::Share}::group]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.impl.group (self : key.Share) : Result key.Group := do
  ok self.group

/-- [frazil::key::{frazil::key::Share}::me]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.impl.me (self : key.Share) : Result Std.Usize := do
  ok self.me

/-- [frazil::key::{frazil::key::Share}::new]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.new
  (group : key.Group) (keys : seed_engine.keys.Keys)
  (t : ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec
  Std.U64)) × (alloc.vec.Vec Std.U64))) (fresh : Array Std.U8 32#usize) :
  Result key.Share
  := do
  let (lanes, ring, gamma) := t
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  let b ← sealed.Profile.sealed group.profile
  if b
  then
    let a2 ←
      key.bound
        { group, me := keys.me, own := a, lanes, ring, gamma, keys := a1 } keys
    ok { group, me := keys.me, own := a, lanes, ring, gamma, keys := a2 }
  else
    let i ← key.vector_bytes group.profile
    let v := alloc.vec.Vec.with_capacity Std.U8 i
    let vectors ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) vectors
    let v2 ←
      key.Share.put_vectors
        { group, me := keys.me, own := a, lanes, ring, gamma, keys := a1 } v1
    let s ← lift (Array.to_slice fresh)
    let s1 ← lift (Array.to_slice group.kid)
    let i1 ← lift (UScalar.cast .U8 keys.me)
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
    let vectors1 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) vectors1
    let s3 := alloc.vec.Vec.deref v3
    let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
    let s5 ← seed_engine.hash.oracle (Rust.toStr "frazil/own") s4
    let (s6, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
    let own := index_mut_back s7
    let a2 ←
      key.bound { group, me := keys.me, own, lanes, ring, gamma, keys := a1 }
        keys
    ok { group, me := keys.me, own, lanes, ring, gamma, keys := a2 }

/-- [frazil::key::{frazil::key::Share}::stored_bytes]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.stored_bytes (self : key.Share) : Result Std.Usize := do
  let i ← key.GROUP_BYTES
  let i1 ← i + 97#usize
  let i2 ← key.vector_bytes self.group.profile
  i1 + i2

/-- [frazil::key::{frazil::key::Share}::encode]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.encode
  (self : key.Share) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i ← key.Share.stored_bytes self
  let i1 ← i + 8#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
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
  let i2 ← lift (UScalar.cast .U8 self.me)
  let v5 ← alloc.vec.Vec.push v4 i2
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
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.keys ()
  let v9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s2
  let out4 := deref_mut_back3 v9
  let (v10, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out4
  let v11 ← key.Share.put_vectors self v10
  ok (deref_mut_back4 v11)

/-- [frazil::key::{frazil::key::Share}::read]: loop body 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop_body]
def _root_.frazil.key.Share.read_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  («over» : Std.U64) (lanes : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (Std.Usize × Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», «over», lanes))
  | some _ =>
    let (v, at1, over1) ← key.read_lane b «at» «over»
    let lanes1 ← alloc.vec.Vec.push lanes v
    ok (cont (iter1, at1, over1, lanes1))

/-- [frazil::key::{frazil::key::Share}::read]: loop 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop]
def _root_.frazil.key.Share.read_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  («over» : Std.U64) (lanes : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (Std.Usize × Std.U64 × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, at1, over1, lanes1) => key.Share.read_loop0.body b iter1 at1
      over1 lanes1)
    (iter, «at», «over», lanes)

/-- [frazil::key::{frazil::key::Share}::read]: loop body 1:
    Source: 'frazil/src/key.rs' -/
@[rust_loop_body]
def _root_.frazil.key.Share.read_loop1.body
  (b : Slice Std.U8) (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.Usize 2#usize)
  (i4 : Std.Usize) (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b1 : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b2 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) («over» : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) (Std.Usize × Std.U64 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», «over», v))
  | some _ =>
    let s1 ←
      profile.Profile.small
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b1,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b2,
          guards := g,
          levers := i9
        }
    let i10 ← s1.m * profile.BOTH
    let i11 ←
      profile.Profile.held
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b1,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b2,
          guards := g,
          levers := i9
        }
    let i12 ←
      profile.Profile.held
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b1,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b2,
          guards := g,
          levers := i9
        }
    let i13 ← 1#u64 <<< i12
    let (v1, at1, over1) ← key.read b «at» i10 i11 i13 «over»
    let v2 ← alloc.vec.Vec.push v v1
    ok (cont (iter1, at1, over1, v2))

/-- [frazil::key::{frazil::key::Share}::read]: loop 1:
    Source: 'frazil/src/key.rs' -/
@[rust_loop]
def _root_.frazil.key.Share.read_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (f : profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b1 : Bool) (s : profile.Seeds)
  (i7 : Std.Usize) (i8 : Std.U32) (b2 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  («at» : Std.Usize) («over» : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (Std.Usize × Std.U64 × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, at1, over1, v1) => key.Share.read_loop1.body b f i i1 i2 i3 a
      i4 r i5 i6 b1 s i7 i8 b2 g i9 iter1 at1 over1 v1)
    (iter, «at», «over», v)

/-- [frazil::key::{frazil::key::Share}::read]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.read
  (b : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let i := Slice.len b
  let i1 ← key.GROUP_BYTES
  let i2 ← i1 + 97#usize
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
      let i4 ← key.GROUP_BYTES
      let i5 ← Slice.index_usize b i4
      let me ← lift (UScalar.cast .Usize i5)
      let i6 ← key.GROUP_BYTES
      let «at» ← i6 + 97#usize
      if me >= val.profile.n
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let i7 := Slice.len b
        let i8 ← key.vector_bytes val.profile
        let i9 ← «at» + i8
        if i7 != i9
        then ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else
          let a := Array.repeat 32#usize 0#u8
          let a1 := Array.repeat 64#usize 0#u8
          let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a)
          let i10 ← key.GROUP_BYTES
          let i11 ← i10 + 1#usize
          let i12 ← key.GROUP_BYTES
          let i13 ← i12 + 33#usize
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := i11, «end» := i13 }
          let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
          let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
          let i14 ← key.GROUP_BYTES
          let i15 ← i14 + 33#usize
          let i16 ← key.GROUP_BYTES
          let i17 ← i16 + 97#usize
          let s5 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := i15, «end» := i17 }
          let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
          let i18 ← profile.Profile.stored_lanes val.profile
          let keys := to_slice_mut_back1 s6
          let own := to_slice_mut_back s3
          let (at1, «over», v) ←
            key.Share.read_loop0 { start := 0#usize, «end» := i18 } b «at»
              0#u64 (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
          let (at2, over1, v1) ←
            key.Share.read_loop1
              { start := 0#usize, «end» := val.profile.slots } b
              val.profile.form val.profile.t val.profile.n val.profile.f
              val.profile.slots val.profile.panels val.profile.digits
              val.profile.row val.profile.last val.profile.level
              val.profile.late val.profile.seeds val.profile.cheaters
              val.profile.signers val.profile.firm val.profile.guards
              val.profile.levers at1 «over» (alloc.vec.Vec.new (alloc.vec.Vec
              Std.U64))
          let i19 ← seed_engine.large.P
          let (v2, _, over2) ← key.read b at2 profile.GAMMA 49#usize i19 over1
          let b1 ← ct.open core.core.marker.CopyBool (over2 != 0#u64)
          if b1
          then ok (core.result.Result.Err seed_engine.Abort.Malformed)
          else
            ok (core.result.Result.Ok
              {
                group := val,
                me,
                own,
                lanes := v,
                ring := v1,
                gamma := v2,
                keys
              })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil::key::{frazil::key::Share}::decode]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.decode
  (b : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  key.Share.read b

/-- [frazil::key::{frazil::key::Share}::fits]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.fits
  (self : key.Share) (keys : seed_engine.keys.Keys) : Result Bool := do
  let b ← sealed.Profile.sealed self.group.profile
  let b1 ← seed_engine.sealed.Keys.sealed keys
  if b != b1
  then ok false
  else
    let b2 ← seed_engine.sealed.Keys.sealed keys
    if b2
    then
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.own ()
      let a := Array.repeat 32#usize 0#u8
      let s1 ← lift (Array.to_slice a)
      let b3 ← seed_engine.hash.same s s1
      if b3
      then
        let b4 ← profile.Profile.fits_keys self.group.profile keys
        let names : Bool ←
          if b4
          then
            do
            let b5 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                keys.terms.holders self.group.holders
            if b5
            then
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                keys.name self.group.setup
            else ok false
          else ok false
        if names
        then
          if keys.me = self.me
          then
            let s2 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.keys
                ()
            let a1 ← key.bound self keys
            let s3 ← lift (Array.to_slice a1)
            seed_engine.hash.same s2 s3
          else ok false
        else ok false
      else ok false
    else
      let b3 ← profile.Profile.fits_keys self.group.profile keys
      let names : Bool ←
        if b3
        then
          do
          let b4 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              keys.terms.holders self.group.holders
          if b4
          then
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              keys.name self.group.setup
          else ok false
        else ok false
      if names
      then
        if keys.me = self.me
        then
          let s ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.keys ()
          let a ← key.bound self keys
          let s1 ← lift (Array.to_slice a)
          seed_engine.hash.same s s1
        else ok false
      else ok false

/-- [frazil::key::{frazil::key::Share}::digest]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.digest
  (self : key.Share) : Result (zeroize.Zeroizing (Array Std.U8 64#usize)) := do
  let i ← key.vector_bytes self.group.profile
  let i1 ← i + 8#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let vectors ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors
  let v2 ← key.Share.put_vectors self v1
  let v3 ← key.Group.encode self.group
  let s := alloc.vec.Vec.deref v3
  let i2 ← lift (UScalar.cast .U8 self.me)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let vectors1 := deref_mut_back v2
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors1
  let s2 := alloc.vec.Vec.deref v4
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil/share") s3
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [frazil::key::{frazil::key::Share}::report]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.Share.report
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
        seed_engine.keys.Origin.Run
    ok (some r)
  else ok none

/-- [frazil::key::layer]: loop body 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop_body]
def _root_.frazil.key.layer_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize)
  (l : seed_engine.keys.Long) (i2 : Std.Usize) (i3 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t : seed_engine.keys.Tag) (o : seed_engine.keys.Origin)
  (a2 : Array Std.U8 64#usize) (o1 : Option seed_engine.sealed.Hedge)
  (kid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some l1 =>
    if l1 != i3
    then
      let s ← lift (Array.to_slice kid)
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
      let (v5, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          out
      let (a3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v5 l1
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
      let s3 ←
        seed_engine.keys.Keys.pair
          {
            terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
            me := i3,
            «name» := a1,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t,
            origin := o,
            salt := a2,
            «seal» := o1
          } l1 (Rust.toStr "frazil/layer") s1 s2
      let a4 := to_slice_mut_back s3
      let v6 := index_mut_back a4
      let out1 := deref_mut_back v6
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil::key::layer]: loop 0:
    Source: 'frazil/src/key.rs' -/
@[rust_loop]
def _root_.frazil.key.layer_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long) (i2 : Std.Usize)
  (i3 : Std.Usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t : seed_engine.keys.Tag)
  (o : seed_engine.keys.Origin) (a2 : Array Std.U8 64#usize)
  (o1 : Option seed_engine.sealed.Hedge) (kid : Array Std.U8 64#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, out1) => key.layer_loop.body i i1 a l i2 i3 a1 v v1 v2 v3 v4 t
      o a2 o1 kid iter1 out1)
    (iter, out)

/-- [frazil::key::layer]:
    Source: 'frazil/src/key.rs' -/
def _root_.frazil.key.layer
  (keys : seed_engine.keys.Keys) (kid : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let a := Array.repeat 32#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8) a
      keys.terms.n
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) out
  let i := alloc.vec.Vec.len v1
  key.layer_loop { start := 0#usize, «end» := i } keys.terms.n keys.terms.f
    keys.terms.holders keys.terms.long keys.terms.slots keys.me keys.name
    keys.pairs keys.sets keys.seeds keys.crews keys.covers keys.tag keys.origin
    keys.salt keys.seal kid out

end frazil
