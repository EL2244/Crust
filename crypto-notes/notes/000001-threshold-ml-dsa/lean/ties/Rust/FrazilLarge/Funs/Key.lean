-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
import Rust.FrazilLarge.Funs.Profile
import Rust.FrazilLarge.Funs.ZeroizeSrcLib
import Rust.Std.Extra.FlattenedMut
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::key::CAPS]
    Source: 'frazil-large/src/key.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.key.CAPS : Array Std.U64 2#usize :=
  Array.make 2#usize [ 138100#u64, 1912958658#u64 ]

/-- [frazil_large::key::{frazil_large::key::Vectors}::put]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Vectors.put
  (self : key.Vectors) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ←
    large_engine.base.Planes.encode
      large_engine.base.Small.Insts.Large_engineBaseBaseU32 self.ring out
      17#usize
  let out2 ←
    large_engine.base.Planes.encode
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 self.gamma out1
      64#usize
  large_engine.base.Planes.encode
    large_engine.base.Q.Insts.Large_engineBaseBaseU32 self.turns out2 23#usize

/-- [frazil_large::key::GROUP_BYTES]
    Source: 'frazil-large/src/key.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.key.GROUP_BYTES : Result Std.Usize := do
  let i ← 2#usize * 64#usize
  let i1 ← profile.PROFILE_BYTES + i
  let i2 ← i1 + 32#usize
  let i3 ← 6#usize * 736#usize
  i2 + i3

/-- [frazil_large::key::{frazil_large::key::Group}::encode]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Group.encode (self : key.Group) : Result (alloc.vec.Vec Std.U8) := do
  let i ← key.GROUP_BYTES
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let a ← profile.Profile.encode self.profile
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice self.setup)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ← lift (Array.to_slice self.kid)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.pk { «end» := 32#usize }
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
  let s4 ← lift (Array.to_slice self.t)
  let s5 ← core.slice.SliceArray.as_flattened s4
  seed_engine.wire.put_values out4 s5 23#usize

/-- [frazil_large::key::{frazil_large::key::Group}::new]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Group.new
  (p : profile.Profile) (names : Array (Array Std.U8 64#usize) 2#usize)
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
  if whole
  then
    let a1 ← Array.index_usize names 0#usize
    let a2 ← Array.index_usize names 1#usize
    ok (some { profile := p, setup := a1, kid := a2, pk := pk1, t, a, tr })
  else ok none

/-- [frazil_large::key::VECTOR_BYTES]
    Source: 'frazil-large/src/key.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.key.VECTOR_BYTES : Result Std.Usize := do
  let i ← 8#usize * profile.BOTH
  let i1 ← i * 17#usize
  let i2 ← i1 / 8#usize
  let i3 ← 64#usize * profile.GAMMA
  let i4 ← i2 + i3
  i4 + 3680#usize

/-- [frazil_large::key::{frazil_large::key::Share}::bound]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Share.bound
  (self : key.Share) (keys : large_engine.keys.Keys) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let i ← key.VECTOR_BYTES
  let i1 ← i + 16#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let bytes ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let v2 ← key.Vectors.put self.vectors v1
  let v3 ← key.Group.encode self.group
  let s := alloc.vec.Vec.deref v3
  let i2 ← lift (UScalar.cast .U8 self.me)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.own ()
  let bytes1 := deref_mut_back v2
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
  let s3 := alloc.vec.Vec.deref v4
  let z ← large_engine.keys.Keys.encode keys
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v5
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil-large/keys") s5
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [frazil_large::key::{impl core::ops::drop::Drop for frazil_large::key::Share}::drop]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Share.Insts.CoreOpsDropDrop.drop
  (self : key.Share) : Result key.Share := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.keys
  ok { self with own := a, keys := a1 }

/-- [frazil_large::key::keys_digest]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.keys_digest
  (keys : large_engine.keys.Keys) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let z ← large_engine.keys.Keys.encode keys
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil-large/stored") s1
  let s2 ← lift (Array.to_slice a)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1

/-- [frazil_large::key::{frazil_large::key::Share}::new]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Share.new
  (group : key.Group) (keys : large_engine.keys.Keys) (vectors : key.Vectors)
  (fresh : Array Std.U8 32#usize) :
  Result key.Share
  := do
  let a := Array.repeat 32#usize 0#u8
  let me ← large_engine.keys.Keys.impl.me keys
  let a1 := Array.repeat 64#usize 0#u8
  let i ← key.VECTOR_BYTES
  let i1 ← i + 16#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let bytes ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes
  let v2 ← key.Vectors.put vectors v1
  let kept ← key.keys_digest keys
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice group.kid)
  let i2 ← lift (UScalar.cast .U8 me)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let bytes1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
  let s3 := alloc.vec.Vec.deref v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) kept
  let s4 := alloc.vec.Vec.deref v4
  let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
  let s6 ← seed_engine.hash.oracle (Rust.toStr "frazil-large/own") s5
  let (s7, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let (_, s8) ← mldsa.keccak.Stream.squeeze s6 s7
  let own := index_mut_back s8
  let z ← key.Share.bound { group, me, own, vectors, keys := a1 } keys
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  ok { group, me, own, vectors, keys := a2 }

/-- [frazil_large::key::stored]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.stored (p : profile.Profile) : Result Std.Usize := do
  if p.absent
  then profile.BOTH / 4#usize
  else ok profile.BOTH

/-- [frazil_large::key::{frazil_large::key::Vectors}::take]: loop body 0:
    Source: 'frazil-large/src/key.rs' -/
@[rust_loop_body]
def _root_.frazil_large.key.Vectors.take_loop.body
  (wide : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (turns : large_engine.base.Planes large_engine.base.Q Std.U32)
  («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32) × Std.U64)
    ((large_engine.base.Planes large_engine.base.Q Std.U32) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (turns, «over»))
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) wide
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        turns.data i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i4 ← i3 - 1#u64
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) wide
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i
    let i6 ← lift (core.num.U64.wrapping_sub i4 i5)
    let i7 ← i6 >>> 63#i32
    let over1 ← lift («over» ||| i7)
    let v2 := index_mut_back i2
    ok (cont (iter1, { turns with data := v2 }, over1))

/-- [frazil_large::key::{frazil_large::key::Vectors}::take]: loop 0:
    Source: 'frazil-large/src/key.rs' -/
@[rust_loop]
def _root_.frazil_large.key.Vectors.take_loop
  (iter : core.ops.range.Range Std.Usize)
  (turns : large_engine.base.Planes large_engine.base.Q Std.U32)
  («over» : Std.U64) (wide : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result ((large_engine.base.Planes large_engine.base.Q Std.U32) × Std.U64)
  := do
  loop
    (fun (iter1, turns1, over1) => key.Vectors.take_loop.body wide iter1 turns1
      over1)
    (iter, turns, «over»)

/-- [frazil_large::key::{frazil_large::key::Vectors}::take]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Vectors.take
  (p : profile.Profile) (b : Slice Std.U8) :
  Result (core.result.Result key.Vectors seed_engine.Abort)
  := do
  let wires ← key.stored p
  let first ← large_engine.base.Ring.bytes 8#usize wires 17#usize
  let second ← large_engine.base.Ring.bytes 8#usize profile.GAMMA 64#usize
  let i := Slice.len b
  let i1 ← first + second
  let i2 ← i1 + 3680#usize
  if i != i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
        { «end» := first }
    let r ←
      large_engine.base.Planes.decode
        large_engine.base.Small.Insts.Large_engineBaseBaseU32 s 8#usize wires
        17#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 ← first + second
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := first, «end» := i3 }
      let r1 ←
        large_engine.base.Planes.decode
          large_engine.base.Wide.Insts.Large_engineBaseBaseU64 s1 8#usize
          profile.GAMMA 64#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i4 ← Array.index_usize profile.PLACES 0#usize
        let turns ←
          large_engine.base.Planes.new
            large_engine.base.Q.Insts.Large_engineBaseBaseU32 1#usize i4
        let i5 ← Array.index_usize profile.PLACES 0#usize
        let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i5
        let wide ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) wide
        let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
        let i6 ← first + second
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := i6 }
        let s4 ← seed_engine.wire.add_wide s2 s3 23#usize true
        let i7 ← Array.index_usize profile.PLACES 0#usize
        let v2 := deref_mut_back1 s4
        let wide1 := deref_mut_back v2
        let (turns1, «over») ←
          key.Vectors.take_loop { start := 0#usize, «end» := i7 } turns 0#u64
            wide1
        let b1 ← ct.open core.core.marker.CopyBool («over» != 0#u64)
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else
          ok (core.result.Result.Ok
            { ring := val, gamma := val1, turns := turns1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Vectors (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Vectors (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_large::key::listed]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.listed
  (keys : large_engine.keys.Keys) (kems : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i := Slice.len kems
  let t ← large_engine.keys.Keys.impl.terms keys
  if i != t.n
  then ok false
  else
    let o ← large_engine.setup.holders kems
    match o with
    | none => ok false
    | some holders =>
      let a ← large_engine.keys.Keys.impl.holders keys
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a holders

/-- [frazil_large::key::{frazil_large::key::Group}::decode]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Group.decode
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
      let names := Array.repeat 2#usize a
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
          { «end» := 128#usize }
      let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
      let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut rho)
      let s6 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b1
          { start := 128#usize, «end» := 160#usize }
      let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
      let (s8, to_slice_mut_back2) ← lift (Array.to_slice_mut t)
      let (s9, as_flattened_mut_back1) ←
        core.slice.SliceArray.as_flattened_mut s8
      let s10 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b1
          { start := 160#usize }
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
        let rho1 := to_slice_mut_back1 s7
        let s14 := as_flattened_mut_back1 s12
        let t1 := to_slice_mut_back2 s14
        let o1 ← key.Group.new profile1 (Array.make 2#usize [ a2, a3 ]) rho1 t1
        core.option.Option.ok_or o1 seed_engine.Abort.Malformed
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Group (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_large::key::STACK]
    Source: 'frazil-large/src/key.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.key.STACK : Result Std.Usize := 1#usize <<< 16#i32

/-- [frazil_large::key::{impl core::clone::Clone for frazil_large::key::Group}::clone]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Group.Insts.CoreCloneClone.clone
  (self : key.Group) : Result key.Group := do
  let p ← profile.Profile.Insts.CoreCloneClone.clone self.profile
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.setup
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.kid
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.pk
  let a2 ←
    core.array.CloneArray.clone (core.clone.CloneArray 256#usize
      core.clone.CloneU32) self.t
  let m ← mldsa.ring.Matrix.Insts.CoreCloneClone.clone self.a
  let a3 ← core.array.CloneArray.clone core.clone.CloneU8 self.tr
  ok
    { profile := p, setup := a, kid := a1, pk := v, t := a2, a := m, tr := a3 }

/-- Trait implementation: [frazil_large::key::{impl core::clone::Clone for frazil_large::key::Group}]
    Source: 'frazil-large/src/key.rs' -/
@[reducible]
def _root_.frazil_large.key.Group.Insts.CoreCloneClone : core.clone.Clone key.Group := {
  clone := key.Group.Insts.CoreCloneClone.clone
}

/-- [frazil_large::key::{frazil_large::key::Group}::profile]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Group.impl.profile (self : key.Group) : Result profile.Profile := do
  ok self.profile

/-- [frazil_large::key::{frazil_large::key::Group}::kid]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Group.impl.kid
  (self : key.Group) : Result (Array Std.U8 64#usize) := do
  ok self.kid

/-- [frazil_large::key::{frazil_large::key::Group}::tr]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Group.impl.tr (self : key.Group) : Result (Array Std.U8 64#usize) := do
  ok self.tr

/-- [frazil_large::key::{frazil_large::key::Group}::pk]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Group.impl.pk (self : key.Group) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- Trait implementation: [frazil_large::key::{impl core::ops::drop::Drop for frazil_large::key::Share}]
    Source: 'frazil-large/src/key.rs' -/
@[reducible]
def _root_.frazil_large.key.Share.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.Share := {
  drop := key.Share.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_large::key::{frazil_large::key::Share}::group]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Share.impl.group (self : key.Share) : Result key.Group := do
  ok self.group

/-- [frazil_large::key::{frazil_large::key::Share}::stored_bytes]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Share.stored_bytes (self : key.Share) : Result Std.Usize := do
  let i ← key.GROUP_BYTES
  let i1 ← i + 97#usize
  let i2 ← key.VECTOR_BYTES
  let i3 ← i1 + i2
  let i4 ← profile.BOTH - self.vectors.ring.count
  let i5 ← 17#usize * i4
  i3 - i5

/-- [frazil_large::key::{frazil_large::key::Share}::encode]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Share.encode
  (self : key.Share) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i ← key.Share.stored_bytes self
  let i1 ← i + 16#usize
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
  let v11 ← key.Vectors.put self.vectors v10
  ok (deref_mut_back4 v11)

/-- [frazil_large::key::{frazil_large::key::Share}::decode]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Share.decode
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
      if me >= val.profile.terms.n
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let i6 ← key.GROUP_BYTES
        let i7 ← i6 + 97#usize
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := i7 }
        let r1 ← key.Vectors.take val.profile s1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a := Array.repeat 32#usize 0#u8
          let a1 := Array.repeat 64#usize 0#u8
          let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a)
          let i8 ← key.GROUP_BYTES
          let i9 ← i8 + 1#usize
          let i10 ← key.GROUP_BYTES
          let i11 ← i10 + 33#usize
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := i9, «end» := i11 }
          let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
          let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
          let i12 ← key.GROUP_BYTES
          let i13 ← i12 + 33#usize
          let i14 ← key.GROUP_BYTES
          let i15 ← i14 + 97#usize
          let s6 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := i13, «end» := i15 }
          let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
          let a2 := to_slice_mut_back s4
          let a3 := to_slice_mut_back1 s7
          ok (core.result.Result.Ok
            { group := val, me, own := a2, vectors := val1, keys := a3 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Share (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_large::key::{frazil_large::key::Share}::fits]:
    Source: 'frazil-large/src/key.rs' -/
def _root_.frazil_large.key.Share.fits
  (self : key.Share) (keys : large_engine.keys.Keys) : Result Bool := do
  let b ← profile.Profile.fits self.group.profile keys
  let names : Bool ←
    if b
    then
      do
      let a ← large_engine.keys.Keys.impl.name keys
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a
        self.group.setup
    else ok false
  if names
  then
    let i ← large_engine.keys.Keys.impl.me keys
    if i = self.me
    then
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.keys ()
      let z ← key.Share.bound self keys
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      seed_engine.hash.same s s1
    else ok false
  else ok false

end frazil_large
