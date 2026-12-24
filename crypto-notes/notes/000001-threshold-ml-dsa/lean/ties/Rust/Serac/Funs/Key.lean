-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::key::lagged]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.lagged_loop0.body
  (v : Array Std.I32 256#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i1 ← b + i
    let i2 ← Array.index_usize v i1
    let i3 ← Array.index_usize v b
    let i4 ← lift (core.num.I32.wrapping_mul i2 i3)
    let sum1 ← lift (core.num.I32.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [serac::key::lagged]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.lagged_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I32 256#usize)
  (i : Std.Usize) (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => key.lagged_loop0.body v i iter1 sum1)
    (iter, sum)

/-- [serac::key::lagged]: loop body 1:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.lagged_loop1.body
  (v : Array Std.I32 256#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i1 ← b + i
    let i2 ← i1 - 256#usize
    let i3 ← Array.index_usize v i2
    let i4 ← Array.index_usize v b
    let i5 ← lift (core.num.I32.wrapping_mul i3 i4)
    let sum1 ← lift (core.num.I32.wrapping_sub sum i5)
    ok (cont (iter1, sum1))

/-- [serac::key::lagged]: loop 1:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.lagged_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I32 256#usize)
  (i : Std.Usize) (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => key.lagged_loop1.body v i iter1 sum1)
    (iter, sum)

/-- [serac::key::lagged]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.lagged
  (v : Array Std.I32 256#usize) (i : Std.Usize) : Result Std.I32 := do
  let i1 ← 256#usize - i
  let sum ← key.lagged_loop0 { start := 0#usize, «end» := i1 } v i 0#i32
  let i2 ← 256#usize - i
  key.lagged_loop1 { start := i2, «end» := 256#usize } v i sum

/-- [serac::key::correlation]: loop body 1:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.correlation_loop0_loop0.body
  (v : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let a ← Slice.index_usize v l
    let i2 ← key.lagged a i
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let a1 ← Array.update out i i4
    ok (cont (iter1, a1))

/-- [serac::key::correlation]: loop 1:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.correlation_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (out : Array Std.I64 128#usize) (l : Std.Usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, out1) => key.correlation_loop0_loop0.body v l iter1 out1)
    (iter, out)

/-- [serac::key::correlation]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.correlation_loop0.body
  (v : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      key.correlation_loop0_loop0 { start := 0#usize, «end» := 128#usize } v
        out l
    ok (cont (iter1, out1))

/-- [serac::key::correlation]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.correlation_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (out : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, out1) => key.correlation_loop0.body v iter1 out1)
    (iter, out)

/-- [serac::key::correlation]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.correlation
  (v : Slice (Array Std.I32 256#usize)) :
  Result (Array Std.I64 128#usize)
  := do
  let out := Array.repeat 128#usize 0#i64
  let i := Slice.len v
  key.correlation_loop0 { start := 0#usize, «end» := i } v out

/-- [serac::sealed::{serac::key::Share}::answer_keys]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Share.answer_keys
  (self : key.Share) (view1 : Array Std.U8 64#usize) :
  Result (Option (seed_engine.prime.Six × seed_engine.k.K))
  := do
  if self.group.profile.sealed
  then
    let s ← lift (Array.to_slice self.group.kid)
    let s1 ← lift (Array.to_slice view1)
    let i ← lift (UScalar.cast .U8 self.me)
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let s4 ← seed_engine.hash.prf self.own (Rust.toStr "serac/sealed-key-p") s3
    let (s5, _) ← seed_engine.prime.Six.draw s4
    let s6 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let s7 ← seed_engine.hash.prf self.own (Rust.toStr "serac/sealed-key-k") s6
    let (k, _) ← seed_engine.k.K.draw s7
    ok (some (s5, k))
  else ok none

/-- [serac::sealed::{serac::key::Share}::seed]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Share.seed
  (self : key.Share) (rid : Array Std.U8 64#usize) (k : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let i ← lift (UScalar.cast .U8 self.me)
  let i1 ← lift (UScalar.cast .U8 k)
  let s ← lift (Array.to_slice self.group.kid)
  let s1 ← lift (Array.to_slice rid)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← seed_engine.hash.prf self.own (Rust.toStr "serac/seed") s3
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  ok (to_slice_mut_back s6)

/-- [serac::key::{impl core::clone::Clone for serac::key::Group}::clone]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Group.Insts.CoreCloneClone.clone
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

/-- [serac::key::spread]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.spread_loop.body
  (v : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize v i
    let i2 ← Array.index_usize v i
    let i3 ← lift (core.num.I64.wrapping_mul i1 i2)
    let sum1 ← lift (core.num.I64.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [serac::key::spread]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.spread_loop
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I64 128#usize)
  (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => key.spread_loop.body v iter1 sum1)
    (iter, sum)

/-- [serac::key::spread]:
    Source: 'serac/src/key.rs' -/
@[reducible]
def _root_.serac.key.spread (v : Array Std.I64 128#usize) : Result Std.I64 := do
  key.spread_loop { start := 1#usize, «end» := 128#usize } v 0#i64

/-- [serac::key::put_ks]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.put_ks_loop.body
  (values : Slice seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize values i
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [serac::key::put_ks]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.put_ks_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice seed_engine.k.K) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.put_ks_loop.body values iter1 out1)
    (iter, out)

/-- [serac::key::put_ks]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.put_ks
  (out : alloc.vec.Vec Std.U8) (values : Slice seed_engine.k.K) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  key.put_ks_loop { start := 0#usize, «end» := i } out values

/-- [serac::key::put_fs]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.put_fs_loop.body
  (values : Slice seed_engine.fq.F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize values i
    let out1 ← seed_engine.wire.put_f out f
    ok (cont (iter1, out1))

/-- [serac::key::put_fs]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.put_fs_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice seed_engine.fq.F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.put_fs_loop.body values iter1 out1)
    (iter, out)

/-- [serac::key::put_fs]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.put_fs
  (out : alloc.vec.Vec Std.U8) (values : Slice seed_engine.fq.F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  key.put_fs_loop { start := 0#usize, «end» := i } out values

/-- [serac::key::put_polys]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.put_polys_loop.body
  (values : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize values i
    let s ← lift (Array.to_slice a)
    let out1 ← seed_engine.wire.put_values out s 23#usize
    ok (cont (iter1, out1))

/-- [serac::key::put_polys]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.put_polys_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (values : Slice (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.put_polys_loop.body values iter1 out1)
    (iter, out)

/-- [serac::key::put_polys]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.put_polys
  (out : alloc.vec.Vec Std.U8) (values : Slice (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  key.put_polys_loop { start := 0#usize, «end» := i } out values

/-- [serac::key::{serac::key::Share}::put_vectors]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.Share.put_vectors_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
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
    let out1 ← seed_engine.wire.put_wide out s1 17#usize
    ok (cont (iter1, out1))

/-- [serac::key::{serac::key::Share}::put_vectors]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.Share.put_vectors_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.Share.put_vectors_loop.body v iter1 out1)
    (iter, out)

/-- [serac::key::{serac::key::Share}::put_vectors]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.put_vectors
  (self : key.Share) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref self.s1
  let out1 ← key.put_polys out s
  let s1 := alloc.vec.Vec.deref self.s2
  let out2 ← key.put_polys out1 s1
  let i := alloc.vec.Vec.len self.ring
  let out3 ←
    key.Share.put_vectors_loop { start := 0#usize, «end» := i } self.ring out2
  let s2 := alloc.vec.Vec.deref self.gamma
  let out4 ← seed_engine.wire.put_wide out3 s2 49#usize
  let (v, v1) := self.tag
  let s3 := alloc.vec.Vec.deref v
  let out5 ← key.put_fs out4 s3
  let s4 := alloc.vec.Vec.deref v1
  let out6 ← key.put_ks out5 s4
  let (v2, v3) := self.tags
  let s5 := alloc.vec.Vec.deref v2
  let out7 ← key.put_fs out6 s5
  let s6 := alloc.vec.Vec.deref v3
  let out8 ← key.put_ks out7 s6
  let s7 := alloc.vec.Vec.deref self.sigmas
  key.put_fs out8 s7

/-- [serac::key::tagged]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.tagged (p : profile.Profile) : Result Std.Usize := do
  let b ← profile.Kind.Insts.CoreCmpPartialEqKind.eq p.kind profile.Kind.First
  if b
  then ok p.cores.n
  else ok 0#usize

/-- [serac::key::WORDS]
    Source: 'serac/src/key.rs' -/
@[global_simps, irreducible] def _root_.serac.key.WORDS : Std.Usize := 24#usize

/-- [serac::key::POLY]
    Source: 'serac/src/key.rs' -/
@[global_simps, irreducible] def _root_.serac.key.POLY : Std.Usize := 736#usize

/-- [serac::key::vector_bytes]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.vector_bytes (p : profile.Profile) : Result Std.Usize := do
  let s ← nunatak_cores.profile.Profile.small p.cores
  let i ← s.m * profile.NONCE
  let i1 ← seed_engine.wire.bytes i 17#usize
  let ring ← p.cores.slots * i1
  let n ← key.tagged p
  let i2 ← 11#usize * key.POLY
  let i3 ← i2 + ring
  let i4 ← seed_engine.wire.bytes deposits.GAMMA 49#usize
  let i5 ← i3 + i4
  let i6 ← lift (UScalar.cast_fromBool .Usize (n > 0#usize))
  let i7 ← nunatak_cores.key.SLOTS + key.WORDS
  let i8 ← i6 * i7
  let i9 ← 2#usize * nunatak_cores.key.SLOTS
  let i10 ← i9 + key.WORDS
  let i11 ← n * i10
  let i12 ← i8 + i11
  let i13 ← 32#usize * i12
  i5 + i13

/-- [serac::key::GROUP_BYTES]
    Source: 'serac/src/key.rs' -/
@[global_simps, irreducible]
def _root_.serac.key.GROUP_BYTES : Result Std.Usize := do
  let i ← 3#usize * 64#usize
  let i1 ← 5#usize + i
  let i2 ← i1 + 32#usize
  let i3 ← 6#usize * key.POLY
  i2 + i3

/-- [serac::key::{serac::key::Share}::names]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.names
  (self : key.Share) (keys : seed_engine.keys.Keys) : Result Bool := do
  let b ← seed_engine.sealed.Keys.sealed keys
  if self.group.profile.sealed = b
  then
    let s ← seed_engine.keys.Keys.family keys
    let b1 ← core.slice.Slice.is_empty s
    if b1
    then
      let b2 ← profile.Profile.fits self.group.profile keys.terms
      if b2
      then
        let b3 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            keys.terms.holders self.group.holders
        if b3
        then
          let b4 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              keys.name self.group.setup
          if b4
          then ok (keys.me = self.me)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [serac::key::{serac::key::Share}::stored_bytes]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.stored_bytes (self : key.Share) : Result Std.Usize := do
  let i ← key.GROUP_BYTES
  let i1 ← i + 162#usize
  let i2 ← key.vector_bytes self.group.profile
  i1 + i2

/-- [serac::key::{serac::key::Group}::encode]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Group.encode (self : key.Group) : Result (alloc.vec.Vec Std.U8) := do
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
  key.put_polys out5 s5

/-- [serac::key::{serac::key::Share}::body]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.body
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

/-- [serac::key::bound]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.bound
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
  let a ← seed_engine.hash.digest (Rust.toStr "serac/keys") s1
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [serac::key::{serac::key::Share}::fits]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.fits
  (self : key.Share) (keys : seed_engine.keys.Keys) : Result Bool := do
  let b ← key.Share.names self keys
  if b
  then
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.keys ()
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

/-- [serac::key::CAPS]
    Source: 'serac/src/key.rs' -/
@[global_simps, irreducible]
def _root_.serac.key.CAPS : Array Std.I64 2#usize :=
  Array.make 2#usize [ 9125#i64, 10212485#i64 ]

/-- [serac::key::meets]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.meets (gamma : Array Std.I64 128#usize) : Result Bool := do
  let i ← Array.index_usize key.CAPS 0#usize
  let i1 ← Array.index_usize gamma 0#usize
  let i2 ← lift (core.num.I64.wrapping_sub i i1)
  let i3 ← Array.index_usize key.CAPS 1#usize
  let i4 ← key.spread gamma
  let i5 ← lift (core.num.I64.wrapping_sub i3 i4)
  let i6 ← lift (i2 ||| i5)
  let i7 ← i6 >>> 63#i32
  ok (i7 = 0#i64)

/-- [serac::key::{impl core::ops::drop::Drop for serac::key::Share}::drop]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.Insts.CoreOpsDropDrop.drop
  (self : key.Share) : Result key.Share := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.s1
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.s2
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.ring
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.gamma
  let p ←
    Pair.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) self.tag
  let p1 ←
    Pair.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) self.tags
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) self.sigmas
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.keys
  ok
    {
      self
        with
        own := a,
        s1 := v,
        s2 := v1,
        ring := v2,
        gamma := v3,
        tag := p,
        tags := p1,
        sigmas := v4,
        keys := a1
    }

/-- [serac::key::{serac::key::Group}::new]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Group.new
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

/-- [serac::key::{serac::key::Share}::bind]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.bind
  (self : key.Share) (origin : seed_engine.keys.Origin) (stored : Slice Std.U8)
  :
  Result key.Share
  := do
  let digest ← key.bound { self with origin } stored
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut self.keys)
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      digest
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let a1 := to_slice_mut_back s2
  ok { self with origin, keys := a1 }

/-- [serac::key::{serac::key::Share}::draw_own]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.draw_own
  (self : key.Share) (fresh : Array Std.U8 32#usize) : Result key.Share := do
  let i ← key.vector_bytes self.group.profile
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let vectors ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors
  let v2 ← key.Share.put_vectors self v1
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice self.group.kid)
  let i1 ← lift (UScalar.cast .U8 self.me)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let vectors1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors1
  let s3 := alloc.vec.Vec.deref v3
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let s5 ← seed_engine.hash.oracle (Rust.toStr "serac/own") s4
  let (s6, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.own ()
  let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
  let a := index_mut_back s7
  ok { self with own := a }

/-- [serac::key::{serac::key::Place}::k]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.Place.k_loop.body
  (self : key.Place) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (key.Place × (alloc.vec.Vec seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← self.at + i1
    let i3 ← i + 1#usize
    let i4 ← 32#usize * i3
    let i5 ← self.at + i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i2, «end» := i5 }
    let k ← seed_engine.k.K.decode s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) out i
    let out1 := index_mut_back k
    ok (cont (iter1, out1))

/-- [serac::key::{serac::key::Place}::k]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.Place.k_loop
  (iter : core.ops.range.Range Std.Usize) (self : key.Place) (b : Slice Std.U8)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (key.Place × (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, out1) => key.Place.k_loop.body self b iter1 out1)
    (iter, out)

/-- [serac::key::{serac::key::Place}::k]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Place.k
  (self : key.Place) (b : Slice Std.U8) (count : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.k.K) × key.Place)
  := do
  let out ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO count
  let (self1, out1) ←
    key.Place.k_loop { start := 0#usize, «end» := count } self b out
  let i ← 32#usize * count
  let i1 ← self1.at + i
  ok (out1, { self1 with «at» := i1 })

/-- [serac::key::{serac::key::Place}::values]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.Place.values_loop.body
  (out : Slice Std.U64) (bound : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done i)
  | some i1 =>
    let i2 ← bound - 1#u64
    let i3 ← Slice.index_usize out i1
    let i4 ← lift (core.num.U64.wrapping_sub i2 i3)
    let i5 ← i4 >>> 63#i32
    let i6 ← lift (i ||| i5)
    ok (cont (iter1, i6))

/-- [serac::key::{serac::key::Place}::values]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.Place.values_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64) (out : Slice Std.U64)
  (bound : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, i1) => key.Place.values_loop.body out bound iter1 i1)
    (iter, i)

/-- [serac::key::{serac::key::Place}::values]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Place.values
  (self : key.Place) (b : Slice Std.U8) (out : Slice Std.U64)
  (bits : Std.Usize) (bound : Std.U64) :
  Result (key.Place × (Slice Std.U64))
  := do
  let i := Slice.len out
  let len ← seed_engine.wire.bytes i bits
  let out1 ← core.slice.Slice.fill core.clone.CloneU64 out 0#u64
  let i1 ← self.at + len
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := self.at, «end» := i1 }
  let out2 ← seed_engine.wire.add_wide out1 s bits true
  let i2 := Slice.len out2
  let i3 ←
    key.Place.values_loop { start := 0#usize, «end» := i2 } self.over out2
      bound
  let i4 ← self.at + len
  let i5 ← i4 - 1#usize
  let i6 ← Slice.index_usize b i5
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 := Slice.len out2
  let i9 ← i8 * bits
  let i10 ← i9 - 1#usize
  let i11 ← i10 % 8#usize
  let i12 ← i11 + 1#usize
  let i13 ← i7 >>> i12
  let i14 ← lift (i3 ||| i13)
  ok ({ «at» := i4, «over» := i14 }, out2)

/-- [serac::key::narrow]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.narrow_loop.body
  (wide : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize wide j
    let i1 ← lift (UScalar.cast .U32 i)
    let s ← Slice.update out j i1
    ok (cont (iter1, s))

/-- [serac::key::narrow]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.narrow_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (wide : Slice Std.U64) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => key.narrow_loop.body wide iter1 out1)
    (iter, out)

/-- [serac::key::narrow]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.narrow
  (out : Slice Std.U32) (wide : Slice Std.U64) : Result (Slice Std.U32) := do
  let i := Slice.len out
  key.narrow_loop { start := 0#usize, «end» := i } out wide

/-- [serac::key::{serac::key::Place}::f]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.Place.f_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (self : key.Place)
  (out : alloc.vec.Vec seed_engine.fq.F) (wide : Array Std.U64 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × key.Place ×
    (alloc.vec.Vec seed_engine.fq.F) × (Array Std.U64 11#usize))
    ((alloc.vec.Vec seed_engine.fq.F) × key.Place))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut wide)
    let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let (self1, s1) ← key.Place.values self b s 23#usize i1
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.fq.F) out i
    let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut f)
    let wide1 := to_slice_mut_back s1
    let s3 ← lift (Array.to_slice wide1)
    let s4 ← key.narrow s2 s3
    let a := to_slice_mut_back1 s4
    let out1 := index_mut_back a
    ok (cont (iter1, self1, out1, wide1))

/-- [serac::key::{serac::key::Place}::f]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.Place.f_loop
  (iter : core.ops.range.Range Std.Usize) (self : key.Place) (b : Slice Std.U8)
  (out : alloc.vec.Vec seed_engine.fq.F) (wide : Array Std.U64 11#usize) :
  Result ((alloc.vec.Vec seed_engine.fq.F) × key.Place)
  := do
  loop
    (fun (iter1, self1, out1, wide1) => key.Place.f_loop.body b iter1 self1
      out1 wide1)
    (iter, self, out, wide)

/-- [serac::key::{serac::key::Place}::f]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Place.f
  (self : key.Place) (b : Slice Std.U8) (count : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.fq.F) × key.Place)
  := do
  let out ←
    alloc.vec.from_elem seed_engine.fq.F.Insts.CoreCloneClone
      seed_engine.fq.F.ZERO count
  let wide := Array.repeat 11#usize 0#u64
  key.Place.f_loop { start := 0#usize, «end» := count } self b out wide

/-- [serac::key::{serac::key::Place}::rings]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.Place.rings_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (self : key.Place)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × key.Place ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × key.Place))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some s =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) out s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← 1#u64 <<< 17#i32
    let (self1, s2) ← key.Place.values self b s1 17#usize i
    let v1 := deref_mut_back s2
    let out1 := index_mut_back v1
    ok (cont (iter1, self1, out1))

/-- [serac::key::{serac::key::Place}::rings]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.Place.rings_loop
  (iter : core.ops.range.Range Std.Usize) (self : key.Place) (b : Slice Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × key.Place)
  := do
  loop
    (fun (iter1, self1, out1) => key.Place.rings_loop.body b iter1 self1 out1)
    (iter, self, out)

/-- [serac::key::{serac::key::Place}::rings]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Place.rings
  (self : key.Place) (b : Slice Std.U8) (count : Std.Usize) (len : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × key.Place)
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 len
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v
      count
  key.Place.rings_loop { start := 0#usize, «end» := count } self b out

/-- [serac::key::{serac::key::Place}::polys]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.Place.polys_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (self : key.Place)
  (out : alloc.vec.Vec (Array Std.U32 256#usize))
  (wide : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × key.Place ×
    (alloc.vec.Vec (Array Std.U32 256#usize)) × (Array Std.U64 256#usize))
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × key.Place))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut wide)
    let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let (self1, s1) ← key.Place.values self b s 23#usize i1
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out i
    let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut a)
    let wide1 := to_slice_mut_back s1
    let s3 ← lift (Array.to_slice wide1)
    let s4 ← key.narrow s2 s3
    let a1 := to_slice_mut_back1 s4
    let out1 := index_mut_back a1
    ok (cont (iter1, self1, out1, wide1))

/-- [serac::key::{serac::key::Place}::polys]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.Place.polys_loop
  (iter : core.ops.range.Range Std.Usize) (self : key.Place) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U32 256#usize))
  (wide : Array Std.U64 256#usize) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × key.Place)
  := do
  loop
    (fun (iter1, self1, out1, wide1) => key.Place.polys_loop.body b iter1 self1
      out1 wide1)
    (iter, self, out, wide)

/-- [serac::key::{serac::key::Place}::polys]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Place.polys
  (self : key.Place) (b : Slice Std.U8) (count : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × key.Place)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      count
  let wide := Array.repeat 256#usize 0#u64
  key.Place.polys_loop { start := 0#usize, «end» := count } self b out wide

/-- [serac::key::{impl core::default::Default for serac::key::Place}::default]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Place.Insts.CoreDefaultDefault.default : Result key.Place := do
  ok
    {
      «at» := (core.default.DefaultUsize.default),
      «over» := (core.default.DefaultU64.default)
    }

/-- [serac::key::{serac::key::Share}::of_vectors]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.of_vectors
  (group : key.Group) (me : Std.Usize) (b : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  if me >= group.profile.cores.n
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i := Slice.len b
    let i1 ← key.vector_bytes group.profile
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let «at» ← key.Place.Insts.CoreDefaultDefault.default
      let n ← key.tagged group.profile
      let (s1, at1) ← key.Place.polys «at» b 5#usize
      let (s2, at2) ← key.Place.polys at1 b 6#usize
      let s ← nunatak_cores.profile.Profile.small group.profile.cores
      let i2 ← s.m * profile.NONCE
      let (ring, at3) ← key.Place.rings at2 b group.profile.cores.slots i2
      let gamma ← alloc.vec.from_elem core.clone.CloneU64 0#u64 deposits.GAMMA
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut gamma)
      let i3 ← seed_engine.prime.P
      let (at4, s4) ← key.Place.values at3 b s3 49#usize i3
      let i4 ← lift (UScalar.cast_fromBool .Usize (n > 0#usize))
      let i5 ← i4 * nunatak_cores.key.SLOTS
      let (v, at5) ← key.Place.f at4 b i5
      let i6 ← lift (UScalar.cast_fromBool .Usize (n > 0#usize))
      let i7 ← i6 * key.WORDS
      let (v1, at6) ← key.Place.k at5 b i7
      let i8 ← n * nunatak_cores.key.SLOTS
      let (v2, at7) ← key.Place.f at6 b i8
      let i9 ← n * key.WORDS
      let (v3, at8) ← key.Place.k at7 b i9
      let i10 ← n * nunatak_cores.key.SLOTS
      let (sigmas, at9) ← key.Place.f at8 b i10
      let a := Array.repeat 32#usize 0#u8
      let a1 := Array.repeat 64#usize 0#u8
      let gamma1 := deref_mut_back s4
      let b1 ← ct.open core.core.marker.CopyBool (at9.over != 0#u64)
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        ok (core.result.Result.Ok
          {
            group,
            me,
            own := a,
            s1,
            s2,
            ring,
            gamma := gamma1,
            tag := (v, v1),
            tags := (v2, v3),
            sigmas,
            origin := seed_engine.keys.Origin.Run,
            keys := a1
          })

/-- [serac::key::{serac::key::Group}::decode]: loop body 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop_body]
def _root_.serac.key.Group.decode_loop.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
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
        values { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [serac::key::{serac::key::Group}::decode]: loop 0:
    Source: 'serac/src/key.rs' -/
@[rust_loop]
def _root_.serac.key.Group.decode_loop
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, t1) => key.Group.decode_loop.body values iter1 t1)
    (iter, t)

/-- [serac::key::{serac::key::Group}::decode]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Group.decode
  (b : Slice Std.U8) :
  Result (core.result.Result key.Group seed_engine.Abort)
  := do
  let i := Slice.len b
  let i1 ← key.GROUP_BYTES
  if i != i1
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i2 ← Slice.index_usize b 0#usize
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← Slice.index_usize b 1#usize
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← Slice.index_usize b 2#usize
    let i7 ← lift (UScalar.cast .Usize i6)
    let i8 ← Slice.index_usize b 3#usize
    let i9 ← lift (UScalar.cast .Usize i8)
    let row ← profile.Profile.row i3 i5 i7 i9
    let i10 ← Slice.index_usize b 4#usize
    let (o, i11) ← sealed.form row i10
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some profile1 =>
      match i11 with
      | 1#uscalar =>
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := 229#usize }
        let r ← seed_engine.wire.take_residues s 1536#usize
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let holders := Array.repeat 64#usize 0#u8
          let setup := Array.repeat 64#usize 0#u8
          let kid := Array.repeat 64#usize 0#u8
          let rho := Array.repeat 32#usize 0#u8
          let a := Array.repeat 256#usize 0#u32
          let t := Array.repeat 6#usize a
          let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut holders)
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 5#usize, «end» := 69#usize }
          let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
          let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut setup)
          let s5 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 69#usize, «end» := 133#usize }
          let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
          let (s7, to_slice_mut_back2) ← lift (Array.to_slice_mut kid)
          let s8 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 133#usize, «end» := 197#usize }
          let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
          let (s10, to_slice_mut_back3) ← lift (Array.to_slice_mut rho)
          let s11 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 197#usize, «end» := 229#usize }
          let s12 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s10 s11
          let rho1 := to_slice_mut_back3 s12
          let kid1 := to_slice_mut_back2 s9
          let setup1 := to_slice_mut_back1 s6
          let holders1 := to_slice_mut_back s3
          let t1 ←
            key.Group.decode_loop { start := 0#usize, «end» := 6#usize } val t
          let o1 ←
            key.Group.new profile1
              (Array.make 3#usize [ holders1, setup1, kid1 ]) rho1 t1
          core.option.Option.ok_or o1 seed_engine.Abort.Malformed
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Group (core.convert.FromSame seed_engine.Abort) residual
      | _ => ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [serac::key::STACK]
    Source: 'serac/src/key.rs' -/
@[global_simps, irreducible]
def _root_.serac.key.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- Trait implementation: [serac::key::{impl core::clone::Clone for serac::key::Group}]
    Source: 'serac/src/key.rs' -/
@[reducible]
def _root_.serac.key.Group.Insts.CoreCloneClone : core.clone.Clone key.Group := {
  clone := key.Group.Insts.CoreCloneClone.clone
}

/-- [serac::key::{serac::key::Group}::pk]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Group.impl.pk (self : key.Group) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [serac::key::{serac::key::Group}::t]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Group.impl.t
  (self : key.Group) : Result (Array (Array Std.U32 256#usize) 6#usize) := do
  ok self.t

/-- [serac::key::{serac::key::Group}::matrix]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Group.matrix (self : key.Group) : Result mldsa.ring.Matrix := do
  ok self.a

/-- [serac::key::{serac::key::Group}::tr]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Group.impl.tr (self : key.Group) : Result (Array Std.U8 64#usize) := do
  ok self.tr

/-- Trait implementation: [serac::key::{impl core::ops::drop::Drop for serac::key::Share}]
    Source: 'serac/src/key.rs' -/
@[reducible]
def _root_.serac.key.Share.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.Share := {
  drop := key.Share.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [serac::key::{impl core::default::Default for serac::key::Place}]
    Source: 'serac/src/key.rs' -/
@[reducible]
def _root_.serac.key.Place.Insts.CoreDefaultDefault : core.default.Default key.Place := {
  default := key.Place.Insts.CoreDefaultDefault.default
}

/-- [serac::key::{serac::key::Share}::group]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.impl.group (self : key.Share) : Result key.Group := do
  ok self.group

/-- [serac::key::{serac::key::Share}::me]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.impl.me (self : key.Share) : Result Std.Usize := do
  ok self.me

/-- [serac::key::{serac::key::Share}::encode]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.encode
  (self : key.Share) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let out ← key.Share.body self
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.keys ()
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
  ok (deref_mut_back v1)

/-- [serac::key::{serac::key::Share}::decode]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.decode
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
      let i4 := Slice.len b
      let «end» ← i4 - 129#usize
      let i5 ← key.GROUP_BYTES
      let i6 ← Slice.index_usize b i5
      let i7 ← lift (UScalar.cast .Usize i6)
      let i8 ← key.GROUP_BYTES
      let i9 ← i8 + 33#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := i9, «end» }
      let r1 ← key.Share.of_vectors val i7 s1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut val1.own)
        let i10 ← key.GROUP_BYTES
        let i11 ← i10 + 1#usize
        let i12 ← key.GROUP_BYTES
        let i13 ← i12 + 33#usize
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := i11, «end» := i13 }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
        let i14 ← «end» + 65#usize
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := «end», «end» := i14 }
        let r2 ← seed_engine.keys.Origin.decode s5
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut val1.keys)
          let i15 ← «end» + 65#usize
          let s7 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := i15 }
          let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
          let a := to_slice_mut_back s4
          let a1 := to_slice_mut_back1 s8
          ok (core.result.Result.Ok
            { val1 with own := a, origin := val2, keys := a1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Share (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual

/-- [serac::key::{serac::key::Share}::report]:
    Source: 'serac/src/key.rs' -/
def _root_.serac.key.Share.report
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

/-- [serac::sealed::{serac::key::Share}::derive_own]:
    Source: 'serac/src/sealed.rs' -/
def _root_.serac.sealed.Share.derive_own
  (self : key.Share) (keys : seed_engine.keys.Keys) : Result key.Share := do
  let i ← key.vector_bytes self.group.profile
  let v := alloc.vec.Vec.with_capacity Std.U8 i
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
  let i1 ← lift (UScalar.cast .U8 self.me)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let vectors1 := deref_mut_back v2
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors1
  let s2 := alloc.vec.Vec.deref v4
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let a ← seed_engine.hash.digest (Rust.toStr "serac/own-of") s3
  let digest ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      digest
  let o ← seed_engine.sealed.Keys.own keys a1
  match o with
  | none => ok self
  | some own =>
    let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut self.own)
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) own
    let s5 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
    let a3 := to_slice_mut_back s6
    ok { self with own := a3 }

end serac
