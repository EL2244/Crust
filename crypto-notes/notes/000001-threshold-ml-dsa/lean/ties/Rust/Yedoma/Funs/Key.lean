-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
import Rust.Yedoma.Funs.Profile
import Rust.Yedoma.Funs.Sealed
import Rust.Yedoma.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::key::GROUP_BYTES]
    Source: 'yedoma/src/key.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.key.GROUP_BYTES : Result Std.Usize := do
  let i ← 8#usize + 64#usize
  let i1 ← i + 64#usize
  let i2 ← i1 + 32#usize
  let i3 ← 6#usize * 736#usize
  i2 + i3

/-- [yedoma::key::{yedoma::key::Group}::encode]: loop body 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop_body]
def _root_.yedoma.key.Group.encode_loop.body
  (a : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a1 ← Array.index_usize a i
    let s ← lift (Array.to_slice a1)
    let out1 ← seed_engine.wire.put_values out s 23#usize
    ok (cont (iter1, out1))

/-- [yedoma::key::{yedoma::key::Group}::encode]: loop 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop]
def _root_.yedoma.key.Group.encode_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U32 256#usize) 6#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.Group.encode_loop.body a iter1 out1)
    (iter, out)

/-- [yedoma::key::{yedoma::key::Group}::encode]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Group.encode (self : key.Group) : Result (alloc.vec.Vec Std.U8) := do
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
  key.Group.encode_loop { start := 0#usize, «end» := 6#usize } self.t out4

/-- [yedoma::key::{yedoma::key::Group}::new]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Group.new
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

/-- [yedoma::key::vector_bytes]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.vector_bytes (p : profile.Profile) : Result Std.Usize := do
  let i ← 10#usize * p.slots
  let i1 ← 23#usize + i
  let i2 ← profile.KEY * i1
  i2 / 8#usize

/-- [yedoma::key::lists]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.lists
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

/-- [yedoma::key::named]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.named (key1 : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let o ← seed_engine.keys.Origin.of key1
  match o with
  | seed_engine.keys.Origin.Run => ok (Array.repeat 64#usize 0#u8)
  | seed_engine.keys.Origin.Dealt digest => ok digest

/-- [yedoma::key::secret]: loop body 1:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop_body]
def _root_.yedoma.key.secret_loop0_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize × Std.Usize) (Std.U64 × Std.Usize ×
    Std.Usize))
  := do
  if «have» < bits
  then
    let i ← Slice.index_usize b «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let at1 ← «at» + 1#usize
    let have1 ← «have» + 8#usize
    ok (cont (held1, have1, at1))
  else ok (done (held, «have», «at»))

/-- [yedoma::key::secret]: loop 1:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop]
def _root_.yedoma.key.secret_loop0_loop0
  (b : Slice Std.U8) (bits : Std.Usize) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (Std.U64 × Std.Usize × Std.Usize)
  := do
  loop
    (fun (held1, have1, at1) => key.secret_loop0_loop0.body b bits held1 have1
      at1)
    (held, «have», «at»)

/-- [yedoma::key::secret]: loop body 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop_body]
def _root_.yedoma.key.secret_loop0.body
  (b : Slice Std.U8) (bits : Std.Usize) (modulus : Std.U32)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U32)
  (out : alloc.vec.Vec Std.U32) (held : Std.U64) («have» : Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 ×
    (alloc.vec.Vec Std.U32) × Std.U64 × Std.Usize × Std.Usize) ((alloc.vec.Vec
    Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «over»))
  | some i =>
    let (held1, have1, at1) ← key.secret_loop0_loop0 b bits held «have» «at»
    let i1 ← lift (UScalar.cast .U32 held1)
    let i2 ← 1#u32 <<< bits
    let i3 ← i2 - 1#u32
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i4 ← lift (i1 &&& i3)
    let i5 ← modulus - 1#u32
    let out1 := index_mut_back i4
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out1
        i
    let i7 ← lift (core.num.U32.wrapping_sub i5 i6)
    let i8 ← i7 >>> 31#i32
    let over1 ← lift («over» ||| i8)
    let held2 ← held1 >>> bits
    let have2 ← have1 - bits
    ok (cont (iter1, over1, out1, held2, have2, at1))

/-- [yedoma::key::secret]: loop 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop]
def _root_.yedoma.key.secret_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (bits : Std.Usize)
  (modulus : Std.U32) («over» : Std.U32) (out : alloc.vec.Vec Std.U32)
  (held : Std.U64) («have» : Std.Usize) («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, over1, out1, held1, have1, at1) => key.secret_loop0.body b
      bits modulus iter1 over1 out1 held1 have1 at1)
    (iter, «over», out, held, «have», «at»)

/-- [yedoma::key::secret]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.secret
  (b : Slice Std.U8) (bits : Std.Usize) (modulus : Std.U32) («over» : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.KEY
  key.secret_loop0 { start := 0#usize, «end» := profile.KEY } b bits modulus
    «over» out 0#u64 0#usize 0#usize

/-- [yedoma::key::{impl core::ops::drop::Drop for yedoma::key::Share}::drop]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.Insts.CoreOpsDropDrop.drop
  (self : key.Share) : Result key.Share := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.long
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.short
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.setup
  ok { self with long := v, short := v1, setup := a }

/-- [yedoma::key::{yedoma::key::Share}::of_vectors]: loop body 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop_body]
def _root_.yedoma.key.Share.of_vectors_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) («over» : Std.U32)
  (short : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (Std.U32 × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («over», short))
  | some s =>
    let i ← 10#usize * s
    let i1 ← 23#usize + i
    let i2 ← profile.KEY * i1
    let i3 ← i2 / 8#usize
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i3 }
    let (v, over1) ← key.secret s1 10#usize seed_engine.fp.MOD «over»
    let short1 ← alloc.vec.Vec.push short v
    ok (cont (iter1, over1, short1))

/-- [yedoma::key::{yedoma::key::Share}::of_vectors]: loop 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop]
def _root_.yedoma.key.Share.of_vectors_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («over» : Std.U32)
  (short : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (Std.U32 × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, over1, short1) => key.Share.of_vectors_loop.body b iter1 over1
      short1)
    (iter, «over», short)

/-- [yedoma::key::{yedoma::key::Share}::of_vectors]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.of_vectors
  (group : key.Group) (me : Std.Usize) (b : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  if me >= group.profile.n
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i := Slice.len b
    let i1 ← key.vector_bytes group.profile
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let (long, «over») ← key.secret b 23#usize mldsa.ring.Q 0#u32
      let short :=
        alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) group.profile.slots
      let a := Array.repeat 64#usize 0#u8
      let (over1, v) ←
        key.Share.of_vectors_loop
          { start := 0#usize, «end» := group.profile.slots } b «over» short
      let b1 ← ct.open core.core.marker.CopyBool (over1 != 0#u32)
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        ok (core.result.Result.Ok
          {
            group,
            me,
            long,
            short := v,
            origin := seed_engine.keys.Origin.Run,
            setup := a
          })

/-- [yedoma::key::{yedoma::key::Share}::put_vectors]: loop body 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop_body]
def _root_.yedoma.key.Share.put_vectors_loop.body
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
    let out1 ← seed_engine.wire.put_values out s1 10#usize
    ok (cont (iter1, out1))

/-- [yedoma::key::{yedoma::key::Share}::put_vectors]: loop 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop]
def _root_.yedoma.key.Share.put_vectors_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.Share.put_vectors_loop.body v iter1 out1)
    (iter, out)

/-- [yedoma::key::{yedoma::key::Share}::put_vectors]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.put_vectors
  (self : key.Share) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref self.long
  let out1 ← seed_engine.wire.put_values out s 23#usize
  let i := alloc.vec.Vec.len self.short
  key.Share.put_vectors_loop { start := 0#usize, «end» := i } self.short out1

/-- [yedoma::key::{yedoma::key::Share}::stored_bytes]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.stored_bytes (self : key.Share) : Result Std.Usize := do
  let i ← key.GROUP_BYTES
  let i1 ← i + 130#usize
  let i2 ← key.vector_bytes self.group.profile
  i1 + i2

/-- [yedoma::key::{yedoma::key::Share}::body]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.body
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
  let v7 ← key.Share.put_vectors self v6
  let out3 := deref_mut_back2 v7
  let (v8, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let a ← seed_engine.keys.Origin.encode self.origin
  let s1 ← lift (Array.to_slice a)
  let v9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s1
  ok (deref_mut_back3 v9)

/-- [yedoma::key::bound]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.bound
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
  let a ← seed_engine.hash.digest (Rust.toStr "yedoma/keys") s1
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [yedoma::key::{yedoma::key::Share}::bind]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.bind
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

/-- [yedoma::key::{yedoma::key::Group}::decode]: loop body 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop_body]
def _root_.yedoma.key.Group.decode_loop.body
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

/-- [yedoma::key::{yedoma::key::Group}::decode]: loop 0:
    Source: 'yedoma/src/key.rs' -/
@[rust_loop]
def _root_.yedoma.key.Group.decode_loop
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, t1) => key.Group.decode_loop.body values iter1 t1)
    (iter, t)

/-- [yedoma::key::{yedoma::key::Group}::decode]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Group.decode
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
        { «end» := 8#usize }
    let r ← profile.Profile.decode s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := 168#usize }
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
            { start := 8#usize, «end» := 72#usize }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
        let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut kid)
        let s6 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 72#usize, «end» := 136#usize }
        let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
        let (s8, to_slice_mut_back2) ← lift (Array.to_slice_mut rho)
        let s9 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 136#usize, «end» := 168#usize }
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

/-- [yedoma::key::recorded]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.recorded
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

/-- [yedoma::key::STACK]
    Source: 'yedoma/src/key.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.key.STACK : Result Std.Usize := 1#usize <<< 16#i32

/-- [yedoma::key::{impl core::clone::Clone for yedoma::key::Group}::clone]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Group.Insts.CoreCloneClone.clone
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

/-- Trait implementation: [yedoma::key::{impl core::clone::Clone for yedoma::key::Group}]
    Source: 'yedoma/src/key.rs' -/
@[reducible]
def _root_.yedoma.key.Group.Insts.CoreCloneClone : core.clone.Clone key.Group := {
  clone := key.Group.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::key::{impl core::ops::drop::Drop for yedoma::key::Share}]
    Source: 'yedoma/src/key.rs' -/
@[reducible]
def _root_.yedoma.key.Share.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.Share := {
  drop := key.Share.Insts.CoreOpsDropDrop.drop
}

/-- [yedoma::key::{yedoma::key::Share}::group]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.impl.group (self : key.Share) : Result key.Group := do
  ok self.group

/-- [yedoma::key::{yedoma::key::Share}::me]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.impl.me (self : key.Share) : Result Std.Usize := do
  ok self.me

/-- [yedoma::key::{yedoma::key::Share}::encode]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.encode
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

/-- [yedoma::key::{yedoma::key::Share}::decode]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.decode
  (b : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let i := Slice.len b
  let i1 ← key.GROUP_BYTES
  let i2 ← i1 + 130#usize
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
      let i6 := Slice.len b
      let «end» ← i6 - 129#usize
      let i7 ← key.GROUP_BYTES
      let i8 ← i7 + 1#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := i8, «end» }
      let r1 ← key.Share.of_vectors val me s1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i9 ← «end» + 65#usize
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := «end», «end» := i9 }
        let r2 ← seed_engine.keys.Origin.decode s2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut val1.setup)
          let i10 ← «end» + 65#usize
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := i10 }
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          let a := to_slice_mut_back s5
          ok (core.result.Result.Ok { val1 with origin := val2, setup := a })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Share (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual

/-- [yedoma::key::{yedoma::key::Share}::matches]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.matches
  (self : key.Share) (keys : seed_engine.keys.Keys) : Result Bool := do
  let b ← sealed.Profile.sealed self.group.profile
  let b1 ← seed_engine.sealed.Keys.sealed keys
  let kind : Bool ←
    if b = b1
    then
      do
      let s ← seed_engine.keys.Keys.family keys
      core.slice.Slice.is_empty s
    else ok false
  if kind
  then
    let b2 ← profile.Profile.fits self.group.profile keys.terms
    if b2
    then
      let b3 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
          keys.terms.holders self.group.holders
      if b3
      then ok (keys.me = self.me)
      else ok false
    else ok false
  else ok false

/-- [yedoma::key::{yedoma::key::Share}::fits]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.fits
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

/-- [yedoma::key::{yedoma::key::Share}::report]:
    Source: 'yedoma/src/key.rs' -/
def _root_.yedoma.key.Share.report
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

end yedoma
