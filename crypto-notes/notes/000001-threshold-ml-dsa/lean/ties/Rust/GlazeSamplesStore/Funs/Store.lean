-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesStore.Types
import Rust.GlazeLasting.Models
import Rust.GlazeSamplesStore.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SliceEnds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::store::HEAD]
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.store.HEAD : Result Std.Usize := do
  let i ← 5#usize + 64#usize
  let i1 ← i + 3#usize
  let i2 ← i1 + 64#usize
  i2 + 64#usize

/-- [glaze_lasting_samples::store::TAG]
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.store.TAG : Std.Usize := 32#usize

/-- [glaze_lasting_samples::store::MARKS_BYTES]
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.store.MARKS_BYTES : Result Std.Usize := 4#usize + store.TAG

/-- [glaze_lasting_samples::store::WIPE]
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.store.WIPE : Result Std.Usize := 1#usize <<< 14#i32

/-- [glaze_lasting_samples::store::OWN_BITS]
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.store.OWN_BITS : Std.Usize := 9#usize

/-- [glaze_lasting_samples::store::part]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.part (form : params.Form) : Result Std.Usize := do
  let i ← 3#usize * params.COLUMNS
  let i1 ← params.Form.long form
  let i2 ← i * i1
  let i3 ← params.Form.keyed form
  let i4 ← glaze_lasting.zq.bytes i3
  i2 + i4

/-- [glaze_lasting_samples::store::put]: loop body 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.store.put_loop.body
  (long : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← Slice.index_usize long x
    let i1 ← lift (IScalar.hcast .U32 i)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 3#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::store::put]: loop 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.store.put_loop
  (iter : core.ops.range.Range Std.Usize) (long : Slice Std.I32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.put_loop.body long iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::store::put]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.put
  (long : Slice Std.I32) (joined : Slice glaze_lasting.zq.Zq)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len long
  let out1 ← store.put_loop { start := 0#usize, «end» := i } long out
  glaze_lasting.zq.pack joined out1

/-- [glaze_lasting_samples::store::put_small]: loop body 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.store.put_small_loop.body
  (values : Slice Std.I32) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← Slice.index_usize values x
    let i1 ← bits - 1#usize
    let i2 ← 1#i32 <<< i1
    let i3 ← lift (core.num.I32.wrapping_add i i2)
    let i4 ← lift (IScalar.hcast .U32 i3)
    let a ← lift (core.num.U32.to_le_bytes i4)
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 2#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::store::put_small]: loop 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.store.put_small_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.I32)
  (bits : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => store.put_small_loop.body values bits iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::store::put_small]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.put_small
  (values : Slice Std.I32) (bits : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  store.put_small_loop { start := 0#usize, «end» := i } values bits out

/-- [glaze_lasting_samples::store::get_small]: loop body 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.store.get_small_loop.body
  (bytes : Slice Std.U8) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (off : Std.U64)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, off))
  | some x =>
    let i ← 2#usize * x
    let i1 ← Slice.index_usize bytes i
    let i2 ← lift (UScalar.hcast .I32 i1)
    let i3 ← 2#usize * x
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize bytes i4
    let i6 ← lift (UScalar.hcast .I32 i5)
    let i7 ← i6 <<< 8#i32
    let value ← lift (i2 ||| i7)
    let i8 ← value >>> bits
    let i9 ← lift (IScalar.hcast .U64 i8)
    let off1 ← lift (off ||| i9)
    let i10 ← bits - 1#usize
    let i11 ← 1#i32 <<< i10
    let i12 ← lift (core.num.I32.wrapping_sub value i11)
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32) v
        x
    let v1 := index_mut_back i12
    let out1 := deref_mut_back v1
    ok (cont (iter1, off1, out1))

/-- [glaze_lasting_samples::store::get_small]: loop 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.store.get_small_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (bits : Std.Usize) (off : Std.U64)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) × Std.U64)
  := do
  loop
    (fun (iter1, off1, out1) => store.get_small_loop.body bytes bits iter1 off1
      out1)
    (iter, off, out)

/-- [glaze_lasting_samples::store::get_small]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.get_small
  (bytes : Slice Std.U8) (bits : Std.Usize) (off : Std.U64) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) × Std.U64)
  := do
  let i := Slice.len bytes
  let i1 ← i / 2#usize
  let v ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i1
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) out
  let i2 := alloc.vec.Vec.len v1
  store.get_small_loop { start := 0#usize, «end» := i2 } bytes bits off out

/-- [glaze_lasting_samples::store::get]: loop body 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.store.get_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (long : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some x =>
    let i ← 3#usize * x
    let i1 ← Slice.index_usize bytes i
    let i2 ← 3#usize * x
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize bytes i3
    let i5 ← 3#usize * x
    let i6 ← i5 + 2#usize
    let i7 ← Slice.index_usize bytes i6
    let i8 ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ 0#u8, i1, i4, i7 ]))
    let i9 ← lift (UScalar.hcast .I32 i8)
    let i10 ← i9 >>> 8#i32
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) long
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32) v
        x
    let v1 := index_mut_back i10
    let long1 := deref_mut_back v1
    ok (cont (iter1, long1))

/-- [glaze_lasting_samples::store::get]: loop 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.store.get_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (long : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, long1) => store.get_loop.body bytes iter1 long1)
    (iter, long)

/-- [glaze_lasting_samples::store::get]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.get
  (form : params.Form) (bytes : Slice Std.U8) (off : Std.U64) :
  Result (((moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq))) × Std.U64)
  := do
  let i ← params.Form.long form
  let i1 ← params.COLUMNS * i
  let v ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i1
  let long ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) long
  let i2 := alloc.vec.Vec.len v1
  let long1 ← store.get_loop { start := 0#usize, «end» := i2 } bytes long
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) long1
  let i3 := alloc.vec.Vec.len v2
  let i4 ← 3#usize * i3
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
      { start := i4 }
  let i5 ← params.Form.keyed form
  let (joined, past) ← glaze_lasting.zq.unpack_masked s i5
  let off1 ← lift (off ||| past)
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) joined
  ok ((long1, s1), off1)

/-- [glaze_lasting_samples::store::tag]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.tag
  (own : Array Std.U8 32#usize) (label : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice own)
  let x ← mldsa.keccak.Xof.kmac256 s label
  let x1 ← mldsa.keccak.Xof.with x bytes
  let s1 ← mldsa.keccak.Xof.finish_kmac_xof x1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  ok (to_slice_mut_back s3)

/-- [glaze_lasting_samples::store::record]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.record
  (own : Array Std.U8 32#usize) («name» : Array Std.U8 64#usize)
  (party : Std.Usize) (marks : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v := alloc.vec.Vec.with_capacity Std.U8 69#usize
  let named ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i ← store.MARKS_BYTES
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) named
  let s ← lift (Array.to_slice «name»)
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let named1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) named1
  let i1 ← lift (UScalar.cast .U8 party)
  let v4 ← alloc.vec.Vec.push v3 i1
  let named2 := deref_mut_back1 v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) named2
  let a ← lift (core.num.U32.to_le_bytes marks)
  let s1 ← lift (Array.to_slice a)
  let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s1
  let a1 ← lift (core.num.U32.to_le_bytes marks)
  let s2 ← lift (Array.to_slice a1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 109#u8, 97#u8, 114#u8, 107#u8,
        115#u8
        ]))
  let named3 := deref_mut_back2 v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) named3
  let s4 := alloc.vec.Vec.deref v7
  let a2 ← store.tag own s3 s4
  let s5 ← lift (Array.to_slice a2)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s5

/-- [glaze_lasting_samples::store::owner]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.owner
  (form : params.Form) (key : Array Std.U8 64#usize)
  (numbers : Array Std.Usize 3#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← params.Form.bytes form
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice key)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let i ← Array.index_usize numbers 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← Array.index_usize numbers 1#usize
  let i3 ← lift (UScalar.cast .U8 i2)
  let i4 ← Array.index_usize numbers 2#usize
  let i5 ← lift (UScalar.cast .U8 i4)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ i1, i3, i5 ]))
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Store}::name]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Store.impl.name
  (self : store.Store) : Result (Array Std.U8 64#usize) := do
  ok self.name

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Store}::size]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Store.size
  (form : params.Form) (parties : Std.Usize) : Result Std.Usize := do
  let i ← params.Form.dealt form
  let i1 ← glaze_lasting.zq.bytes i
  let i2 ← store.HEAD
  let i3 ← i2 + i1
  let i4 ← params.Form.long form
  let i5 ← 2#usize * i4
  let i6 ← i3 + i5
  let i7 ← parties - 1#usize
  let i8 ← store.part form
  let i9 ← 2#usize * i8
  let i10 ← 2#usize * params.COLUMNS
  let i11 ← i9 + i10
  let i12 ← i7 * i11
  let i13 ← i6 + i12
  i13 + store.TAG

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Store}::write]: loop body 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.store.Store.write_loop.body
  (f : params.Form) (v : alloc.vec.Vec samples.Toward)
  (v1 : alloc.vec.Vec samples.On) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        samples.Toward) v k
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice samples.On) v1
        k
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) p.long
    let s := alloc.vec.Vec.deref v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) p.joined
    let s1 := alloc.vec.Vec.deref v4
    let (v5, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v6 ← store.put s s1 v5
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) v2.digits
    let s2 := alloc.vec.Vec.deref v7
    let i ← params.Form.digit f
    let out1 := deref_mut_back v6
    let (v8, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let v9 ← store.put_small s2 i v8
    let v10 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) v2.long
    let s3 := alloc.vec.Vec.deref v10
    let v11 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v2.joined
    let s4 := alloc.vec.Vec.deref v11
    let out2 := deref_mut_back1 v9
    let (v12, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out2
    let v13 ← store.put s3 s4 v12
    let out3 := deref_mut_back2 v13
    ok (cont (iter1, out3))

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Store}::write]: loop 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.store.Store.write_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form)
  (v : alloc.vec.Vec samples.Toward) (v1 : alloc.vec.Vec samples.On)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => store.Store.write_loop.body f v v1 iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Store}::write]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Store.write
  (self : store.Store) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len self.provers
  let parties ← i + 1#usize
  let i1 ← store.Store.size self.form parties
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ←
    store.owner self.form self.key
      (Array.make 3#usize [ self.party, self.threshold, parties ])
  let s := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let out1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let s1 ← lift (Array.to_slice self.name)
  let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s1
  let out2 := deref_mut_back1 v5
  let (v6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let s2 ← lift (Array.to_slice self.sid)
  let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s2
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.share
  let s3 := alloc.vec.Vec.deref v8
  let out3 := deref_mut_back2 v7
  let (v9, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let v10 ← glaze_lasting.zq.pack s3 v9
  let v11 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) self.own
  let s4 := alloc.vec.Vec.deref v11
  let out4 := deref_mut_back3 v10
  let (v12, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out4
  let v13 ← store.put_small s4 store.OWN_BITS v12
  let i2 ← parties - 1#usize
  let out5 := deref_mut_back4 v13
  let out6 ←
    store.Store.write_loop { start := 0#usize, «end» := i2 } self.form
      self.provers self.verifiers out5
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.own_key
  let s5 ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 115#u8, 116#u8, 111#u8, 114#u8,
        101#u8
        ]))
  let v14 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out6
  let s6 := alloc.vec.Vec.deref v14
  let made ← store.tag a s5 s6
  let (v15, deref_mut_back5) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out6
  let s7 ← lift (Array.to_slice made)
  let v16 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v15 s7
  let out7 := deref_mut_back5 v16
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.own_key
  let v17 ← store.record a1 self.name self.party 0#u32
  ok (out7, v17)

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Store}::read]: loop body 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.store.Store.read_loop.body
  (bytes : Slice Std.U8) (form : params.Form) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (off : Std.U64) («at» : Std.Usize)
  (provers : alloc.vec.Vec samples.Toward)
  (verifiers : alloc.vec.Vec samples.On) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.Usize ×
    (alloc.vec.Vec samples.Toward) × (alloc.vec.Vec samples.On)) (Std.U64 ×
    (alloc.vec.Vec samples.Toward) × (alloc.vec.Vec samples.On)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (off, provers, verifiers))
  | some _ =>
    let i ← «at» + size
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := «at», «end» := i }
    let ((long, joined), off1) ← store.get form s off
    let provers1 ←
      alloc.vec.Vec.push provers ({ long, joined } : samples.Toward)
    let i1 ← 2#usize * params.COLUMNS
    let i2 ← size + i1
    let at1 ← «at» + i2
    let i3 ← 2#usize * params.COLUMNS
    let i4 ← at1 - i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i4, «end» := at1 }
    let i5 ← params.Form.digit form
    let (digits, off2) ← store.get_small s1 i5 off1
    let i6 ← at1 + size
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := at1, «end» := i6 }
    let ((long1, joined1), off3) ← store.get form s2 off2
    let verifiers1 ←
      alloc.vec.Vec.push verifiers
        ({ digits, long := long1, joined := joined1 } : samples.On)
    let at2 ← at1 + size
    ok (cont (iter1, off3, at2, provers1, verifiers1))

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Store}::read]: loop 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.store.Store.read_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (form : params.Form) (off : Std.U64) («at» : Std.Usize) (size : Std.Usize)
  (provers : alloc.vec.Vec samples.Toward)
  (verifiers : alloc.vec.Vec samples.On) :
  Result (Std.U64 × (alloc.vec.Vec samples.Toward) × (alloc.vec.Vec
    samples.On))
  := do
  loop
    (fun (iter1, off1, at1, provers1, verifiers1) => store.Store.read_loop.body
      bytes form size iter1 off1 at1 provers1 verifiers1)
    (iter, off, «at», provers, verifiers)

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Store}::read]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Store.read
  (member1 : glaze_lasting.member.Member) (bytes : Slice Std.U8) :
  Result (core.result.Result store.Store glaze_lasting.error.Abort)
  := do
  let i := Slice.len bytes
  let i1 ← store.HEAD
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Faulty (i > i1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 ← store.HEAD
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := i2 }
    ct.open_slice core.marker.CopyU8 s
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := 5#usize }
    let o ← params.Form.read s1
    let r1 ← core.option.Option.ok_or o glaze_lasting.error.Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let party ← glaze_lasting.member.Member.impl.party member1
      let threshold ← glaze_lasting.member.Member.impl.threshold member1
      let parties ← glaze_lasting.member.Member.parties member1
      let a ← glaze_lasting.member.Member.impl.key member1
      let v ←
        store.owner val a (Array.make 3#usize [ party, threshold, parties ])
      let s2 := alloc.vec.Vec.deref v
      let b ← core.slice.Slice.starts_with core.cmp.PartialEqU8 bytes s2
      let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i3 := Slice.len bytes
        let i4 ← store.Store.size val parties
        let r3 ←
          glaze_lasting.error.check glaze_lasting.error.Abort.Faulty (i3 = i4)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i5 := Slice.len bytes
          let «end» ← i5 - store.TAG
          let a1 ← glaze_lasting.member.Member.pair member1 party
          let s3 ←
            lift (Array.to_slice
              (Array.make 19#usize [
                103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8,
                109#u8, 112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 115#u8, 116#u8,
                111#u8, 114#u8, 101#u8
                ]))
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
              { «end» }
          let due ← store.tag a1 s3 s4
          let s5 ← lift (Array.to_slice due)
          let s6 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
              { start := «end» }
          let b1 ← moulin_mpc.channel.same s5 s6
          let r4 ←
            glaze_lasting.error.check glaze_lasting.error.Abort.Faulty b1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let «name» := Array.repeat 64#usize 0#u8
            let sid := Array.repeat 64#usize 0#u8
            let i6 ← params.Form.dealt val
            let i7 ← glaze_lasting.zq.bytes i6
            let i8 ← store.HEAD
            let «from» ← i8 + i7
            let (s7, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
            let i9 ← store.HEAD
            let i10 ← i9 - 128#usize
            let i11 ← store.HEAD
            let i12 ← i11 - 64#usize
            let s8 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := i10, «end» := i12 }
            let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
            let (s10, to_slice_mut_back1) ← lift (Array.to_slice_mut sid)
            let i13 ← store.HEAD
            let i14 ← i13 - 64#usize
            let i15 ← store.HEAD
            let s11 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := i14, «end» := i15 }
            let s12 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 s10 s11
            let i16 ← store.HEAD
            let s13 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := i16, «end» := «from» }
            let i17 ← params.Form.dealt val
            let (share, off) ← glaze_lasting.zq.unpack_masked s13 i17
            let share1 ←
              moulin_core.secret.Secret.new
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) share
            let i18 ← params.Form.long val
            let i19 ← 2#usize * i18
            let «at» ← «from» + i19
            let size ← store.part val
            let s14 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := «from», «end» := «at» }
            let (own, off1) ← store.get_small s14 store.OWN_BITS off
            let i20 ← parties - 1#usize
            let provers := alloc.vec.Vec.with_capacity samples.Toward i20
            let i21 ← parties - 1#usize
            let verifiers := alloc.vec.Vec.with_capacity samples.On i21
            let i22 ← parties - 1#usize
            let sid1 := to_slice_mut_back1 s12
            let name1 := to_slice_mut_back s9
            let (off2, provers1, verifiers1) ←
              store.Store.read_loop { start := 0#usize, «end» := i22 } bytes
                val off1 «at» size provers verifiers
            let i23 ← core.hint.black_box off2
            let r5 ←
              glaze_lasting.error.check glaze_lasting.error.Abort.Faulty (i23 =
                0#u64)
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let key ← glaze_lasting.member.Member.impl.key member1
              let a2 ← glaze_lasting.member.Member.pair member1 party
              let z ←
                zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
              ok (core.result.Result.Ok
                {
                  form := val,
                  key,
                  party,
                  threshold,
                  «name» := name1,
                  sid := sid1,
                  share := share1,
                  own,
                  provers := provers1,
                  verifiers := verifiers1,
                  own_key := z
                })
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                store.Store (core.convert.FromSame glaze_lasting.error.Abort)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              store.Store (core.convert.FromSame glaze_lasting.error.Abort)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            store.Store (core.convert.FromSame glaze_lasting.error.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Store (core.convert.FromSame glaze_lasting.error.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Store (core.convert.FromSame glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Store (core.convert.FromSame glaze_lasting.error.Abort) residual

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Write}::bytes]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Write.bytes (self : store.Write) : Result (Slice Std.U8) := do
  let (v, _) := self
  ok (alloc.vec.Vec.deref v)

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::load]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.impl.load
  (member1 : glaze_lasting.member.Member) (store1 : Slice Std.U8)
  (marks : Slice Std.U8) :
  Result (core.result.Result store.Loaded glaze_lasting.error.Abort)
  := do
  let r ← store.Store.read member1 store1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len marks
    let i1 ← store.MARKS_BYTES
    let r1 ←
      glaze_lasting.error.check glaze_lasting.error.Abort.Faulty (i = i1)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 ← Slice.index_usize marks 0#usize
      let i3 ← Slice.index_usize marks 1#usize
      let i4 ← Slice.index_usize marks 2#usize
      let i5 ← Slice.index_usize marks 3#usize
      let list ←
        lift (core.num.U32.from_le_bytes
          (Array.make 4#usize [ i2, i3, i4, i5 ]))
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) val.own_key
      let v ← store.record a val.name val.party list
      let s := alloc.vec.Vec.deref v
      let b ← moulin_mpc.channel.same s marks
      let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Faulty b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) val.share
        let s1 := alloc.vec.Vec.deref v1
        let v2 ←
          alloc.slice.Slice.to_vec glaze_lasting.zq.Zq.Insts.CoreCloneClone s1
        let hat ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v2
        let (v3, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) hat
        let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
        let s3 ← glaze_lasting.ring.forward s2
        let v4 := deref_mut_back1 s3
        let hat1 := deref_mut_back v4
        let z ← glaze_lasting.member.Member.digest member1
        let l ← glaze_lasting.ext.Load.fresh
        ok (core.result.Result.Ok
          {
            store := val,
            hat := hat1,
            marks := list,
            owed := false,
            keys := z,
            load := l
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Loaded (core.convert.FromSame glaze_lasting.error.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Loaded (core.convert.FromSame glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Loaded (core.convert.FromSame glaze_lasting.error.Abort) residual

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::name]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.name
  (self : store.Loaded) : Result (Array Std.U8 64#usize) := do
  ok self.store.name

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::form]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.form (self : store.Loaded) : Result params.Form := do
  ok self.store.form

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::marked]: loop body 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.store.Loaded.marked_loop.body
  (i : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← i >>> j
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::marked]: loop 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.store.Loaded.marked_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => store.Loaded.marked_loop.body i iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::marked]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.marked
  (self : store.Loaded) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize)
    glaze_lasting.error.Abort)
  := do
  let r ←
    glaze_lasting.error.check glaze_lasting.error.Abort.Unwritten (¬ self.owed)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := alloc.vec.Vec.len self.store.provers
    let i1 ← i + 1#usize
    let out ←
      store.Loaded.marked_loop { start := 0#usize, «end» := i1 } self.marks
        (alloc.vec.Vec.new Std.Usize)
    ok (core.result.Result.Ok out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.Usize) (core.convert.FromSame
      glaze_lasting.error.Abort) residual

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::load_name]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.load_name
  (self : store.Loaded) : Result glaze_lasting.ext.Load := do
  glaze_lasting.ext.Load.copy self.load

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::serves]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.serves
  (self : store.Loaded) (member1 : glaze_lasting.member.Member) :
  Result Bool
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.keys
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let z ← glaze_lasting.member.Member.digest member1
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  moulin_mpc.channel.same s s1

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::admits]: loop body 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.store.Loaded.admits_loop.body
  (s : store.Store) (i : Std.U32) (set : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (inside : Bool) (marked : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.U32) (Bool
    × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inside, marked))
  | some i1 =>
    let i2 ← Slice.index_usize set i1
    let i3 := alloc.vec.Vec.len s.provers
    let i4 ← Slice.index_usize set i1
    let i5 ← i4 % 32#usize
    let i6 ← i >>> i5
    let i7 ← lift (i6 &&& 1#u32)
    let marked1 ← lift (marked ||| i7)
    ok (cont (iter1, inside && (i2 <= i3), marked1))

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::admits]: loop 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.store.Loaded.admits_loop
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) (i : Std.U32)
  (set : Slice Std.Usize) (inside : Bool) (marked : Std.U32) :
  Result (Bool × Std.U32)
  := do
  loop
    (fun (iter1, inside1, marked1) => store.Loaded.admits_loop.body s i set
      iter1 inside1 marked1)
    (iter, inside, marked)

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::admits]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.admits
  (self : store.Loaded) (load : glaze_lasting.ext.Load) (set : Slice Std.Usize)
  :
  Result (core.result.Result Unit glaze_lasting.error.Abort)
  := do
  let b ← glaze_lasting.ext.Load.same load self.load
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      glaze_lasting.error.check glaze_lasting.error.Abort.Unwritten (¬
        self.owed)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i := Slice.len set
      let (inside, marked) ←
        store.Loaded.admits_loop { start := 0#usize, «end» := i } self.store
          self.marks set true 0#u32
      let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task inside
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        glaze_lasting.error.check glaze_lasting.error.Abort.Marked (marked =
          0#u32)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame glaze_lasting.error.Abort) residual

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::mark]: loop body 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.store.Loaded.mark_loop.body
  (parties : Slice Std.Usize) (failed : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (self : store.Loaded) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Loaded)
    store.Loaded)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize failed i
    let i2 ← Slice.index_usize failed i
    let i3 ← core.num.U64.wrapping_neg i2
    let i4 ← lift (i1 ||| i3)
    let i5 ← i4 >>> 63#i32
    let any ← core.hint.black_box i5
    let i6 ← lift (UScalar.cast .U32 any)
    let i7 ← Slice.index_usize parties i
    let i8 ← i6 <<< i7
    let i9 ← lift (self.marks ||| i8)
    ok (cont (iter1, { self with marks := i9 }))

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::mark]: loop 0:
    Source: 'glaze/lasting-samples/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.store.Loaded.mark_loop
  (iter : core.ops.range.Range Std.Usize) (self : store.Loaded)
  (parties : Slice Std.Usize) (failed : Slice Std.U64) :
  Result store.Loaded
  := do
  loop
    (fun (iter1, self1) => store.Loaded.mark_loop.body parties failed iter1
      self1)
    (iter, self)

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::mark]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.mark
  (self : store.Loaded) (parties : Slice Std.Usize) (failed : Slice Std.U64) :
  Result (store.Write × store.Loaded)
  := do
  let i := Slice.len parties
  let self1 ←
    store.Loaded.mark_loop { start := 0#usize, «end» := i } self parties failed
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self1.store.own_key
  let v ← store.record a self1.store.name self1.store.party self1.marks
  let l ← store.Loaded.load_name { self1 with owed := true }
  ok ((v, l), { self1 with owed := true })

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::written]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.written
  (self : store.Loaded) (write : store.Write) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) × store.Loaded)
  := do
  let (b, write1, b1) ←
    if self.owed
    then
      do
      let (_, l) := write
      let b2 ← glaze_lasting.ext.Load.same l self.load
      ok (true, write, b2)
    else ok (false, write, false)
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.store.own_key
    let v ← store.record a self.store.name self.store.party self.marks
    let s := alloc.vec.Vec.deref v
    let (v1, _) := write1
    let s1 := alloc.vec.Vec.deref v1
    let b2 ← moulin_mpc.channel.same s s1
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.State b2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← ct.open core.marker.CopyU32 self.marks
      ok (core.result.Result.Ok (), { self with marks := i, owed := false })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, { self with owed := b })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, { self with owed := b })

/-- [glaze_lasting_samples::store::{glaze_lasting_samples::store::Loaded}::toward]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Loaded.toward
  (self : store.Loaded) (j : Std.Usize) :
  Result (samples.Toward × samples.On)
  := do
  let i ← lift (UScalar.cast_fromBool .Usize (j > self.store.party))
  let k ← j - i
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice samples.Toward)
      self.store.provers k
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice samples.On)
      self.store.verifiers k
  ok (t, o)

end glaze_lasting_samples
