-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingStore.Types
import Rust.GlazeLasting.Models
import Rust.Std.Extra.SliceEnds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::store::HEAD]
    Source: 'glaze/lasting/src/store.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.store.HEAD : Result Std.Usize := do
  let i ← 3#usize + 64#usize
  let i1 ← i + 3#usize
  let i2 ← i1 + 64#usize
  i2 + 64#usize

/-- [glaze_lasting::store::TAG]
    Source: 'glaze/lasting/src/store.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.store.TAG : Std.Usize := 32#usize

/-- [glaze_lasting::store::MARKS_BYTES]
    Source: 'glaze/lasting/src/store.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.store.MARKS_BYTES : Result Std.Usize := 4#usize + store.TAG

/-- [glaze_lasting::store::WIPE]
    Source: 'glaze/lasting/src/store.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.store.WIPE : Result Std.Usize := 1#usize <<< 14#i32

/-- [glaze_lasting::store::parts]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.parts (form : params.Form) : Result (Array Std.Usize 5#usize) := do
  let i ← params.Form.rows form
  let i1 ← params.COLUMNS * i
  let table ← zq.bytes i1
  let i2 ← 32#usize * params.COLUMNS
  let i3 ← 2#usize * params.COLUMNS
  let i4 ← 32#usize * params.COLUMNS
  let i5 ← params.Form.impl.digit form
  let i6 ← i4 * i5
  ok (Array.make 5#usize [ i2, table, i3, i6, table ])

/-- [glaze_lasting::store::tag]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.tag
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

/-- [glaze_lasting::store::record]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.record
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
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 109#u8, 97#u8, 114#u8, 107#u8,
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

/-- [glaze_lasting::store::owner]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.owner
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

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::name]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Store.impl.name
  (self : store.Store) : Result (Array Std.U8 64#usize) := do
  ok self.name

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::size]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Store.size
  (form : params.Form) (parties : Std.Usize) : Result Std.Usize := do
  let p ← store.parts form
  let i ← params.Form.dealt form
  let i1 ← zq.bytes i
  let i2 ← store.HEAD
  let i3 ← i2 + i1
  let i4 ← parties - 1#usize
  let i5 ← Array.index_usize p 0#usize
  let i6 ← Array.index_usize p 1#usize
  let i7 ← i5 + i6
  let i8 ← Array.index_usize p 2#usize
  let i9 ← i7 + i8
  let i10 ← Array.index_usize p 3#usize
  let i11 ← i9 + i10
  let i12 ← Array.index_usize p 4#usize
  let i13 ← i11 + i12
  let i14 ← i4 * i13
  let i15 ← i3 + i14
  i15 + store.TAG

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::write]: loop body 1:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.store.Store.write_loop0_loop0.body
  (v : columns.Verifier) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    columns.Verifier))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, v))
  | some c =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) v.held.digits
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v2 c
    let a ← lift (core.num.U16.to_le_bytes i)
    let s ← lift (Array.to_slice a)
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::write]: loop 1:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting.store.Store.write_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (v : columns.Verifier) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × columns.Verifier)
  := do
  loop
    (fun (iter1, out1) => store.Store.write_loop0_loop0.body v iter1 out1)
    (iter, out)

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::write]: loop body 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.store.Store.write_loop0.body
  (v : alloc.vec.Vec columns.Prover) (v1 : alloc.vec.Vec columns.Verifier)
  (iter : core.ops.range.Range Std.Usize)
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
        columns.Prover) v k
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        columns.Verifier) v1 k
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) p.roots
    let s := alloc.vec.Vec.deref v4
    let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) p.tags.data
    let s1 := alloc.vec.Vec.deref v6
    let out1 := deref_mut_back v5
    let (v7, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let v8 ← zq.pack s1 v7
    let out2 := deref_mut_back1 v8
    let (out3, v9) ←
      store.Store.write_loop0_loop0
        { start := 0#usize, «end» := params.COLUMNS } out2 v2
    let (v10, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out3
    let v11 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) v9.held.paths
    let s2 := alloc.vec.Vec.deref v11
    let v12 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v10 s2
    let v13 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) v9.keys.data
    let s3 := alloc.vec.Vec.deref v13
    let out4 := deref_mut_back2 v12
    let (v14, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out4
    let v15 ← zq.pack s3 v14
    let out5 := deref_mut_back3 v15
    ok (cont (iter1, out5))

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::write]: loop 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting.store.Store.write_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec columns.Prover)
  (v1 : alloc.vec.Vec columns.Verifier)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => store.Store.write_loop0.body v v1 iter1 out1)
    (iter, out)

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::write]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Store.write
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
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.share
  let s3 := alloc.vec.Vec.deref v8
  let out3 := deref_mut_back2 v7
  let (v9, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let v10 ← zq.pack s3 v9
  let i2 ← parties - 1#usize
  let out4 := deref_mut_back3 v10
  let out5 ←
    store.Store.write_loop0 { start := 0#usize, «end» := i2 } self.provers
      self.verifiers out4
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.own
  let s4 ←
    lift (Array.to_slice
      (Array.make 19#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8, 115#u8,
        116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 115#u8, 116#u8, 111#u8, 114#u8,
        101#u8
        ]))
  let v11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out5
  let s5 := alloc.vec.Vec.deref v11
  let made ← store.tag a s4 s5
  let (v12, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out5
  let s6 ← lift (Array.to_slice made)
  let v13 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v12 s6
  let out6 := deref_mut_back4 v13
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.own
  let v14 ← store.record a1 self.name self.party 0#u32
  ok (out6, v14)

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::take]: loop body 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.store.Store.take_loop.body
  (bytes : Slice Std.U8) (depth : Std.Usize) («at» : Array Std.Usize 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (digits : moulin_core.secret.Secret (alloc.vec.Vec Std.U16)) (off : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U16)) × Std.U64)
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.U16)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (digits, off))
  | some c =>
    let i ← Array.index_usize «at» 1#usize
    let i1 ← 2#usize * c
    let i2 ← i + i1
    let i3 ← Slice.index_usize bytes i2
    let i4 ← lift (UScalar.cast .U16 i3)
    let i5 ← Array.index_usize «at» 1#usize
    let i6 ← 2#usize * c
    let i7 ← i5 + i6
    let i8 ← i7 + 1#usize
    let i9 ← Slice.index_usize bytes i8
    let i10 ← lift (UScalar.cast .U16 i9)
    let i11 ← i10 <<< 8#i32
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) digits
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) v
        c
    let i12 ← lift (i4 ||| i11)
    let v1 := index_mut_back i12
    let digits1 := deref_mut_back v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U16.Insts.ZeroizeDefaultIsZeroes) digits1
    let i13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v2 c
    let i14 ← i13 >>> depth
    let i15 ← lift (UScalar.cast .U64 i14)
    let off1 ← lift (off ||| i15)
    ok (cont (iter1, digits1, off1))

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::take]: loop 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting.store.Store.take_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (depth : Std.Usize) («at» : Array Std.Usize 4#usize)
  (digits : moulin_core.secret.Secret (alloc.vec.Vec Std.U16)) (off : Std.U64)
  :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.U16)) × Std.U64)
  := do
  loop
    (fun (iter1, digits1, off1) => store.Store.take_loop.body bytes depth «at»
      iter1 digits1 off1)
    (iter, digits, off)

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::take]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Store.take
  (self : store.Store) (j : Std.Usize) (bytes : Slice Std.U8) :
  Result (Std.U64 × store.Store)
  := do
  let p ← store.parts self.form
  let rows ← params.Form.rows self.form
  let depth ← params.Form.impl.digit self.form
  let i ← Array.index_usize p 0#usize
  let i1 ← Array.index_usize p 0#usize
  let i2 ← Array.index_usize p 1#usize
  let i3 ← i1 + i2
  let i4 ← Array.index_usize p 0#usize
  let i5 ← Array.index_usize p 1#usize
  let i6 ← i4 + i5
  let i7 ← Array.index_usize p 2#usize
  let i8 ← i6 + i7
  let i9 ← Array.index_usize p 0#usize
  let i10 ← Array.index_usize p 1#usize
  let i11 ← i9 + i10
  let i12 ← Array.index_usize p 2#usize
  let i13 ← i11 + i12
  let i14 ← Array.index_usize p 3#usize
  let i15 ← i13 + i14
  let i16 ← Array.index_usize (Array.make 4#usize [ i, i3, i8, i15 ]) 0#usize
  let i17 ← Array.index_usize (Array.make 4#usize [ i, i3, i8, i15 ]) 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := i16, «end» := i17 }
  let i18 ← params.COLUMNS * rows
  let (tags, first) ← zq.unpack_masked s i18
  let i19 ← Array.index_usize (Array.make 4#usize [ i, i3, i8, i15 ]) 3#usize
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
      { start := i19 }
  let i20 ← params.COLUMNS * rows
  let (keys, second) ← zq.unpack_masked s1 i20
  let v ← alloc.vec.from_elem core.clone.CloneU16 0#u16 params.COLUMNS
  let digits ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U16.Insts.ZeroizeDefaultIsZeroes) v
  let off ← lift (first ||| second)
  let (digits1, off1) ←
    store.Store.take_loop { start := 0#usize, «end» := params.COLUMNS } bytes
      depth (Array.make 4#usize [ i, i3, i8, i15 ]) digits off
  let i21 ← Array.index_usize (Array.make 4#usize [ i, i3, i8, i15 ]) 0#usize
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := i21 }
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  let roots ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let i22 ← Array.index_usize (Array.make 4#usize [ i, i3, i8, i15 ]) 2#usize
  let i23 ← Array.index_usize (Array.make 4#usize [ i, i3, i8, i15 ]) 3#usize
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := i22, «end» := i23 }
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
  let paths ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v2
  let s4 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) tags
  let s5 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      zq.Zq.Insts.ZeroizeDefaultIsZeroes) keys
  let n ← trees.Names.new self.sid self.party j 0#u8
  let v3 ←
    alloc.vec.Vec.push self.provers
      ({ names := n, depth, roots, tags := { rows, data := s4 } } :
      columns.Prover)
  let n1 ← trees.Names.new self.sid j self.party 0#u8
  let v4 ←
    alloc.vec.Vec.push self.verifiers
      ({
         names := n1,
         depth,
         held := { digits := digits1, paths },
         keys := { rows, data := s5 }
       } : columns.Verifier)
  ok (off1, { self with provers := v3, verifiers := v4 })

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::read]: loop body 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.store.Store.read_loop.body
  (bytes : Slice Std.U8) (party : Std.Usize) («from» : Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize) (off : Std.U64)
  (store1 : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    store.Store) (Std.U64 × store.Store))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (off, store1))
  | some k =>
    let i ← lift (UScalar.cast_fromBool .Usize (k >= party))
    let i1 ← k + i
    let i2 ← each * k
    let i3 ← «from» + i2
    let i4 ← k + 1#usize
    let i5 ← each * i4
    let i6 ← «from» + i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i3, «end» := i6 }
    let (i7, store2) ← store.Store.take store1 i1 s
    let off1 ← lift (off ||| i7)
    ok (cont (iter1, off1, store2))

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::read]: loop 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting.store.Store.read_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (party : Std.Usize) («from» : Std.Usize) (off : Std.U64)
  (store1 : store.Store) (each : Std.Usize) :
  Result (Std.U64 × store.Store)
  := do
  loop
    (fun (iter1, off1, store2) => store.Store.read_loop.body bytes party «from»
      each iter1 off1 store2)
    (iter, off, store1)

/-- [glaze_lasting::store::{glaze_lasting::store::Store}::read]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Store.read
  (member1 : member.Member) (bytes : Slice Std.U8) :
  Result (core.result.Result store.Store error.Abort)
  := do
  let i := Slice.len bytes
  let i1 ← store.HEAD
  let r ← error.check error.Abort.Faulty (i > i1)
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
        { «end» := 3#usize }
    let o ← params.Form.read s1
    let r1 ← core.option.Option.ok_or o error.Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let party ← member.Member.impl.party member1
      let threshold ← member.Member.impl.threshold member1
      let parties ← member.Member.parties member1
      let a ← member.Member.impl.key member1
      let v ←
        store.owner val a (Array.make 3#usize [ party, threshold, parties ])
      let s2 := alloc.vec.Vec.deref v
      let b ← core.slice.Slice.starts_with core.cmp.PartialEqU8 bytes s2
      let r2 ← error.check error.Abort.Task b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i3 := Slice.len bytes
        let i4 ← store.Store.size val parties
        let r3 ← error.check error.Abort.Faulty (i3 = i4)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i5 := Slice.len bytes
          let «end» ← i5 - store.TAG
          let a1 ← member.Member.pair member1 party
          let s3 ←
            lift (Array.to_slice
              (Array.make 19#usize [
                103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 108#u8, 97#u8,
                115#u8, 116#u8, 105#u8, 110#u8, 103#u8, 47#u8, 115#u8, 116#u8,
                111#u8, 114#u8, 101#u8
                ]))
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
              { «end» }
          let a2 ← store.tag a1 s3 s4
          let s5 ← lift (Array.to_slice a2)
          let s6 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
              { start := «end» }
          let b1 ← moulin_mpc.channel.same s5 s6
          let r4 ← error.check error.Abort.Faulty b1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let «name» := Array.repeat 64#usize 0#u8
            let sid := Array.repeat 64#usize 0#u8
            let i6 ← params.Form.dealt val
            let i7 ← zq.bytes i6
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
            let (share, off) ← zq.unpack_masked s13 i17
            let i18 ← parties - 1#usize
            let provers := alloc.vec.Vec.with_capacity columns.Prover i18
            let i19 ← parties - 1#usize
            let verifiers := alloc.vec.Vec.with_capacity columns.Verifier i19
            let key ← member.Member.impl.key member1
            let share1 ←
              moulin_core.secret.Secret.new
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                zq.Zq.Insts.ZeroizeDefaultIsZeroes) share
            let a3 ← member.Member.pair member1 party
            let z ←
              zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a3
            let name1 := to_slice_mut_back s9
            let sid1 := to_slice_mut_back1 s12
            let i20 ← «end» - «from»
            let i21 ← parties - 1#usize
            let each ← i20 / i21
            let i22 ← parties - 1#usize
            let (off1, store1) ←
              store.Store.read_loop { start := 0#usize, «end» := i22 } bytes
                party «from» off
                {
                  form := val,
                  key,
                  party,
                  threshold,
                  «name» := name1,
                  sid := sid1,
                  share := share1,
                  provers,
                  verifiers,
                  own := z
                } each
            let i23 ← core.hint.black_box off1
            let r5 ← error.check error.Abort.Faulty (i23 = 0#u64)
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok store1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                store.Store (core.convert.FromSame error.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              store.Store (core.convert.FromSame error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            store.Store (core.convert.FromSame error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Store (core.convert.FromSame error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Store (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Store (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::store::{glaze_lasting::store::Write}::bytes]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Write.bytes (self : store.Write) : Result (Slice Std.U8) := do
  let (v, _) := self
  ok (alloc.vec.Vec.deref v)

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::load]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.impl.load
  (member1 : member.Member) (store1 : Slice Std.U8) (marks : Slice Std.U8) :
  Result (core.result.Result store.Loaded error.Abort)
  := do
  let r ← store.Store.read member1 store1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len marks
    let i1 ← store.MARKS_BYTES
    let r1 ← error.check error.Abort.Faulty (i = i1)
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
          U8.Insts.ZeroizeDefaultIsZeroes)) val.own
      let v ← store.record a val.name val.party list
      let s := alloc.vec.Vec.deref v
      let b ← moulin_mpc.channel.same s marks
      let r2 ← error.check error.Abort.Faulty b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            zq.Zq.Insts.ZeroizeDefaultIsZeroes) val.share
        let s1 := alloc.vec.Vec.deref v1
        let v2 ← alloc.slice.Slice.to_vec zq.Zq.Insts.CoreCloneClone s1
        let hat ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            zq.Zq.Insts.ZeroizeDefaultIsZeroes) v2
        let (v3, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            zq.Zq.Insts.ZeroizeDefaultIsZeroes) hat
        let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
        let s3 ← ring.forward s2
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            zq.Zq.Insts.ZeroizeDefaultIsZeroes) val.share
        let i6 ← params.Form.keyed val.form
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            zq.Zq) v4 { «end» := i6 }
        let rows ← code.encode s4
        let v5 := deref_mut_back1 s3
        let hat1 := deref_mut_back v5
        let z ← member.Member.digest member1
        let l ← ext.Load.fresh
        ok (core.result.Result.Ok
          {
            store := val,
            hat := hat1,
            rows,
            marks := list,
            owed := false,
            keys := z,
            load := l
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Loaded (core.convert.FromSame error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        store.Loaded (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      store.Loaded (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::name]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.name
  (self : store.Loaded) : Result (Array Std.U8 64#usize) := do
  ok self.store.name

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::form]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.form (self : store.Loaded) : Result params.Form := do
  ok self.store.form

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::marked]: loop body 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.store.Loaded.marked_loop.body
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

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::marked]: loop 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting.store.Loaded.marked_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => store.Loaded.marked_loop.body i iter1 out1)
    (iter, out)

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::marked]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.marked
  (self : store.Loaded) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) error.Abort)
  := do
  let r ← error.check error.Abort.Unwritten (¬ self.owed)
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
      (alloc.vec.Vec Std.Usize) (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::load_name]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.load_name (self : store.Loaded) : Result ext.Load := do
  ext.Load.copy self.load

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::serves]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.serves
  (self : store.Loaded) (member1 : member.Member) : Result Bool := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.keys
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let z ← member.Member.digest member1
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  moulin_mpc.channel.same s s1

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::admits]: loop body 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.store.Loaded.admits_loop.body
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

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::admits]: loop 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting.store.Loaded.admits_loop
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) (i : Std.U32)
  (set : Slice Std.Usize) (inside : Bool) (marked : Std.U32) :
  Result (Bool × Std.U32)
  := do
  loop
    (fun (iter1, inside1, marked1) => store.Loaded.admits_loop.body s i set
      iter1 inside1 marked1)
    (iter, inside, marked)

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::admits]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.admits
  (self : store.Loaded) (load : ext.Load) (set : Slice Std.Usize) :
  Result (core.result.Result Unit error.Abort)
  := do
  let b ← ext.Load.same load self.load
  let r ← error.check error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← error.check error.Abort.Unwritten (¬ self.owed)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i := Slice.len set
      let (inside, marked) ←
        store.Loaded.admits_loop { start := 0#usize, «end» := i } self.store
          self.marks set true 0#u32
      let r2 ← error.check error.Abort.Task inside
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        error.check error.Abort.Marked (marked = 0#u32)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::mark]: loop body 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.store.Loaded.mark_loop.body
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

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::mark]: loop 0:
    Source: 'glaze/lasting/src/store.rs' -/
@[rust_loop]
def _root_.glaze_lasting.store.Loaded.mark_loop
  (iter : core.ops.range.Range Std.Usize) (self : store.Loaded)
  (parties : Slice Std.Usize) (failed : Slice Std.U64) :
  Result store.Loaded
  := do
  loop
    (fun (iter1, self1) => store.Loaded.mark_loop.body parties failed iter1
      self1)
    (iter, self)

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::mark]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.mark
  (self : store.Loaded) (parties : Slice Std.Usize) (failed : Slice Std.U64) :
  Result (store.Write × store.Loaded)
  := do
  let i := Slice.len parties
  let self1 ←
    store.Loaded.mark_loop { start := 0#usize, «end» := i } self parties failed
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self1.store.own
  let v ← store.record a self1.store.name self1.store.party self1.marks
  let l ← store.Loaded.load_name { self1 with owed := true }
  ok ((v, l), { self1 with owed := true })

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::written]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.written
  (self : store.Loaded) (write : store.Write) :
  Result ((core.result.Result Unit error.Abort) × store.Loaded)
  := do
  let (b, write1, b1) ←
    if self.owed
    then
      do
      let (_, l) := write
      let b2 ← ext.Load.same l self.load
      ok (true, write, b2)
    else ok (false, write, false)
  let r ← error.check error.Abort.State b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.store.own
    let v ← store.record a self.store.name self.store.party self.marks
    let s := alloc.vec.Vec.deref v
    let (v1, _) := write1
    let s1 := alloc.vec.Vec.deref v1
    let b2 ← moulin_mpc.channel.same s s1
    let r1 ← error.check error.Abort.State b2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← ct.open core.marker.CopyU32 self.marks
      ok (core.result.Result.Ok (), { self with marks := i, owed := false })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
      ok (r2, { self with owed := b })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, { self with owed := b })

/-- [glaze_lasting::store::{glaze_lasting::store::Loaded}::toward]:
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Loaded.toward
  (self : store.Loaded) (j : Std.Usize) :
  Result (columns.Prover × columns.Verifier)
  := do
  let i ← lift (UScalar.cast_fromBool .Usize (j > self.store.party))
  let k ← j - i
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice columns.Prover)
      self.store.provers k
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      columns.Verifier) self.store.verifiers k
  ok (p, v)

end glaze_lasting
