-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesScore.Types
import Rust.GlazeSamplesScore.Funs.RelationValues
import Rust.GlazeSamplesScore.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::relation::signed::EXPONENT]
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.signed.EXPONENT : Std.U32 := 100#u32

/-- [glaze_lasting_samples::relation::signed::TEST]
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.signed.TEST : Result glaze_joined.form.Test := do
  let i ← 1#i128 <<< relation.signed.EXPONENT
  ok
    {
      rows := relation.values.ROWS,
      sigma := 3427648#i64,
      bound := 838744748261826#i64,
      z_bits := 25#u32,
      per_square := 87629727456289083434027389325180#i128,
      log_m := i
    }

/-- [glaze_lasting_samples::relation::signed::LN2]
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.signed.LN2 : Std.I128 :=
  58966440806378323534486035691038621099#i128

/-- [glaze_lasting_samples::relation::signed::CHANCE]
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.signed.CHANCE : Std.U32 := 120#u32

/-- [glaze_lasting_samples::relation::signed::ONE]
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.signed.ONE : Result Std.I128 := 1#i128 <<< relation.signed.CHANCE

/-- [glaze_lasting_samples::relation::signed::ROOM]
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.signed.ROOM : Result Std.I128 := do
  let i ← relation.signed.EXPONENT - 96#u32
  1#i128 <<< i

/-- [glaze_lasting_samples::relation::signed::TERMS]
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.signed.TERMS : Std.I128 := 28#i128

/-- [glaze_lasting_samples::relation::signed::words]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.words_loop.body
  (b : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b
    let i1 ← 4#usize * i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b
    let i3 ← 4#usize * i
    let i4 ← i3 + 1#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i4
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b
    let i6 ← 4#usize * i
    let i7 ← i6 + 2#usize
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2 i7
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b
    let i9 ← 4#usize * i
    let i10 ← i9 + 3#usize
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v3 i10
    let i12 ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ i2, i5, i8, i11 ]))
    let s ← Slice.update out i i12
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::signed::words]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.words_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (b : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => relation.signed.words_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::signed::words]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.words
  (s : mldsa.keccak.Stream) (out : Slice Std.U32) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  let i := Slice.len out
  let i1 ← 4#usize * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let b ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let i2 := Slice.len out
  let v2 := deref_mut_back1 s3
  let b1 := deref_mut_back v2
  let out1 ←
    relation.signed.words_loop { start := 0#usize, «end» := i2 } out b1
  ok (s2, out1)

/-- [glaze_lasting_samples::relation::signed::past]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.past (word : Std.U32) : Result Bool := do
  let i ← word >>> 1#i32
  let s ← lift (Array.to_slice glaze_joined.short.SIZES)
  let i1 := Slice.len s
  let i2 ← i1 - 1#usize
  let i3 ← Array.index_usize glaze_joined.short.SIZES i2
  ok (i >= i3)

/-- [glaze_lasting_samples::relation::signed::row]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.row_loop0.body
  (w : Array Std.U32 391#usize) (iter : core.ops.range.Range Std.Usize)
  (again : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done again)
  | some i =>
    let i1 ← Array.index_usize w i
    let b ← relation.signed.past i1
    ok (cont (iter1, again || b))

/-- [glaze_lasting_samples::relation::signed::row]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.row_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 391#usize)
  (again : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, again1) => relation.signed.row_loop0.body w iter1 again1)
    (iter, again)

/-- [glaze_lasting_samples::relation::signed::row]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.row_loop1_loop0.body
  (i : Std.Usize) (s : mldsa.keccak.Stream) (w : Array Std.U32 391#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U32 391#usize))
    (mldsa.keccak.Stream × (Array Std.U32 391#usize)))
  := do
  let i1 ← Array.index_usize w i
  let b ← relation.signed.past i1
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then
    let i2 ← i + 1#usize
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) w
        { start := i, «end» := i2 }
    let (s2, s3) ← relation.signed.words s s1
    let w1 := index_mut_back s3
    ok (cont (s2, w1))
  else ok (done (s, w))

/-- [glaze_lasting_samples::relation::signed::row]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.row_loop1_loop0
  (s : mldsa.keccak.Stream) (w : Array Std.U32 391#usize) (i : Std.Usize) :
  Result (mldsa.keccak.Stream × (Array Std.U32 391#usize))
  := do
  loop
    (fun (s1, w1) => relation.signed.row_loop1_loop0.body i s1 w1)
    (s, w)

/-- [glaze_lasting_samples::relation::signed::row]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.row_loop1.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (w : Array Std.U32 391#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array Std.U32 391#usize)) (mldsa.keccak.Stream × (Array Std.U32
    391#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, w))
  | some i =>
    let (s1, w1) ← relation.signed.row_loop1_loop0 s w i
    ok (cont (iter1, s1, w1))

/-- [glaze_lasting_samples::relation::signed::row]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.row_loop1
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (w : Array Std.U32 391#usize) :
  Result (mldsa.keccak.Stream × (Array Std.U32 391#usize))
  := do
  loop
    (fun (iter1, s1, w1) => relation.signed.row_loop1.body iter1 s1 w1)
    (iter, s, w)

/-- [glaze_lasting_samples::relation::signed::row]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.row
  (s : mldsa.keccak.Stream) (w : Array Std.U32 391#usize) :
  Result (mldsa.keccak.Stream × (Array Std.U32 391#usize))
  := do
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut w)
  let (s2, s3) ← relation.signed.words s s1
  let i ← relation.values.TESTED
  let w1 := to_slice_mut_back s3
  let again ←
    relation.signed.row_loop0 { start := 0#usize, «end» := i } w1 false
  let b ← ct.open core.core.marker.CopyBool again
  if b
  then
    let i1 ← relation.values.TESTED
    relation.signed.row_loop1 { start := 0#usize, «end» := i1 } s2 w1
  else ok (s2, w1)

/-- [glaze_lasting_samples::relation::signed::signed]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.signed
  (size : Std.U32) (word : Std.U32) : Result Std.I16 := do
  let i ← lift (word &&& 1#u32)
  let sign ← lift (core.num.U32.wrapping_sub 0#u32 i)
  let i1 ← lift (size ^^^ sign)
  let i2 ← lift (core.num.U32.wrapping_sub i1 sign)
  ok (UScalar.hcast .I16 i2)

/-- [glaze_lasting_samples::relation::signed::hidden_matrix]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.hidden_matrix_loop0_loop0_loop0.body
  (w : zeroize.Zeroizing (Array Std.U32 391#usize)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (size : zeroize.Zeroizing (Array Std.I32 391#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I32 391#usize))) (zeroize.Zeroizing (Array Std.I32 391#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 391#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) size
    let i1 ← Array.index_usize a i
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 391#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) w
    let i2 ← Array.index_usize a1 i
    let i3 ← i2 >>> 1#i32
    let i4 ← lift (UScalar.hcast .I32 i3)
    let i5 ← Array.index_usize glaze_joined.short.SIZES x
    let i6 ← lift (UScalar.hcast .I32 i5)
    let i7 ← lift (IScalar.cast_fromBool .I32 (i4 >= i6))
    let i8 ← lift (core.num.I32.wrapping_add i1 i7)
    let (a2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 391#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) size
    let a3 ← Array.update a2 i i8
    let z := deref_mut_back a3
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::relation::signed::hidden_matrix]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.hidden_matrix_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (Array Std.U32 391#usize))
  (size : zeroize.Zeroizing (Array Std.I32 391#usize)) (x : Std.Usize) :
  Result (zeroize.Zeroizing (Array Std.I32 391#usize))
  := do
  loop
    (fun (iter1, size1) => relation.signed.hidden_matrix_loop0_loop0_loop0.body
      w x iter1 size1)
    (iter, size)

/-- [glaze_lasting_samples::relation::signed::hidden_matrix]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.hidden_matrix_loop0_loop0.body
  (w : zeroize.Zeroizing (Array Std.U32 391#usize))
  (iter : core.ops.range.Range Std.Usize)
  (size : zeroize.Zeroizing (Array Std.I32 391#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I32 391#usize))) (zeroize.Zeroizing (Array Std.I32 391#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some x =>
    let i ← relation.values.TESTED
    let size1 ←
      relation.signed.hidden_matrix_loop0_loop0_loop0
        { start := 0#usize, «end» := i } w size x
    ok (cont (iter1, size1))

/-- [glaze_lasting_samples::relation::signed::hidden_matrix]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.hidden_matrix_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (Array Std.U32 391#usize))
  (size : zeroize.Zeroizing (Array Std.I32 391#usize)) :
  Result (zeroize.Zeroizing (Array Std.I32 391#usize))
  := do
  loop
    (fun (iter1, size1) => relation.signed.hidden_matrix_loop0_loop0.body w
      iter1 size1)
    (iter, size)

/-- [glaze_lasting_samples::relation::signed::hidden_matrix]: loop body 3:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.hidden_matrix_loop0_loop1.body
  (w : zeroize.Zeroizing (Array Std.U32 391#usize))
  (size : zeroize.Zeroizing (Array Std.I32 391#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.I16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I16))
    (Slice Std.I16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 391#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) size
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.hcast .U32 i1)
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 391#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) w
    let i3 ← Array.index_usize a1 i
    let i4 ← relation.signed.signed i2 i3
    let i5 ← relation.values.TESTED
    let i6 ← j * i5
    let i7 ← i6 + i
    let s ← Slice.update g i7 i4
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::signed::hidden_matrix]: loop 3:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.hidden_matrix_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.I16)
  (w : zeroize.Zeroizing (Array Std.U32 391#usize))
  (size : zeroize.Zeroizing (Array Std.I32 391#usize)) (j : Std.Usize) :
  Result (Slice Std.I16)
  := do
  loop
    (fun (iter1, g1) => relation.signed.hidden_matrix_loop0_loop1.body w size j
      iter1 g1)
    (iter, g)

/-- [glaze_lasting_samples::relation::signed::hidden_matrix]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.hidden_matrix_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (g : Slice Std.I16) (w : zeroize.Zeroizing (Array Std.U32 391#usize))
  (size : zeroize.Zeroizing (Array Std.I32 391#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.I16) × (zeroize.Zeroizing (Array Std.U32 391#usize)) ×
    (zeroize.Zeroizing (Array Std.I32 391#usize))) (mldsa.keccak.Stream ×
    (Slice Std.I16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, g))
  | some j =>
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 391#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) w
    let (s1, a1) ← relation.signed.row s a
    let (a2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 391#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) size
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a2)
    let s3 ← core.slice.Slice.fill core.clone.CloneI32 s2 0#i32
    let s4 ← lift (Array.to_slice glaze_joined.short.SIZES)
    let i := Slice.len s4
    let i1 ← i - 1#usize
    let a3 := to_slice_mut_back s3
    let size1 := deref_mut_back1 a3
    let w1 := deref_mut_back a1
    let size2 ←
      relation.signed.hidden_matrix_loop0_loop0
        { start := 0#usize, «end» := i1 } w1 size1
    let i2 ← relation.values.TESTED
    let g1 ←
      relation.signed.hidden_matrix_loop0_loop1
        { start := 0#usize, «end» := i2 } g w1 size2 j
    ok (cont (iter1, s1, g1, w1, size2))

/-- [glaze_lasting_samples::relation::signed::hidden_matrix]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.hidden_matrix_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (g : Slice Std.I16) (w : zeroize.Zeroizing (Array Std.U32 391#usize))
  (size : zeroize.Zeroizing (Array Std.I32 391#usize)) :
  Result (mldsa.keccak.Stream × (Slice Std.I16))
  := do
  loop
    (fun (iter1, s1, g1, w1, size1) => relation.signed.hidden_matrix_loop0.body
      iter1 s1 g1 w1 size1)
    (iter, s, g, w, size)

/-- [glaze_lasting_samples::relation::signed::hidden_matrix]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.hidden_matrix
  (s : mldsa.keccak.Stream) (g : Slice Std.I16) :
  Result (mldsa.keccak.Stream × (Slice Std.I16))
  := do
  let a := Array.repeat 391#usize 0#u32
  let w ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 391#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 := Array.repeat 391#usize 0#i32
  let size ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 391#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) a1
  relation.signed.hidden_matrix_loop0
    { start := 0#usize, «end» := relation.values.ROWS } s g w size

/-- [glaze_lasting_samples::relation::signed::matrix]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.matrix_loop0_loop0_loop0.body
  (w : Array Std.U32 391#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.I32) (size : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done size)
  | some bit =>
    let step ← 128#usize >>> bit
    let i1 ← size + step
    let s ← lift (Array.to_slice glaze_joined.short.SIZES)
    let i2 := Slice.len s
    if i1 < i2
    then
      let i3 ← Array.index_usize w i
      let i4 ← i3 >>> 1#i32
      let i5 ← size + step
      let i6 ← i5 - 1#usize
      let i7 ← Array.index_usize glaze_joined.short.SIZES i6
      if i4 >= i7
      then let size1 ← size + step
           ok (cont (iter1, size1))
      else ok (cont (iter1, size))
    else ok (cont (iter1, size))

/-- [glaze_lasting_samples::relation::signed::matrix]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.matrix_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.I32) (w : Array Std.U32 391#usize)
  (i : Std.Usize) (size : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, size1) => relation.signed.matrix_loop0_loop0_loop0.body w i
      iter1 size1)
    (iter, size)

/-- [glaze_lasting_samples::relation::signed::matrix]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.matrix_loop0_loop0.body
  (w : Array Std.U32 391#usize) (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec Std.I16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I16)) (alloc.vec.Vec Std.I16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let size ←
      relation.signed.matrix_loop0_loop0_loop0
        { start := 0#i32, «end» := 8#i32 } w i 0#usize
    let i1 ← lift (UScalar.cast .U32 size)
    let i2 ← Array.index_usize w i
    let i3 ← relation.signed.signed i1 i2
    let g1 ← alloc.vec.Vec.push g i3
    ok (cont (iter1, g1))

/-- [glaze_lasting_samples::relation::signed::matrix]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.matrix_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 391#usize)
  (g : alloc.vec.Vec Std.I16) :
  Result (alloc.vec.Vec Std.I16)
  := do
  loop
    (fun (iter1, g1) => relation.signed.matrix_loop0_loop0.body w iter1 g1)
    (iter, g)

/-- [glaze_lasting_samples::relation::signed::matrix]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.matrix_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (w : Array Std.U32 391#usize) (g : alloc.vec.Vec Std.I16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array Std.U32 391#usize) × (alloc.vec.Vec Std.I16)) ((alloc.vec.Vec
    Std.I16) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, s))
  | some _ =>
    let (s1, w1) ← relation.signed.row s w
    let i ← relation.values.TESTED
    let g1 ←
      relation.signed.matrix_loop0_loop0 { start := 0#usize, «end» := i } w1 g
    ok (cont (iter1, s1, w1, g1))

/-- [glaze_lasting_samples::relation::signed::matrix]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.matrix_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (w : Array Std.U32 391#usize) (g : alloc.vec.Vec Std.I16) :
  Result ((alloc.vec.Vec Std.I16) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, s1, w1, g1) => relation.signed.matrix_loop0.body iter1 s1 w1
      g1)
    (iter, s, w, g)

/-- [glaze_lasting_samples::relation::signed::matrix]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.matrix
  (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.I16) × mldsa.keccak.Stream)
  := do
  let w := Array.repeat 391#usize 0#u32
  let i ← relation.values.TESTED
  let i1 ← relation.values.ROWS * i
  let g := alloc.vec.Vec.with_capacity Std.I16 i1
  relation.signed.matrix_loop0
    { start := 0#usize, «end» := relation.values.ROWS } s w g

/-- [glaze_lasting_samples::relation::signed::times]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.times_loop0_loop0.body
  (x : Slice Std.I32) (row : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← Slice.index_usize x i
    let i4 ← lift (core.num.I32.wrapping_mul i2 i3)
    let sum1 ← lift (core.num.I32.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::relation::signed::times]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32)
  (row : Slice Std.I16) (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => relation.signed.times_loop0_loop0.body x row iter1
      sum1)
    (iter, sum)

/-- [glaze_lasting_samples::relation::signed::times]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.times_loop0.body
  (g : Slice Std.I16) (x : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i ← relation.values.TESTED
    let i1 ← j * i
    let i2 ← j + 1#usize
    let i3 ← relation.values.TESTED
    let i4 ← i2 * i3
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) g { start := i1, «end» := i4 }
    let i5 ← relation.values.TESTED
    let sum ←
      relation.signed.times_loop0_loop0 { start := 0#usize, «end» := i5 } x row
        0#i32
    let i6 ← lift (IScalar.cast .I64 sum)
    let s ← Slice.update v j i6
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::signed::times]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.times_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.I16)
  (x : Slice Std.I32) (v : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, v1) => relation.signed.times_loop0.body g x iter1 v1)
    (iter, v)

/-- [glaze_lasting_samples::relation::signed::times]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.signed.times
  (g : Slice Std.I16) (x : Slice Std.I32) (v : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  relation.signed.times_loop0
    { start := 0#usize, «end» := relation.values.ROWS } g x v

/-- [glaze_lasting_samples::relation::signed::inner]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.inner_loop.body
  (a : Slice Std.I64) (b : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Slice.index_usize a j
    let i1 ← Slice.index_usize b j
    let i2 ← lift (core.num.I64.wrapping_mul i i1)
    let sum1 ← lift (core.num.I64.wrapping_add sum i2)
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::relation::signed::inner]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.inner_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.I64)
  (b : Slice Std.I64) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => relation.signed.inner_loop.body a b iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_samples::relation::signed::inner]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.inner
  (a : Slice Std.I64) (b : Slice Std.I64) : Result Std.I64 := do
  let i := Slice.len a
  relation.signed.inner_loop { start := 0#usize, «end» := i } a b 0#i64

/-- [glaze_lasting_samples::relation::signed::bounded]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.bounded (z : Slice Std.I64) : Result Bool := do
  let i ← relation.signed.inner z z
  let t ← relation.signed.TEST
  ok (i <= t.bound)

/-- [glaze_lasting_samples::relation::signed::power]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.power_loop.body
  (t : Std.I128) (iter : core.ops.range.Range Std.I128) (acc : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.I128) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI128 iter
  match o with
  | none => ok (done acc)
  | some step =>
    let i ← glaze.fixed.mul_shift t acc relation.signed.CHANCE
    let i1 ← relation.signed.TERMS - step
    let i2 ← relation.signed.ONE
    let i3 ← i2 / i1
    let term ← glaze.fixed.mul_shift i i3 relation.signed.CHANCE
    let i4 ← relation.signed.ONE
    let acc1 ← lift (core.num.I128.wrapping_sub i4 term)
    ok (cont (iter1, acc1))

/-- [glaze_lasting_samples::relation::signed::power]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.power_loop
  (iter : core.ops.range.Range Std.I128) (t : Std.I128) (acc : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, acc1) => relation.signed.power_loop.body t iter1 acc1)
    (iter, acc)

/-- [glaze_lasting_samples::relation::signed::power]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.power (f : Std.I128) : Result Std.I128 := do
  let i ← relation.signed.CHANCE - relation.signed.EXPONENT
  let i1 ← f <<< i
  let t ← glaze.fixed.mul_shift i1 relation.signed.LN2 126#u32
  let acc ← relation.signed.ONE
  relation.signed.power_loop
    { start := 0#i128, «end» := relation.signed.TERMS } t acc

/-- [glaze_lasting_samples::relation::signed::exponent]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.exponent (x : Std.I64) : Result Std.I128 := do
  let i ← lift (IScalar.cast .I128 x)
  let i1 ← i <<< 14#i32
  let t ← relation.signed.TEST
  glaze.fixed.mul_shift i1 t.per_square 64#u32

/-- [glaze_lasting_samples::relation::signed::small]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.small_loop.body
  (whole : Std.U64) (iter : core.ops.range.Range Std.I32) (out : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← whole >>> i
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← core.num.U64.wrapping_neg i2
    let i4 ← lift (UScalar.hcast .I64 i3)
    let i5 ← core.hint.black_box i4
    let take ← lift (IScalar.cast .I128 i5)
    let i6 ← lift (~~~ take)
    let i7 ← lift (out &&& i6)
    let i8 ← 1#i32 <<< i
    let i9 ← out >>> i8
    let i10 ← lift (i9 &&& take)
    let out1 ← lift (i7 ||| i10)
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::relation::signed::small]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.small_loop
  (iter : core.ops.range.Range Std.I32) (whole : Std.U64) (out : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, out1) => relation.signed.small_loop.body whole iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::signed::small]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.small (e : Std.I128) : Result Std.I128 := do
  let i ← e >>> relation.signed.EXPONENT
  let whole ← lift (IScalar.hcast .U64 i)
  let i1 ← 1#i128 <<< relation.signed.EXPONENT
  let i2 ← i1 - 1#i128
  let i3 ← lift (e &&& i2)
  let out ← relation.signed.power i3
  let out1 ←
    relation.signed.small_loop { start := 0#i32, «end» := 7#i32 } whole out
  let i4 ← whole >>> 7#i32
  let i5 ← lift (core.num.U64.wrapping_sub i4 1#u64)
  let i6 ← lift (UScalar.hcast .I64 i5)
  let i7 ← i6 >>> 63#i32
  let i8 ← core.hint.black_box i7
  let i9 ← lift (IScalar.cast .I128 i8)
  ok (out1 &&& i9)

/-- [glaze_lasting_samples::relation::signed::wide]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.wide
  (d : glaze.draw.Draw) : Result (Std.U128 × glaze.draw.Draw) := do
  let (i, d1) ← glaze.draw.Draw.u64 d
  let i1 ← lift (UScalar.cast .U128 i)
  let (i2, d2) ← glaze.draw.Draw.u64 d1
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< 64#i32
  let i5 ← lift (i1 ||| i4)
  ok (i5, d2)

/-- [glaze_lasting_samples::relation::signed::coin]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.coin_loop.body
  (whole : Std.I64) (bits : Std.U128) (iter : core.ops.range.Range Std.I32)
  (set : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done set)
  | some i =>
    let i1 ← bits >>> i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (i2 &&& 1#u64)
    let i4 ← lift (IScalar.cast .I64 i)
    let i5 ← lift (core.num.I64.wrapping_sub i4 whole)
    let i6 ← i5 >>> 63#i32
    let i7 ← core.hint.black_box i6
    let i8 ← lift (IScalar.hcast .U64 i7)
    let i9 ← lift (i3 &&& i8)
    let set1 ← lift (set ||| i9)
    ok (cont (iter1, set1))

/-- [glaze_lasting_samples::relation::signed::coin]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.coin_loop
  (iter : core.ops.range.Range Std.I32) (whole : Std.I64) (bits : Std.U128)
  (set : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, set1) => relation.signed.coin_loop.body whole bits iter1 set1)
    (iter, set)

/-- [glaze_lasting_samples::relation::signed::coin]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.coin
  (d : glaze.draw.Draw) (e : Std.I128) :
  Result (Std.U64 × glaze.draw.Draw)
  := do
  let i ← e >>> relation.signed.EXPONENT
  let whole ← lift (IScalar.cast .I64 i)
  let (bits, d1) ← relation.signed.wide d
  let set ←
    relation.signed.coin_loop { start := 0#i32, «end» := 128#i32 } whole bits
      0#u64
  let (i1, d2) ← relation.signed.wide d1
  let i2 ← 128#u32 - relation.signed.CHANCE
  let i3 ← i1 >>> i2
  let i4 ← lift (UScalar.hcast .I128 i3)
  let i5 ← 1#i128 <<< relation.signed.EXPONENT
  let i6 ← i5 - 1#i128
  let i7 ← lift (e &&& i6)
  let i8 ← relation.signed.power i7
  let i9 ← lift (core.num.I128.wrapping_sub i4 i8)
  let below ← i9 >>> 127#i32
  let i10 ← lift (IScalar.hcast .U64 below)
  let i11 ← lift (i10 &&& 1#u64)
  let i12 ← lift (~~~ set)
  let i13 ← lift (i11 &&& i12)
  ok (i13, d2)

/-- [glaze_lasting_samples::relation::signed::chances]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.chances
  (z : Slice Std.I64) (v : Slice Std.I64) : Result (Std.I128 × Std.I128) := do
  let a ← relation.signed.inner v v
  let b ← relation.signed.inner z v
  let i ← b >>> 63#i32
  let sign ← core.hint.black_box i
  let i1 ← lift (b ^^^ sign)
  let i2 ← lift (core.num.I64.wrapping_sub i1 sign)
  let twice ← i2 <<< 1#i32
  let i3 ← lift (core.num.I64.wrapping_sub twice a)
  let i4 ← relation.signed.exponent i3
  let i5 ← relation.signed.ROOM
  let e ← lift (core.num.I128.wrapping_sub i4 i5)
  let i6 ← relation.signed.exponent twice
  let i7 ← relation.signed.ROOM
  let half ← lift (core.num.I128.wrapping_add i6 i7)
  let i8 ← core.num.I128.wrapping_neg e
  let i9 ← glaze.fixed.larger i8 0#i128
  let i10 ← core.num.I128.wrapping_neg i9
  let i11 ← 1#i128 <<< relation.signed.EXPONENT
  let i12 ← -. i11
  let i13 ← glaze.fixed.larger i10 i12
  let lift1 ← core.num.I128.wrapping_neg i13
  let i14 ← glaze.fixed.larger e 0#i128
  let i15 ← half <<< 1#i32
  let i16 ← relation.signed.small i15
  let i17 ← relation.signed.ONE
  let i18 ← lift (core.num.I128.wrapping_add i17 i16)
  let i19 ← relation.signed.power lift1
  let i20 ← glaze.fixed.mul_shift i18 i19 relation.signed.CHANCE
  ok (i14, i20)

/-- [glaze_lasting_samples::relation::signed::keep]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.signed.keep_loop.body
  (z : Slice Std.I64) (iter : core.ops.range.Range Std.Usize) («over» : Std.I64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some j =>
    let t ← relation.signed.TEST
    let i ← 4#i64 * t.sigma
    let i1 ← Slice.index_usize z j
    let i2 ← lift (core.num.I64.wrapping_sub i i1)
    let t1 ← relation.signed.TEST
    let i3 ← 4#i64 * t1.sigma
    let i4 ← Slice.index_usize z j
    let i5 ← lift (core.num.I64.wrapping_add i3 i4)
    let i6 ← lift (i2 ||| i5)
    let over1 ← lift («over» ||| i6)
    ok (cont (iter1, over1))

/-- [glaze_lasting_samples::relation::signed::keep]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.signed.keep_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I64) («over» : Std.I64)
  :
  Result Std.I64
  := do
  loop
    (fun (iter1, over1) => relation.signed.keep_loop.body z iter1 over1)
    (iter, «over»)

/-- [glaze_lasting_samples::relation::signed::keep]:
    Source: 'glaze/lasting-samples/src/relation/signed.rs' -/
def _root_.glaze_lasting_samples.relation.signed.keep
  (d : glaze.draw.Draw) (z : Slice Std.I64) (v : Slice Std.I64) :
  Result (Bool × glaze.draw.Draw)
  := do
  let t ← relation.signed.TEST
  let i ← relation.signed.inner z z
  let «over» ← lift (core.num.I64.wrapping_sub t.bound i)
  let i1 := Slice.len z
  let over1 ←
    relation.signed.keep_loop { start := 0#usize, «end» := i1 } z «over»
  let (e, inverse) ← relation.signed.chances z v
  let (first, d1) ← relation.signed.coin d e
  let (i2, d2) ← relation.signed.wide d1
  let i3 ← 128#u32 - relation.signed.CHANCE
  let i4 ← i2 >>> i3
  let i5 ← lift (UScalar.hcast .I128 i4)
  let i6 ← glaze.fixed.mul_shift i5 inverse relation.signed.CHANCE
  let i7 ← relation.signed.ONE
  let i8 ← lift (core.num.I128.wrapping_sub i6 i7)
  let second ← i8 >>> 127#i32
  let i9 ← lift (IScalar.hcast .U64 second)
  let i10 ← lift (first &&& i9)
  let i11 ← over1 >>> 63#i32
  let i12 ← lift (~~~ i11)
  let i13 ← lift (IScalar.hcast .U64 i12)
  let i14 ← lift (i10 &&& i13)
  let i15 ← lift (i14 &&& 1#u64)
  let i16 ← core.hint.black_box i15
  let b ← ct.open core.core.marker.CopyBool (i16 = 1#u64)
  ok (b, d2)

end glaze_lasting_samples
