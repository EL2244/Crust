-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStore.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

/-- [nunatak::store::VERSION]
    Source: 'nunatak/src/store.rs' -/
@[global_simps, irreducible] def _root_.nunatak.store.VERSION : Std.U8 := 1#u8

/-- [nunatak::store::HELD]
    Source: 'nunatak/src/store.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.store.HELD : Result Std.Usize := do
  let i ← keygen.S1_LEN
  let i1 ← keygen.S2_LEN
  let i2 ← i + i1
  let i3 ← 3#usize * i2
  64#usize + i3

/-- [nunatak::store::PIECES]
    Source: 'nunatak/src/store.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.store.PIECES : Result Std.Usize := do
  let i ← 2#usize + params.PK_LEN
  let i1 ← keygen.S2_LEN
  let i2 ← 3#usize * i1
  let i3 ← i + i2
  i3 + keygen.SEAL

/-- [nunatak::store::BODY]
    Source: 'nunatak/src/store.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.store.BODY : Result Std.Usize := do
  let i ← store.HELD
  let i1 ← 2#usize * i
  let i2 ← store.PIECES
  i2 + i1

/-- [nunatak::store::STORED_LEN]
    Source: 'nunatak/src/store.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.store.STORED_LEN : Result Std.Usize := do let i ← store.BODY
                                                             i + 32#usize

/-- [nunatak::store::digest]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.digest (body : Slice Std.U8) : Result (Array Std.U8 32#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 115#u8,
        116#u8, 111#u8, 114#u8, 101#u8, 100#u8, 45#u8, 115#u8, 104#u8, 97#u8,
        114#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x body
  mldsa.keccak.Xof.digest32 x1

/-- [nunatak::store::other]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.other (party1 : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  if k < party1
  then ok k
  else k + 1#usize

/-- [nunatak::store::put_values]: loop body 0:
    Source: 'nunatak/src/store.rs' -/
@[rust_loop_body]
def _root_.nunatak.store.put_values_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (above : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U32) (Std.U32 × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, out))
  | some i =>
    let i1 ← mldsa.ring.Q - 1#u32
    let i2 ← Slice.index_usize values i
    let i3 ← lift (core.num.U32.wrapping_sub i1 i2)
    let i4 ← Slice.index_usize values i
    let i5 ← lift (i3 ||| i4)
    let above1 ← lift (above ||| i5)
    let i6 ← Slice.index_usize values i
    let i7 ← lift (UScalar.cast .U8 i6)
    let out1 ← alloc.vec.Vec.push out i7
    let i8 ← Slice.index_usize values i
    let i9 ← i8 >>> 8#i32
    let i10 ← lift (UScalar.cast .U8 i9)
    let out2 ← alloc.vec.Vec.push out1 i10
    let i11 ← Slice.index_usize values i
    let i12 ← i11 >>> 16#i32
    let i13 ← lift (UScalar.cast .U8 i12)
    let out3 ← alloc.vec.Vec.push out2 i13
    ok (cont (iter1, out3, above1))

/-- [nunatak::store::put_values]: loop 0:
    Source: 'nunatak/src/store.rs' -/
@[rust_loop]
def _root_.nunatak.store.put_values_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) (above : Std.U32) :
  Result (Std.U32 × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, above1) => store.put_values_loop.body values iter1 out1
      above1)
    (iter, out, above)

/-- [nunatak::store::put_values]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.put_values
  (values : Slice Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (Std.U32 × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len values
  store.put_values_loop { start := 0#usize, «end» := i } values out 0#u32

/-- [nunatak::store::get_values]: loop body 0:
    Source: 'nunatak/src/store.rs' -/
@[rust_loop_body]
def _root_.nunatak.store.get_values_loop.body
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (above : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) (Std.U32 × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, out))
  | some i =>
    let i1 ← 3#usize * i
    let «from» ← «at» + i1
    let i2 ← Slice.index_usize bytes «from»
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← «from» + 1#usize
    let i5 ← Slice.index_usize bytes i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 <<< 8#i32
    let i8 ← lift (i3 ||| i7)
    let i9 ← «from» + 2#usize
    let i10 ← Slice.index_usize bytes i9
    let i11 ← lift (UScalar.cast .U32 i10)
    let i12 ← i11 <<< 16#i32
    let value ← lift (i8 ||| i12)
    let i13 ← mldsa.ring.Q - 1#u32
    let i14 ← lift (core.num.U32.wrapping_sub i13 value)
    let above1 ← lift (above ||| i14)
    let out1 ← alloc.vec.Vec.push out value
    ok (cont (iter1, out1, above1))

/-- [nunatak::store::get_values]: loop 0:
    Source: 'nunatak/src/store.rs' -/
@[rust_loop]
def _root_.nunatak.store.get_values_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec Std.U32) (above : Std.U32) :
  Result (Std.U32 × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1, above1) => store.get_values_loop.body bytes «at» iter1
      out1 above1)
    (iter, out, above)

/-- [nunatak::store::get_values]:
    Source: 'nunatak/src/store.rs' -/
@[reducible]
def _root_.nunatak.store.get_values
  (bytes : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (Std.U32 × (alloc.vec.Vec Std.U32))
  := do
  store.get_values_loop { start := 0#usize, «end» := count } bytes «at» out
    0#u32

/-- [nunatak::store::sized]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.sized (share : keygen.Share) : Result Bool := do
  if share.party > 2#usize
  then ok false
  else
    let i := alloc.vec.Vec.len share.pk
    if i != params.PK_LEN
    then ok false
    else
      let i1 := alloc.vec.Vec.len share.t0
      let i2 ← keygen.S2_LEN
      if i1 != i2
      then ok false
      else
        let a ← store.other share.party 0#usize
        let b ← store.other share.party 1#usize
        let v ← Array.index_usize share.s1 a
        let i3 := alloc.vec.Vec.len v
        let i4 ← keygen.S1_LEN
        if i3 = i4
        then
          let v1 ← Array.index_usize share.s1 b
          let i5 := alloc.vec.Vec.len v1
          let i6 ← keygen.S1_LEN
          if i5 = i6
          then
            let v2 ← Array.index_usize share.s2 a
            let i7 := alloc.vec.Vec.len v2
            let i8 ← keygen.S2_LEN
            if i7 = i8
            then
              let v3 ← Array.index_usize share.s2 b
              let i9 := alloc.vec.Vec.len v3
              let i10 ← keygen.S2_LEN
              ok (i9 = i10)
            else ok false
          else ok false
        else ok false

/-- [nunatak::store::put_held]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.put_held
  (share : keygen.Share) (j : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (Std.U32 × (alloc.vec.Vec Std.U8))
  := do
  let a ← Array.index_usize share.keys j
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a1 ← Array.index_usize share.salts j
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let v ← Array.index_usize share.s1 j
  let s2 := alloc.vec.Vec.deref v
  let (first, out3) ← store.put_values s2 out2
  let v1 ← Array.index_usize share.s2 j
  let s3 := alloc.vec.Vec.deref v1
  let (i, out4) ← store.put_values s3 out3
  let i1 ← lift (first ||| i)
  ok (i1, out4)

/-- [nunatak::store::get_held]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.get_held
  (bytes : Slice Std.U8) («at» : Std.Usize) (j : Std.Usize)
  (share : keygen.Share) :
  Result (Std.U32 × keygen.Share)
  := do
  let (a, index_mut_back) ← Array.index_mut_usize share.keys j
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let i ← «at» + 32#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let (a1, index_mut_back1) ← Array.index_mut_usize share.salts j
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
  let i1 ← «at» + 32#usize
  let i2 ← «at» + 64#usize
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := i1, «end» := i2 }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let i3 ← keygen.S1_LEN
  let v := alloc.vec.Vec.with_capacity Std.U32 i3
  massert (j < 3#usize)
  let (v1, index_mut_back2) ← Array.index_mut_usize share.s1 j
  let a2 := index_mut_back2 v1
  let a3 ← Array.update a2 j v
  let i4 ← keygen.S2_LEN
  let v2 := alloc.vec.Vec.with_capacity Std.U32 i4
  massert (j < 3#usize)
  let (v3, index_mut_back3) ← Array.index_mut_usize share.s2 j
  let a4 := index_mut_back3 v3
  let a5 ← Array.update a4 j v2
  let i5 ← «at» + 64#usize
  let (v4, index_mut_back4) ← Array.index_mut_usize a3 j
  let i6 ← keygen.S1_LEN
  let (first, v5) ← store.get_values bytes i5 i6 v4
  let i7 ← «at» + 64#usize
  let i8 ← keygen.S1_LEN
  let i9 ← 3#usize * i8
  let i10 ← i7 + i9
  let (v6, index_mut_back5) ← Array.index_mut_usize a5 j
  let i11 ← keygen.S2_LEN
  let (i12, v7) ← store.get_values bytes i10 i11 v6
  let i13 ← lift (first ||| i12)
  let a6 := to_slice_mut_back s2
  let a7 := index_mut_back a6
  let a8 := index_mut_back4 v5
  let a9 := index_mut_back5 v7
  let a10 := to_slice_mut_back1 s5
  let a11 := index_mut_back1 a10
  ok (i13, { share with keys := a7, s1 := a8, s2 := a9, salts := a11 })

/-- [nunatak::store::closed]: loop body 0:
    Source: 'nunatak/src/store.rs' -/
@[rust_loop_body]
def _root_.nunatak.store.closed_loop.body
  (bytes : Slice Std.U8) (due : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (differs : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differs)
  | some i =>
    let i1 ← Array.index_usize due i
    let i2 ← store.BODY
    let i3 ← i2 + i
    let i4 ← Slice.index_usize bytes i3
    let i5 ← lift (i1 ^^^ i4)
    let differs1 ← lift (differs ||| i5)
    ok (cont (iter1, differs1))

/-- [nunatak::store::closed]: loop 0:
    Source: 'nunatak/src/store.rs' -/
@[rust_loop]
def _root_.nunatak.store.closed_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (due : Array Std.U8 32#usize) (differs : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differs1) => store.closed_loop.body bytes due iter1 differs1)
    (iter, differs)

/-- [nunatak::store::closed]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.closed (bytes : Slice Std.U8) : Result Bool := do
  let i ← store.BODY
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := i }
  let due ← store.digest s
  let differs ←
    store.closed_loop { start := 0#usize, «end» := 32#usize } bytes due 0#u8
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) due
  ct.open core.core.marker.CopyBool (differs = 0#u8)

/-- [nunatak::store::{nunatak::store::Loaded}::share]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Loaded.share (self : store.Loaded) : Result keygen.Share := do
  ok self

/-- [nunatak::store::{nunatak::keygen::Share}::encode]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.encode
  (self : keygen.Share) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let b ← store.sized self
  if b
  then
    let i ← store.STORED_LEN
    let v := alloc.vec.Vec.with_capacity Std.U8 i
    let out ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v2 ← alloc.vec.Vec.push v1 store.VERSION
    let out1 := deref_mut_back v2
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let i1 ← lift (UScalar.cast .U8 self.party)
    let v4 ← alloc.vec.Vec.push v3 i1
    let out2 := deref_mut_back1 v4
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out2
    let s := alloc.vec.Vec.deref self.pk
    let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v5 s
    let s1 := alloc.vec.Vec.deref self.t0
    let out3 := deref_mut_back2 v6
    let (v7, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out3
    let (above, v8) ← store.put_values s1 v7
    let out4 := deref_mut_back3 v8
    let (v9, deref_mut_back4) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out4
    let s2 ← lift (Array.to_slice self.seal)
    let v10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v9 s2
    let i2 ← store.other self.party 0#usize
    let out5 := deref_mut_back4 v10
    let (v11, deref_mut_back5) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out5
    let (i3, v12) ← store.put_held self i2 v11
    let above1 ← lift (above ||| i3)
    let i4 ← store.other self.party 1#usize
    let out6 := deref_mut_back5 v12
    let (v13, deref_mut_back6) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out6
    let (i5, v14) ← store.put_held self i4 v13
    let above2 ← lift (above1 ||| i5)
    let i6 ← above2 >>> 31#i32
    let i7 ← ct.open core.marker.CopyU32 i6
    if i7 != 0#u32
    then ok none
    else
      let out7 := deref_mut_back6 v14
      let v15 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out7
      let s3 := alloc.vec.Vec.deref v15
      let close ← store.digest s3
      let (v16, deref_mut_back7) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out7
      let s4 ← lift (Array.to_slice close)
      let v17 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v16 s4
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) close
      let out8 := deref_mut_back7 v17
      ok (some out8)
  else ok none

/-- [nunatak::store::{nunatak::keygen::Share}::decode]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.decode
  (bytes : Slice Std.U8) : Result (Option store.Loaded) := do
  let i := Slice.len bytes
  let i1 ← store.STORED_LEN
  if i != i1
  then ok none
  else
    let b ← store.closed bytes
    if b
    then
      let i2 ← Slice.index_usize bytes 0#usize
      let version ← ct.open core.marker.CopyU8 i2
      let i3 ← Slice.index_usize bytes 1#usize
      let i4 ← ct.open core.marker.CopyU8 i3
      let party1 ← lift (UScalar.cast .Usize i4)
      if version != store.VERSION
      then ok none
      else
        if party1 > 2#usize
        then ok none
        else
          let a := Array.repeat 32#usize 0#u8
          let a1 := Array.repeat 3#usize a
          let i5 ← 2#usize + params.PK_LEN
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
              { start := 2#usize, «end» := i5 }
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
          let i6 ← keygen.S2_LEN
          let v1 := alloc.vec.Vec.with_capacity Std.U32 i6
          let a2 := Array.repeat 32#usize 0#u8
          let a3 := Array.repeat 3#usize a2
          let a4 := Array.repeat 64#usize 0#u8
          let i7 ← 2#usize + params.PK_LEN
          let i8 ← keygen.S2_LEN
          let (above, v2) ← store.get_values bytes i7 i8 v1
          let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a4)
          let i9 ← store.PIECES
          let i10 ← i9 - keygen.SEAL
          let i11 ← store.PIECES
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
              { start := i10, «end» := i11 }
          let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
          let i12 ← store.other party1 0#usize
          let a5 := to_slice_mut_back s3
          let i13 ← store.PIECES
          let (i14, share) ←
            store.get_held bytes i13 i12
              {
                party := party1,
                keys := a1,
                s1 :=
                  (Array.make 3#usize [
                    alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32,
                    alloc.vec.Vec.new Std.U32
                    ]),
                s2 :=
                  (Array.make 3#usize [
                    alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32,
                    alloc.vec.Vec.new Std.U32
                    ]),
                pk := v,
                t0 := v2,
                salts := a3,
                «seal» := a5
              }
          let above1 ← lift (above ||| i14)
          let i15 ← store.PIECES
          let i16 ← store.HELD
          let i17 ← i15 + i16
          let i18 ← store.other party1 1#usize
          let (i19, share1) ← store.get_held bytes i17 i18 share
          let above2 ← lift (above1 ||| i19)
          let i20 ← above2 >>> 31#i32
          let i21 ← ct.open core.marker.CopyU32 i20
          if i21 != 0#u32
          then ok none
          else ok (some share1)
    else ok none

/-- [nunatak::store::{nunatak::keygen::Share}::party]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.party (self : keygen.Share) : Result Std.Usize := do
  ok self.party

/-- [nunatak::store::{nunatak::keygen::Share}::keys]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.keys
  (self : keygen.Share) : Result (Array (Array Std.U8 32#usize) 3#usize) := do
  ok self.keys

/-- [nunatak::store::{nunatak::keygen::Share}::s1]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.s1
  (self : keygen.Share) : Result (Array (alloc.vec.Vec Std.U32) 3#usize) := do
  ok self.s1

/-- [nunatak::store::{nunatak::keygen::Share}::s2]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.s2
  (self : keygen.Share) : Result (Array (alloc.vec.Vec Std.U32) 3#usize) := do
  ok self.s2

/-- [nunatak::store::{nunatak::keygen::Share}::pk]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.pk (self : keygen.Share) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [nunatak::store::{nunatak::keygen::Share}::t0]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.t0 (self : keygen.Share) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.t0)

/-- [nunatak::store::{nunatak::keygen::Share}::salts]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.salts
  (self : keygen.Share) : Result (Array (Array Std.U8 32#usize) 3#usize) := do
  ok self.salts

/-- [nunatak::store::{nunatak::keygen::Share}::seal]:
    Source: 'nunatak/src/store.rs' -/
def _root_.nunatak.store.Share.seal
  (self : keygen.Share) : Result (Array Std.U8 64#usize) := do
  ok self.seal

end nunatak
