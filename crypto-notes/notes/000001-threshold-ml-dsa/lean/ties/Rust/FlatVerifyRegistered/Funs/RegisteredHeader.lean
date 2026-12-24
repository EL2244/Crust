-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.CoreSrcSliceCmp
import Rust.FlatVerifyRegistered.Funs.OraclePlainKeyed
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.Statement
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::label]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.Header.label
  (self : registered.header.Header) (index : Std.Usize) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len self.labels
  if index < i
  then
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        self.labels index
    ok (UScalar.cast .Usize i1)
  else ok index

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::apart]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.header.Header.apart_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U64 8#usize)
  (a1 : Array Std.U64 4#usize) (v : alloc.vec.Vec Std.U16)
  (indices : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (seen : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let i2 ← Slice.index_usize indices j
    let label ←
      registered.header.Header.label
        { keys := i, n := i1, «name» := a, root := a1, labels := v } i2
    let i3 := alloc.vec.Vec.len seen
    if label >= i3
    then ok (done false)
    else
      let b ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) seen
          label
      if b
      then ok (done false)
      else
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            seen label
        let seen1 := index_mut_back true
        ok (cont (iter1, seen1))

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::apart]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.header.Header.apart_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U64 8#usize) (a1 : Array Std.U64 4#usize)
  (v : alloc.vec.Vec Std.U16) (indices : Slice Std.Usize)
  (seen : alloc.vec.Vec Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, seen1) => registered.header.Header.apart_loop.body i i1 a a1 v
      indices iter1 seen1)
    (iter, seen)

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::apart]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.Header.apart
  (self : registered.header.Header) (indices : Slice Std.Usize) :
  Result Bool
  := do
  let i ← 1#usize <<< self.n
  let seen ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := Slice.len indices
  registered.header.Header.apart_loop { start := 0#usize, «end» := i1 }
    self.keys self.n self.name self.root self.labels indices seen

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::require_apart]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.Header.require_apart
  (self : registered.header.Header) (indices : Slice Std.Usize) :
  Result (core.result.Result Unit Refused)
  := do
  let b ← registered.header.Header.apart self indices
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Refused.Address)

/-- [aggregate_flat_verify_registered::registered::header::NAME_WORDS]
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.header.NAME_WORDS : Std.Usize := 8#usize

/-- [aggregate_flat_verify_registered::registered::header::HEAD]
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.header.HEAD : Result Std.Usize := do
  let i ← 1#usize + registered.header.NAME_WORDS
  i + transcript.whole.DIGEST

/-- [aggregate_flat_verify_registered::registered::header::label_in]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.label_in
  (words1 : Slice Std.U64) (n : Std.Usize) (index : Std.Usize) :
  Result Std.U16
  := do
  let i ← n * index
  let i1 ← i / 64#usize
  let i2 ← registered.header.HEAD
  let word ← i2 + i1
  let i3 ← n * index
  let bit ← i3 % 64#usize
  let i4 ← word + 1#usize
  let i5 := Slice.len words1
  let next ←
    if i4 < i5
    then do
         let i6 ← word + 1#usize
         Slice.index_usize words1 i6
    else ok 0#u64
  let i6 ← Slice.index_usize words1 word
  let i7 ← lift (UScalar.cast .U128 i6)
  let i8 ← lift (UScalar.cast .U128 next)
  let i9 ← i8 <<< 64#i32
  let i10 ← lift (i7 ||| i9)
  let i11 ← i10 >>> bit
  let i12 ← lift (UScalar.cast .U16 i11)
  let i13 ← 1#u16 <<< n
  let i14 ← i13 - 1#u16
  ok (i12 &&& i14)

/-- [aggregate_flat_verify_registered::registered::header::labels_in]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.header.labels_in_loop.body
  (words1 : Slice Std.U64) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (labels : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done labels)
  | some index =>
    let i ← registered.header.label_in words1 n index
    let labels1 ← alloc.vec.Vec.push labels i
    ok (cont (iter1, labels1))

/-- [aggregate_flat_verify_registered::registered::header::labels_in]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.header.labels_in_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  (n : Std.Usize) (labels : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, labels1) => registered.header.labels_in_loop.body words1 n
      iter1 labels1)
    (iter, labels)

/-- [aggregate_flat_verify_registered::registered::header::labels_in]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.header.labels_in
  (words1 : Slice Std.U64) (n : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  registered.header.labels_in_loop { start := 0#usize, «end» := count } words1
    n (alloc.vec.Vec.new Std.U16)

/-- [aggregate_flat_verify_registered::registered::header::bytes_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.header.bytes_of_loop.body
  (words1 : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← Slice.index_usize words1 i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [aggregate_flat_verify_registered::registered::header::bytes_of]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.header.bytes_of_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => registered.header.bytes_of_loop.body words1 iter1
      bytes1)
    (iter, bytes)

/-- [aggregate_flat_verify_registered::registered::header::bytes_of]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.bytes_of
  (words1 : Slice Std.U64) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len words1
  registered.header.bytes_of_loop { start := 0#usize, «end» := i } words1
    (alloc.vec.Vec.new Std.U8)

/-- [aggregate_flat_verify_registered::registered::header::digest]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.digest
  (words1 : Slice Std.U64) : Result (Array Std.U8 64#usize) := do
  let id := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut id)
  let a ← oracle.plain.keyed.flat_id words1
  let s1 ← lift (Array.to_slice a)
  let v ← registered.header.bytes_of s1
  let s2 := alloc.vec.Vec.deref v
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s2
  ok (to_slice_mut_back s3)

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::parse]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.Header.parse
  (id : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (core.result.Result registered.header.Header Refused)
  := do
  let i := Slice.len bytes
  if i < 8#usize
  then ok (core.result.Result.Err Refused.Header)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := 8#usize }
    let v ← statement.words s
    let first ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        0#usize
    let i1 ← lift (UScalar.cast .U32 first)
    let keys1 ← lift (UScalar.cast .Usize i1)
    let flag ← first >>> 32#i32
    let o ← registered.log_indices keys1
    match o with
    | none => ok (core.result.Result.Err Refused.Header)
    | some n =>
      let labelled ← if flag = 1#u64
                     then ok keys1
                     else ok 0#usize
      if flag > 1#u64
      then ok (core.result.Result.Err Refused.Header)
      else
        let i2 := Slice.len bytes
        let i3 ← n * labelled
        let i4 ← core.num.Usize.div_ceil i3 64#usize
        let i5 ← registered.header.HEAD
        let i6 ← i5 + i4
        let i7 ← 8#usize * i6
        if i2 != i7
        then ok (core.result.Result.Err Refused.Header)
        else
          let words1 ← statement.words bytes
          let s1 := alloc.vec.Vec.deref words1
          let a ← registered.header.digest s1
          let s2 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
          let b ←
            core.cmp.PartialEq.ne.trait_default
              (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s2 id
          if b
          then ok (core.result.Result.Err Refused.Header)
          else
            let «name» := Array.repeat 8#usize 0#u64
            let root := Array.repeat 4#usize 0#u64
            let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
            let i8 ← 1#usize + registered.header.NAME_WORDS
            let s4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                Std.U64) words1 { start := 1#usize, «end» := i8 }
            let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s3 s4
            let (s6, to_slice_mut_back1) ← lift (Array.to_slice_mut root)
            let i9 ← 1#usize + registered.header.NAME_WORDS
            let i10 ← registered.header.HEAD
            let s7 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                Std.U64) words1 { start := i9, «end» := i10 }
            let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s6 s7
            let name1 := to_slice_mut_back s5
            let root1 := to_slice_mut_back1 s8
            let s9 := alloc.vec.Vec.deref words1
            let v1 ← registered.header.labels_in s9 n labelled
            ok (core.result.Result.Ok
              { keys := keys1, n, «name» := name1, root := root1, labels := v1
              })

/-- [aggregate_flat_verify_registered::registered::header::packed]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.header.packed_loop.body
  (labels : Slice Std.U16) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words1)
  | some index =>
    let «at» ← n * index
    let i ← Slice.index_usize labels index
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← «at» % 64#usize
    let wide ← i1 <<< i2
    let i3 ← lift (UScalar.cast .U64 wide)
    let i4 ← «at» / 64#usize
    let (i5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        words1 i4
    let i6 ← lift (i5 ||| i3)
    let i7 ← wide >>> 64#i32
    let i8 ← lift (UScalar.cast .U64 i7)
    let words2 := index_mut_back i6
    let i9 ← «at» / 64#usize
    let i10 ← i9 + 1#usize
    let (i11, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        words2 i10
    let i12 ← lift (i11 ||| i8)
    let words3 := index_mut_back1 i12
    ok (cont (iter1, words3))

/-- [aggregate_flat_verify_registered::registered::header::packed]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.header.packed_loop
  (iter : core.ops.range.Range Std.Usize) (labels : Slice Std.U16)
  (n : Std.Usize) (words1 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words2) => registered.header.packed_loop.body labels n iter1
      words2)
    (iter, words1)

/-- [aggregate_flat_verify_registered::registered::header::packed]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.packed
  (labels : Slice Std.U16) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len labels
  let i1 ← n * i
  let i2 ← core.num.Usize.div_ceil i1 64#usize
  let i3 ← i2 + 1#usize
  let words1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let i4 := Slice.len labels
  registered.header.packed_loop { start := 0#usize, «end» := i4 } labels n
    words1

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::words]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.Header.words
  (self : registered.header.Header) : Result (alloc.vec.Vec Std.U64) := do
  let b ← alloc.vec.Vec.is_empty Global self.labels
  let flag ← if b
             then ok 0#u64
             else 1#u64 <<< 32#i32
  let s := alloc.vec.Vec.deref self.labels
  let labels ← registered.header.packed s self.n
  let i ← lift (UScalar.cast .U64 self.keys)
  let i1 ← lift (i ||| flag)
  let words1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i1
  let s1 ← lift (Array.to_slice self.name)
  let words2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 words1 s1
  let s2 ← lift (Array.to_slice self.root)
  let words3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 words2 s2
  let i2 := alloc.vec.Vec.len labels
  let i3 ← i2 - 1#usize
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)
      labels { «end» := i3 }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 words3 s3

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::id]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.Header.id
  (self : registered.header.Header) : Result (Array Std.U8 64#usize) := do
  let v ← registered.header.Header.words self
  let s := alloc.vec.Vec.deref v
  registered.header.digest s

/-- [aggregate_flat_verify_registered::registered::header::least]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.header.least_loop.body
  (addresses : Slice Std.U64) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done index)
  | some j =>
    let i ← Slice.index_usize addresses j
    let i1 ← Slice.index_usize addresses index
    if i = i1
    then ok (done j)
    else ok (cont iter1)

/-- [aggregate_flat_verify_registered::registered::header::least]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.header.least_loop
  (iter : core.ops.range.Range Std.Usize) (addresses : Slice Std.U64)
  (index : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun iter1 => registered.header.least_loop.body addresses index iter1)
    iter

/-- [aggregate_flat_verify_registered::registered::header::least]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.header.least
  (addresses : Slice Std.U64) (index : Std.Usize) : Result Std.Usize := do
  registered.header.least_loop { start := 0#usize, «end» := index } addresses
    index

/-- [aggregate_flat_verify_registered::registered::header::labels_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.header.labels_of_loop.body
  (addresses : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (labels : alloc.vec.Vec Std.U16) (own : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × Bool) ((alloc.vec.Vec Std.U16) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (labels, own))
  | some index =>
    let label ← registered.header.least addresses index
    let i ← lift (UScalar.cast .U16 label)
    let labels1 ← alloc.vec.Vec.push labels i
    ok (cont (iter1, labels1, own && (label = index)))

/-- [aggregate_flat_verify_registered::registered::header::labels_of]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.header.labels_of_loop
  (iter : core.ops.range.Range Std.Usize) (addresses : Slice Std.U64)
  (labels : alloc.vec.Vec Std.U16) (own : Bool) :
  Result ((alloc.vec.Vec Std.U16) × Bool)
  := do
  loop
    (fun (iter1, labels1, own1) => registered.header.labels_of_loop.body
      addresses iter1 labels1 own1)
    (iter, labels, own)

/-- [aggregate_flat_verify_registered::registered::header::labels_of]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.labels_of
  (addresses : Slice Std.U64) : Result ((alloc.vec.Vec Std.U16) × Bool) := do
  let i := Slice.len addresses
  registered.header.labels_of_loop { start := 0#usize, «end» := i } addresses
    (alloc.vec.Vec.new Std.U16) true

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::new]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.Header.new
  (addresses : Slice Std.U64) (n : Std.Usize) («name» : Array Std.U64 8#usize)
  (root : Array Std.U64 4#usize) :
  Result registered.header.Header
  := do
  let (labels, own) ← registered.header.labels_of addresses
  let i := Slice.len addresses
  if own
  then ok { keys := i, n, «name», root, labels := (alloc.vec.Vec.new Std.U16) }
  else ok { keys := i, n, «name», root, labels }

/-- [aggregate_flat_verify_registered::registered::header::{aggregate_flat_verify_registered::registered::header::Header}::bytes]:
    Source: 'aggregate/flat-verify/src/registered/header.rs' -/
def _root_.aggregate_flat_verify_registered.registered.header.Header.bytes
  (self : registered.header.Header) : Result (alloc.vec.Vec Std.U8) := do
  let v ← registered.header.Header.words self
  let s := alloc.vec.Vec.deref v
  registered.header.bytes_of s

end aggregate_flat_verify_registered
