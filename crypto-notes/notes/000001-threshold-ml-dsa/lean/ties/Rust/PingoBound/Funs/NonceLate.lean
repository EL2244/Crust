-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::nonce::late::VALUES]
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[global_simps, irreducible]
def _root_.pingo.nonce.late.VALUES : Result Std.Usize := do let i ← params.K
                                                            256#usize * i

/-- [pingo::nonce::late::refill]: loop body 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.refill_loop0_loop0.body
  (left : Std.Usize)
  (block : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : Array (Array Std.U8 138#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    138#usize) 4#usize)) (Array (Array Std.U8 138#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some w =>
    let (a, index_mut_back) ← Array.index_mut_usize bytes l
    let i ← 8#usize * w
    let i1 ← left + i
    let i2 ← 8#usize * w
    let i3 ← left + i2
    let i4 ← i3 + 8#usize
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i1, «end» := i4 }
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        block
    let a2 ← Array.index_usize a1 w
    let i5 ← Array.index_usize a2 l
    let a3 ← lift (core.num.U64.to_le_bytes i5)
    let s1 ← lift (Array.to_slice a3)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a4 := index_mut_back1 s2
    let a5 := index_mut_back a4
    ok (cont (iter1, a5))

/-- [pingo::nonce::late::refill]: loop 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.refill_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (bytes : Array (Array Std.U8 138#usize) 4#usize) (left : Std.Usize)
  (block : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  (l : Std.Usize) :
  Result (Array (Array Std.U8 138#usize) 4#usize)
  := do
  loop
    (fun (iter1, bytes1) => nonce.late.refill_loop0_loop0.body left block l
      iter1 bytes1)
    (iter, bytes)

/-- [pingo::nonce::late::refill]: loop body 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.refill_loop0.body
  (left : Std.Usize)
  (block : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  (iter : core.ops.range.Range Std.Usize)
  (bytes : Array (Array Std.U8 138#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    138#usize) 4#usize)) (Array (Array Std.U8 138#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some l =>
    let bytes1 ←
      nonce.late.refill_loop0_loop0 { start := 0#usize, «end» := stream.WORDS }
        bytes left block l
    ok (cont (iter1, bytes1))

/-- [pingo::nonce::late::refill]: loop 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.refill_loop0
  (iter : core.ops.range.Range Std.Usize)
  (bytes : Array (Array Std.U8 138#usize) 4#usize) (left : Std.Usize)
  (block : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize)) :
  Result (Array (Array Std.U8 138#usize) 4#usize)
  := do
  loop
    (fun (iter1, bytes1) => nonce.late.refill_loop0.body left block iter1
      bytes1)
    (iter, bytes)

/-- [pingo::nonce::late::refill]:
    Source: 'glaze/shared/src/nonce/late.rs' -/
def _root_.pingo.nonce.late.refill
  (four : stream.Four) (bytes : Array (Array Std.U8 138#usize) 4#usize)
  (left : Std.Usize) :
  Result (stream.Four × (Array (Array Std.U8 138#usize) 4#usize))
  := do
  let (a, four1) ← stream.Four.next four
  let block ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 17#usize
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) a
  let bytes1 ←
    nonce.late.refill_loop0 { start := 0#usize, «end» := stream.LANES } bytes
      left block
  ok (four1, bytes1)

/-- [pingo::nonce::late::tries]: loop body 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.tries_loop0.body
  (bytes : Array Std.U8 138#usize) (up : Bool)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (out : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Slice
    (Array Std.U32 256#usize))) (Std.Usize × (Slice (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (count, out))
  | some «at» =>
    let i ← 3#usize * «at»
    let i1 ← Array.index_usize bytes i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← 3#usize * «at»
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize bytes i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 <<< 8#i32
    let i8 ← lift (i2 ||| i7)
    let i9 ← 3#usize * «at»
    let i10 ← i9 + 2#usize
    let i11 ← Array.index_usize bytes i10
    let i12 ← lift (UScalar.cast .U32 i11)
    let i13 ← lift (i12 &&& 127#u32)
    let i14 ← i13 <<< 16#i32
    let x ← lift (i8 ||| i14)
    let i15 ← nonce.late.VALUES
    if count < i15
    then
      let b ← ct.open core.core.marker.CopyBool (x < mldsa.ring.Q)
      if b
      then
        let i16 ← count / 256#usize
        let i17 ← count % 256#usize
        let a ← Slice.index_usize out i16
        let y ← Array.index_usize a i17
        let i18 ← if up
                  then mldsa.ring.add y x
                  else mldsa.ring.sub y x
        let i19 ← count / 256#usize
        let i20 ← count % 256#usize
        let (a1, index_mut_back) ← Slice.index_mut_usize out i19
        let a2 ← Array.update a1 i20 i18
        let count1 ← count + 1#usize
        let s := index_mut_back a2
        ok (cont (iter1, count1, s))
      else ok (cont (iter1, count, out))
    else ok (cont (iter1, count, out))

/-- [pingo::nonce::late::tries]: loop 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.tries_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 138#usize)
  (up : Bool) (count : Std.Usize) (out : Slice (Array Std.U32 256#usize)) :
  Result (Std.Usize × (Slice (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, count1, out1) => nonce.late.tries_loop0.body bytes up iter1
      count1 out1)
    (iter, count, out)

/-- [pingo::nonce::late::tries]: loop body 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.tries_loop1.body
  («end» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : Array Std.U8 138#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    138#usize)) (Array Std.U8 138#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← «end» % 3#usize
    let i2 ← «end» - i1
    let i3 ← i2 + i
    let i4 ← Array.index_usize bytes i3
    let a ← Array.update bytes i i4
    ok (cont (iter1, a))

/-- [pingo::nonce::late::tries]: loop 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.tries_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 138#usize)
  («end» : Std.Usize) :
  Result (Array Std.U8 138#usize)
  := do
  loop
    (fun (iter1, bytes1) => nonce.late.tries_loop1.body «end» iter1 bytes1)
    (iter, bytes)

/-- [pingo::nonce::late::tries]:
    Source: 'glaze/shared/src/nonce/late.rs' -/
def _root_.pingo.nonce.late.tries
  (bytes : Array Std.U8 138#usize) («end» : Std.Usize) (up : Bool)
  (count : Std.Usize) (out : Slice (Array Std.U32 256#usize)) :
  Result (Std.Usize × (Array Std.U8 138#usize) × (Slice (Array Std.U32
    256#usize)))
  := do
  let i ← «end» / 3#usize
  let (count1, out1) ←
    nonce.late.tries_loop0 { start := 0#usize, «end» := i } bytes up count out
  let i1 ← «end» % 3#usize
  let bytes1 ←
    nonce.late.tries_loop1 { start := 0#usize, «end» := i1 } bytes «end»
  ok (count1, bytes1, out1)

/-- [pingo::nonce::late::add]: loop body 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.add_loop0_loop0.body
  (up : Slice Bool) («end» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.U32 256#usize))
  (bytes : zeroize.Zeroizing (Array (Array Std.U8 138#usize) 4#usize))
  (count : Array Std.Usize 4#usize) (least : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × (zeroize.Zeroizing (Array (Array Std.U8 138#usize) 4#usize))
    × (Array Std.Usize 4#usize) × Std.Usize) ((Slice (Array Std.U32 256#usize))
    × (zeroize.Zeroizing (Array (Array Std.U8 138#usize) 4#usize)) × (Array
    Std.Usize 4#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, bytes, count, least))
  | some l =>
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
        138#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        bytes
    let (a1, index_mut_back) ← Array.index_mut_usize a l
    let b ← Slice.index_usize up l
    let i ← Array.index_usize count l
    let (i1, a2, out1) ← nonce.late.tries a1 «end» b i out
    let count1 ← Array.update count l i1
    let i2 ← Array.index_usize count1 l
    let least1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize least i2
    let a3 := index_mut_back a2
    let z := deref_mut_back a3
    ok (cont (iter1, out1, z, count1, least1))

/-- [pingo::nonce::late::add]: loop 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (up : Slice Bool)
  (out : Slice (Array Std.U32 256#usize))
  (bytes : zeroize.Zeroizing (Array (Array Std.U8 138#usize) 4#usize))
  (count : Array Std.Usize 4#usize) (least : Std.Usize) («end» : Std.Usize) :
  Result ((Slice (Array Std.U32 256#usize)) × (zeroize.Zeroizing (Array (Array
    Std.U8 138#usize) 4#usize)) × (Array Std.Usize 4#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, bytes1, count1, least1) =>
      nonce.late.add_loop0_loop0.body up «end» iter1 out1 bytes1 count1 least1)
    (iter, out, bytes, count, least)

/-- [pingo::nonce::late::add]: loop body 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.add_loop0.body
  (up : Slice Bool) (four : stream.Four)
  (out : Slice (Array Std.U32 256#usize))
  (bytes : zeroize.Zeroizing (Array (Array Std.U8 138#usize) 4#usize))
  (count : Array Std.Usize 4#usize) (left : Std.Usize) (least : Std.Usize) :
  Result (ControlFlow (stream.Four × (Slice (Array Std.U32 256#usize)) ×
    (zeroize.Zeroizing (Array (Array Std.U8 138#usize) 4#usize)) × (Array
    Std.Usize 4#usize) × Std.Usize × Std.Usize) (Slice (Array Std.U32
    256#usize)))
  := do
  let i ← nonce.late.VALUES
  if least < i
  then
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
        138#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        bytes
    let (four1, a1) ← nonce.late.refill four a left
    let i1 ← 8#usize * stream.WORDS
    let «end» ← left + i1
    let least1 ← nonce.late.VALUES
    let i2 := Slice.len up
    let bytes1 := deref_mut_back a1
    let (out1, bytes2, count1, least2) ←
      nonce.late.add_loop0_loop0 { start := 0#usize, «end» := i2 } up out
        bytes1 count least1 «end»
    let left1 ← «end» % 3#usize
    ok (cont (four1, out1, bytes2, count1, left1, least2))
  else ok (done out)

/-- [pingo::nonce::late::add]: loop 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.add_loop0
  (four : stream.Four) (up : Slice Bool)
  (out : Slice (Array Std.U32 256#usize))
  (bytes : zeroize.Zeroizing (Array (Array Std.U8 138#usize) 4#usize))
  (count : Array Std.Usize 4#usize) (left : Std.Usize) (least : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (four1, out1, bytes1, count1, left1, least1) =>
      nonce.late.add_loop0.body up four1 out1 bytes1 count1 left1 least1)
    (four, out, bytes, count, left, least)

/-- [pingo::nonce::late::add]:
    Source: 'glaze/shared/src/nonce/late.rs' -/
def _root_.pingo.nonce.late.add
  (four : stream.Four) (up : Slice Bool)
  (out : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 138#usize 0#u8
  let a1 := Array.repeat 4#usize a
  let bytes ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (Array.Insts.ZeroizeZeroize 138#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) a1
  let count := Array.repeat 4#usize 0#usize
  nonce.late.add_loop0 four up out bytes count 0#usize 0#usize

/-- [pingo::nonce::late::toward]:
    Source: 'glaze/shared/src/nonce/late.rs' -/
def _root_.pingo.nonce.late.toward
  (key1 : key.Key) (label : stream.Label) («at» : Array Std.Usize 4#usize)
  (input : Slice Std.U8) :
  Result stream.Four
  := do
  let i ← Array.index_usize «at» 0#usize
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) key1.pairs i
  let i1 ← Array.index_usize «at» 1#usize
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) key1.pairs i1
  let i2 ← Array.index_usize «at» 2#usize
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) key1.pairs i2
  let i3 ← Array.index_usize «at» 3#usize
  let a3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) key1.pairs i3
  let i4 ← Array.index_usize «at» 0#usize
  let i5 ← key.Key.pair key1 i4
  let i6 ← Array.index_usize «at» 1#usize
  let i7 ← key.Key.pair key1 i6
  let i8 ← Array.index_usize «at» 2#usize
  let i9 ← key.Key.pair key1 i8
  let i10 ← Array.index_usize «at» 3#usize
  let i11 ← key.Key.pair key1 i10
  stream.Four.new label (Array.make 4#usize [ a, a1, a2, a3 ])
    (Array.make 4#usize [ i5, i7, i9, i11 ]) input

/-- [pingo::nonce::late::veil]: loop body 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.veil_loop0.body
  (key1 : key.Key) (actives : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (others : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (key.Key × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (key1, others))
  | some a =>
    let i ← Slice.index_usize actives a
    if i != key1.place
    then
      let i1 ← Slice.index_usize actives a
      let others1 ← alloc.vec.Vec.push others i1
      ok (cont (iter1, others1))
    else ok (cont (iter1, others))

/-- [pingo::nonce::late::veil]: loop 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.veil_loop0
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key)
  (actives : Slice Std.Usize) (others : alloc.vec.Vec Std.Usize) :
  Result (key.Key × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, others1) => nonce.late.veil_loop0.body key1 actives iter1
      others1)
    (iter, others)

/-- [pingo::nonce::late::veil]: loop body 2:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.veil_loop1_loop0.body
  (key1 : key.Key) (others : alloc.vec.Vec Std.Usize) («from» : Std.Usize)
  (used : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («at» : Array Std.Usize 4#usize) (up : Array Bool 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize) × (Array Bool 4#usize)) (key.Key × (Array Std.Usize 4#usize) ×
    (Array Bool 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (key1, «at», up))
  | some l =>
    let i ← used - 1#usize
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize l i
    let i2 ← «from» + i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others i2
    let at1 ← Array.update «at» l i3
    let i4 ← Array.index_usize at1 l
    let a ← Array.update up l (i4 > key1.place)
    ok (cont (iter1, at1, a))

/-- [pingo::nonce::late::veil]: loop 2:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.veil_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (key1 : key.Key)
  (others : alloc.vec.Vec Std.Usize) («from» : Std.Usize) (used : Std.Usize)
  («at» : Array Std.Usize 4#usize) (up : Array Bool 4#usize) :
  Result (key.Key × (Array Std.Usize 4#usize) × (Array Bool 4#usize))
  := do
  loop
    (fun (iter1, at1, up1) => nonce.late.veil_loop1_loop0.body key1 others
      «from» used iter1 at1 up1)
    (iter, «at», up)

/-- [pingo::nonce::late::veil]: loop body 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.veil_loop1.body
  (label : stream.Label) (input : Slice Std.U8)
  (others : alloc.vec.Vec Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (key1 : key.Key)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × key.Key × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))) (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some «from» =>
    let i := alloc.vec.Vec.len others
    let i1 ← i - «from»
    let used ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize stream.LANES i1
    let «at» := Array.repeat 4#usize 0#usize
    let up := Array.repeat 4#usize false
    let (key2, at1, up1) ←
      nonce.late.veil_loop1_loop0 { start := 0#usize, «end» := stream.LANES }
        key1 others «from» used «at» up
    let f ← nonce.late.toward key2 label at1 input
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Bool)) up1
        { «end» := used }
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 ← nonce.late.add f s s1
    let v1 := deref_mut_back1 s2
    let out1 := deref_mut_back v1
    ok (cont (iter1, key2, out1))

/-- [pingo::nonce::late::veil]: loop 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.veil_loop1
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (key1 : key.Key) (label : stream.Label) (input : Slice Std.U8)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  (others : alloc.vec.Vec Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, key2, out1) => nonce.late.veil_loop1.body label input others
      iter1 key2 out1)
    (iter, key1, out)

/-- [pingo::nonce::late::veil]:
    Source: 'glaze/shared/src/nonce/late.rs' -/
def _root_.pingo.nonce.late.veil
  (key1 : key.Key) (label : stream.Label) (actives : Slice Std.Usize)
  (input : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.K
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len actives
  let others := alloc.vec.Vec.with_capacity Std.Usize i1
  let i2 := Slice.len actives
  let (key2, others1) ←
    nonce.late.veil_loop0 { start := 0#usize, «end» := i2 } key1 actives others
  let i3 := alloc.vec.Vec.len others1
  let iter ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := 0#usize, «end» := i3 } stream.LANES
  nonce.late.veil_loop1 iter key2 label input out others1

/-- [pingo::nonce::late::label]:
    Source: 'glaze/shared/src/nonce/late.rs' -/
def _root_.pingo.nonce.late.label : Result stream.Label := do
  stream.Label.new (Rust.toStr "pingo/veil")

/-- [pingo::nonce::late::build]: loop body 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.build_loop0_loop0.body
  (veil : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) w j
    let a1 ← Slice.index_usize veil j
    let a2 ← mldsa.ring.add_assign a a1
    let w1 := index_mut_back a2
    ok (cont (iter1, w1))

/-- [pingo::nonce::late::build]: loop 1:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.build_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (veil : Slice (Array Std.U32 256#usize))
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w1) => nonce.late.build_loop0_loop0.body veil iter1 w1)
    (iter, w)

/-- [pingo::nonce::late::build]: loop body 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.late.build_loop0.body
  (p : glaze.fips.Public) (t : key.Turn) (g0 : Slice Std.I128)
  (veil : Slice (Array Std.U32 256#usize)) (s : nonce.Samplers)
  (r : glaze.draw.Draw) :
  Result (ControlFlow glaze.draw.Draw ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.U16 256#usize)) × glaze.draw.Draw))
  := do
  let (z, r1) ← nonce.Samplers.draw s r
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) z
  let s1 := alloc.vec.Vec.deref v
  let c ← nonce.centres t.shape s.variances g0 s1
  let a := Array.repeat 256#usize 0#i64
  let i ← params.L
  let i1 ← params.K
  let i2 ← i + i1
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i2
  let a1 := Array.repeat 256#usize 0#u16
  let i3 ← params.K
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU16)
      a1 i3
  let (z1, r2) ← nonce.secret r1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes))) c
  let s2 := alloc.vec.Vec.deref v3
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let s4 ← round.Rounder.impl.all s.rounder a2 s2 s3
  let v4 := deref_mut_back s4
  let s5 := alloc.vec.Vec.deref v4
  let w ← glaze.fips.Public.image p s5
  let i4 ← params.K
  let w1 ←
    nonce.late.build_loop0_loop0 { start := 0#usize, «end» := i4 } veil w
  let s6 := alloc.vec.Vec.deref w1
  let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (top, s8) ← nonce.cells s6 s7
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w1
  let b ← ct.open core.core.marker.CopyBool top
  if b
  then ok (cont r2)
  else let v5 := deref_mut_back1 s8
       ok (done (v4, v5, r2))

/-- [pingo::nonce::late::build]: loop 0:
    Source: 'glaze/shared/src/nonce/late.rs' -/
@[rust_loop]
def _root_.pingo.nonce.late.build_loop0
  (r : glaze.draw.Draw) (p : glaze.fips.Public) (t : key.Turn)
  (g0 : Slice Std.I128) (veil : Slice (Array Std.U32 256#usize))
  (s : nonce.Samplers) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.U16 256#usize)) × glaze.draw.Draw)
  := do
  loop
    (fun r1 => nonce.late.build_loop0.body p t g0 veil s r1)
    r

/-- [pingo::nonce::late::build]:
    Source: 'glaze/shared/src/nonce/late.rs' -/
def _root_.pingo.nonce.late.build
  (r : glaze.draw.Draw) (g : key.Group) (t : key.Turn) (g0 : Slice Std.I128)
  (veil : Slice (Array Std.U32 256#usize)) :
  Result (glaze.nonce.Nonce × glaze.draw.Draw)
  := do
  let (v, v1, r1) ← nonce.late.build_loop0 r g.public t g0 veil g.samplers
  ok ({ y := v, cells := v1 }, r1)

end pingo
