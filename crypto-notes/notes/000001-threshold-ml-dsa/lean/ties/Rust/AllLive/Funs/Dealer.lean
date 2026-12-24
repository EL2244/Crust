-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
import Rust.AllLive.Funs.Group
import Rust.AllLive.Funs.Params
import Rust.AllLive.Funs.Piece
import Rust.AllLive.Funs.Wipe
import Rust.AllLive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::dealer::STACK]
    Source: 'all-live/src/dealer.rs' -/
@[global_simps, irreducible]
def _root_.all_live.dealer.STACK : Result Std.Usize := 1#usize <<< 18#i32

/-- [all_live::dealer::DRAWS]
    Source: 'all-live/src/dealer.rs' -/
@[global_simps, irreducible] def _root_.all_live.dealer.DRAWS : Std.U16 := 32#u16

/-- [all_live::dealer::enrol_body]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.enrol_body
  (seed : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  ext.kem_public seed

/-- [all_live::dealer::enrol]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.enrol
  (seed : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  dealer.enrol_body seed

/-- [all_live::dealer::passing]: loop body 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop_body]
def _root_.all_live.dealer.passing_loop.body
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (x : wipe.Wiped piece.Pair) (found : Bool) (count : Std.U16) :
  Result (ControlFlow ((wipe.Wiped piece.Pair) × Bool × Std.U16) ((wipe.Wiped
    piece.Pair) × Bool))
  := do
  if found
  then ok (done (x, true))
  else
    if count < dealer.DRAWS
    then
      let next ← piece.draw row seed i count
      let found1 ← piece.passes row next
      let count1 ← count + 1#u16
      ok (cont (next, found1, count1))
    else ok (done (x, false))

/-- [all_live::dealer::passing]: loop 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop]
def _root_.all_live.dealer.passing_loop
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (x : wipe.Wiped piece.Pair) (found : Bool) (count : Std.U16) :
  Result ((wipe.Wiped piece.Pair) × Bool)
  := do
  loop
    (fun (x1, found1, count1) => dealer.passing_loop.body row seed i x1 found1
      count1)
    (x, found, count)

/-- [all_live::dealer::passing]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.passing
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16) :
  Result (core.result.Result (wipe.Wiped piece.Pair) Abort)
  := do
  let x ← piece.zero
  let (x1, found) ← dealer.passing_loop row seed i x false 0#u16
  if found
  then ok (core.result.Result.Ok x1)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [all_live::dealer::add]: loop body 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop_body]
def _root_.all_live.dealer.add_loop.body
  (x : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize sum i
    let i2 ← Array.index_usize a i1
    let i3 ← p / 256#usize
    let i4 ← p % 256#usize
    let a1 ← Slice.index_usize x i3
    let i5 ← Array.index_usize a1 i4
    let i6 ← lift (core.num.I32.wrapping_add i2 i5)
    let i7 ← p / 256#usize
    let i8 ← p % 256#usize
    let (a2, index_mut_back) ← Slice.index_mut_usize sum i7
    let a3 ← Array.update a2 i8 i6
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [all_live::dealer::add]: loop 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop]
def _root_.all_live.dealer.add_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I32 256#usize))
  (sum : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => dealer.add_loop.body x iter1 sum1)
    (iter, sum)

/-- [all_live::dealer::add]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.add
  (x : Slice (Array Std.I32 256#usize)) (sum : Slice (Array Std.I32 256#usize))
  :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len x
  let i1 ← 256#usize * i
  dealer.add_loop { start := 0#usize, «end» := i1 } x sum

/-- [all_live::dealer::share]: loop body 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop_body]
def _root_.all_live.dealer.share_loop.body
  (seed : Array Std.U8 64#usize) (i : Std.U16)
  (iter : core.ops.range.Range Std.U16) (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done v)
  | some j =>
    let (low, high) ← if i < j
                      then ok (i, j)
                      else ok (j, i)
    let i1 ← j - 1#u16
    let i2 ← lift (core.convert.num.FromUsizeU16.from i1)
    let i3 ← 32#usize * i2
    let i4 ← params.PIECE
    let «at» ← i4 + i3
    let i5 ← «at» + 32#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v { start := «at», «end» := i5 }
    let w ← hash.deal seed 2#u8 low high 32#usize
    let s1 := alloc.vec.Vec.deref w
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v1 := index_mut_back s2
    ok (cont (iter1, v1))

/-- [all_live::dealer::share]: loop 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop]
def _root_.all_live.dealer.share_loop
  (iter : core.ops.range.Range Std.U16) (seed : Array Std.U8 64#usize)
  (i : Std.U16) (v : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => dealer.share_loop.body seed i iter1 v1)
    (iter, v)

/-- [all_live::dealer::share]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.share
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (x : piece.Pair) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i1 ← params.Row.share_len row
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 ← piece.put x s
  let i2 ← row.n + 1#u16
  let v1 := deref_mut_back s1
  let v2 ← dealer.share_loop { start := 1#u16, «end» := i2 } seed i v1
  ok v2

/-- [all_live::dealer::parcel]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.parcel
  (seed : Array Std.U8 64#usize) (i : Std.U16) (ek : Slice Std.U8)
  (head : Slice Std.U8) (share : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let w ← hash.deal seed 3#u8 i 0#u16 32#usize
  let s := alloc.vec.Vec.deref w
  let w1 ← wipe.cut 32#usize s 0#usize
  let (out, shared) ← ext.encaps ek w1
  let i1 := Slice.len share
  let hidden ← hash.parcel_pad shared i1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut hidden)
  let s2 ← wipe.xor s1 share
  let v := deref_mut_back s2
  let s3 := alloc.vec.Vec.deref v
  ct.open_slice core.marker.CopyU8 s3
  let s4 := alloc.vec.Vec.deref v
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
  let s5 := alloc.vec.Vec.deref v
  let a ← hash.parcel_tag shared i head s5
  let a1 ← ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a
  let s6 ← lift (Array.to_slice a1)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s6

/-- [all_live::dealer::repeated]: loop body 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop_body]
def _root_.all_live.dealer.repeated_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (seen : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seen)
  | some m =>
    let v ← Slice.index_usize keys m
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let v1 ← Slice.index_usize keys j
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v1
        ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
    ok (cont (iter1, seen || b))

/-- [all_live::dealer::repeated]: loop 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop]
def _root_.all_live.dealer.repeated_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (j : Std.Usize) (seen : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, seen1) => dealer.repeated_loop.body keys j iter1 seen1)
    (iter, seen)

/-- [all_live::dealer::repeated]:
    Source: 'all-live/src/dealer.rs' -/
@[reducible]
def _root_.all_live.dealer.repeated
  (keys : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize) : Result Bool := do
  dealer.repeated_loop { start := 0#usize, «end» := j } keys j false

/-- [all_live::dealer::invalid]: loop body 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop_body]
def _root_.all_live.dealer.invalid_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some j =>
    if first = 0#u16
    then
      let v ← Slice.index_usize keys j
      let s := alloc.vec.Vec.deref v
      let b ← ext.kem_valid s
      if b
      then
        let b1 ← dealer.repeated keys j
        if b1
        then
          let i ← lift (UScalar.cast .U16 j)
          let first1 ← i + 1#u16
          ok (cont (iter1, first1))
        else ok (cont (iter1, first))
      else
        let i ← lift (UScalar.cast .U16 j)
        let first1 ← i + 1#u16
        ok (cont (iter1, first1))
    else ok (cont (iter1, first))

/-- [all_live::dealer::invalid]: loop 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop]
def _root_.all_live.dealer.invalid_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => dealer.invalid_loop.body keys iter1 first1)
    (iter, first)

/-- [all_live::dealer::invalid]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.invalid (keys : Slice (alloc.vec.Vec Std.U8)) : Result Std.U16 := do
  let i := Slice.len keys
  dealer.invalid_loop { start := 0#usize, «end» := i } keys 0#u16

/-- [all_live::dealer::head]: loop body 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop_body]
def _root_.all_live.dealer.head_loop.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v l
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← 3#usize + group.KEY
    let i1 ← 416#usize * l
    let i2 ← i + i1
    let s1 ← mldsa.encode.pack_centred a 4096#u32 13#u32 s i2
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [all_live::dealer::head]: loop 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop]
def _root_.all_live.dealer.head_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealer.head_loop.body v iter1 out1)
    (iter, out)

/-- [all_live::dealer::head]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.head
  (row : params.Row) (rho : Array Std.U8 32#usize) (sum : piece.Pair) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let m ← hash.matrix rho
  let t ← piece.image m sum
  let s := alloc.vec.Vec.deref t
  ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize core.marker.CopyU32) s
  let i ← group.HEAD
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) out { «end» := 3#usize }
  let a ← params.Row.name row
  let s2 ← lift (Array.to_slice a)
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
  let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
  let out1 := index_mut_back s3
  let i1 ← 3#usize + group.KEY
  let (s5, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      out1 { start := 3#usize, «end» := i1 }
  let (s6, s7) ← mldsa.sign.split_public mldsa.params.Set.MlDsa65 rho s4 s5
  let out2 := index_mut_back1 s7
  let v := deref_mut_back s6
  dealer.head_loop { start := 0#usize, «end» := params.K } v out2

/-- [all_live::dealer::deal_body]: loop body 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop_body]
def _root_.all_live.dealer.deal_body_loop0.body
  (p : params.Pieces) (i : Std.U16) (i1 : Std.U16) (a : Array Std.I32 5#usize)
  (i2 : Std.I32) (i3 : Std.U64) (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64)
  (i7 : Std.Usize) (i8 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (seed : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.U16)
  (sum : wipe.Wiped piece.Pair)
  (shares : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (drawn : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (wipe.Wiped piece.Pair)
    × (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) × Bool) ((wipe.Wiped
    piece.Pair) × (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (sum, shares, drawn))
  | some i9 =>
    let r ←
      dealer.passing
        {
          kind := p,
          t := i,
          n := i1,
          weights := a,
          dense := i2,
          variance := i3,
          bound := i4,
          bits := i5,
          hidden := i6,
          attempts := i7,
          cells := i8,
          table := v
        } seed i9
    match r with
    | core.result.Result.Ok x =>
      let s := alloc.vec.Vec.deref x.one
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum.one)
      let s2 ← dealer.add s s1
      let s3 := alloc.vec.Vec.deref x.two
      let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sum.two)
      let s5 ← dealer.add s3 s4
      let w ←
        dealer.share
          {
            kind := p,
            t := i,
            n := i1,
            weights := a,
            dense := i2,
            variance := i3,
            bound := i4,
            bits := i5,
            hidden := i6,
            attempts := i7,
            cells := i8,
            table := v
          } seed i9 x
      let shares1 ← alloc.vec.Vec.push shares w
      let v1 := deref_mut_back1 s5
      let v2 := deref_mut_back s2
      ok (cont (iter1, { one := v2, two := v1 }, shares1, drawn))
    | core.result.Result.Err _ => ok (cont (iter1, sum, shares, false))

/-- [all_live::dealer::deal_body]: loop 0:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop]
def _root_.all_live.dealer.deal_body_loop0
  (iter : core.ops.range.Range Std.U16) (p : params.Pieces) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.I32 5#usize) (i2 : Std.I32) (i3 : Std.U64)
  (i4 : Std.U64) (i5 : Std.U32) (i6 : Std.U64) (i7 : Std.Usize) (i8 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (seed : Array Std.U8 64#usize)
  (sum : wipe.Wiped piece.Pair)
  (shares : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8))) (drawn : Bool) :
  Result ((wipe.Wiped piece.Pair) × (alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec
    Std.U8))) × Bool)
  := do
  loop
    (fun (iter1, sum1, shares1, drawn1) => dealer.deal_body_loop0.body p i i1 a
      i2 i3 i4 i5 i6 i7 i8 v seed iter1 sum1 shares1 drawn1)
    (iter, sum, shares, drawn)

/-- [all_live::dealer::deal_body]: loop body 1:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop_body]
def _root_.all_live.dealer.deal_body_loop1.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (seed : Array Std.U8 64#usize)
  (shares : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8)))
  (head : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (record : alloc.vec.Vec Std.U8)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (record, parcels))
  | some j =>
    let i ← lift (UScalar.cast .U16 j)
    let i1 ← i + 1#u16
    let v ← Slice.index_usize keys j
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref head
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
        (alloc.vec.Vec Std.U8))) shares j
    let s2 := alloc.vec.Vec.deref w
    let v1 ← dealer.parcel seed i1 s s1 s2
    let parcels1 ← alloc.vec.Vec.push parcels v1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parcels1 j
    let s3 := alloc.vec.Vec.deref v2
    let a ← hash.parcel_digest s3
    let s4 ← lift (Array.to_slice a)
    let record1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 record s4
    ok (cont (iter1, record1, parcels1))

/-- [all_live::dealer::deal_body]: loop 1:
    Source: 'all-live/src/dealer.rs' -/
@[rust_loop]
def _root_.all_live.dealer.deal_body_loop1
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize)
  (shares : alloc.vec.Vec (wipe.Wiped (alloc.vec.Vec Std.U8)))
  (head : alloc.vec.Vec Std.U8) (record : alloc.vec.Vec Std.U8)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, record1, parcels1) => dealer.deal_body_loop1.body keys seed
      shares head iter1 record1 parcels1)
    (iter, record, parcels)

/-- [all_live::dealer::deal_body]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.deal_body
  (row : params.Row) (keys : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let i := Slice.len keys
  let i1 ← params.Row.parties row
  if i != i1
  then ok (core.result.Result.Err Abort.Refused)
  else
    let bad ← dealer.invalid keys
    if bad != 0#u16
    then
      let i2 ← lift (core.convert.num.FromUsizeU16.from bad)
      let i3 ← i2 - 1#usize
      let v ← Slice.index_usize keys i3
      let s := alloc.vec.Vec.deref v
      let «repeat» ← ext.kem_valid s
      if «repeat»
      then ok (core.result.Result.Err Abort.Nobody)
      else ok (core.result.Result.Err (Abort.Party bad))
    else
      let sum ← piece.zero
      let i2 ← row.n + 1#u16
      let (sum1, shares, drawn) ←
        dealer.deal_body_loop0 { start := 1#u16, «end» := i2 } row.kind 
          row.t row.n row.weights row.dense row.variance row.bound row.bits
          row.hidden row.attempts row.cells row.table seed sum
          (alloc.vec.Vec.new (wipe.Wiped (alloc.vec.Vec Std.U8))) true
      if drawn
      then
        let w ← hash.deal seed 0#u8 0#u16 0#u16 32#usize
        let s := alloc.vec.Vec.deref w
        let rho ← wipe.cut 32#usize s 0#usize
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) rho ()
        ct.open_slice core.marker.CopyU8 s1
        let head ← dealer.head row rho sum1
        let record ← alloc.vec.CloneVec.clone core.clone.CloneU8 head
        let i3 := alloc.vec.Vec.len shares
        let (record1, parcels) ←
          dealer.deal_body_loop1 { start := 0#usize, «end» := i3 } keys seed
            shares head record (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        ok (core.result.Result.Ok (record1, parcels))
      else ok (core.result.Result.Err Abort.Nobody)

/-- [all_live::dealer::deal_named]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.deal_named
  (row : params.Row) (keys : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  let a ← params.Row.name row
  let w ← hash.dealing seed a keys
  dealer.deal_body row keys w

/-- [all_live::dealer::deal]:
    Source: 'all-live/src/dealer.rs' -/
def _root_.all_live.dealer.deal
  (row : params.Row) (keys : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) Abort)
  := do
  dealer.deal_named row keys seed

end all_live
