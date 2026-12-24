-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
import Rust.RimeWider.Funs.Family
import Rust.RimeWider.Funs.Group
import Rust.RimeWider.Funs.Params
import Rust.RimeWider.Funs.Piece
import Rust.RimeWider.Funs.Sets
import Rust.RimeWider.Funs.Wipe
import Rust.RimeWider.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::dealer::invalid]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.invalid_loop.body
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
      let i := alloc.vec.Vec.len v
      let i1 ← keygen.IDENTITY + params.KEM
      if i = i1
      then
        let v1 ← Slice.index_usize keys j
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) v1 { start := keygen.IDENTITY }
        let b ← ext.kem_valid s
        if b
        then ok (cont (iter1, first))
        else
          let i2 ← lift (UScalar.cast .U16 j)
          let first1 ← i2 + 1#u16
          ok (cont (iter1, first1))
      else
        let i2 ← lift (UScalar.cast .U16 j)
        let first1 ← i2 + 1#u16
        ok (cont (iter1, first1))
    else ok (cont (iter1, first))

/-- [rime_wider::dealer::invalid]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.invalid_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => dealer.invalid_loop.body keys iter1 first1)
    (iter, first)

/-- [rime_wider::dealer::invalid]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.invalid (keys : Slice (alloc.vec.Vec Std.U8)) : Result Std.U16 := do
  let i := Slice.len keys
  dealer.invalid_loop { start := 0#usize, «end» := i } keys 0#u16

/-- [rime_wider::dealer::alike]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.alike (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) a { «end» := keygen.IDENTITY }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := keygen.IDENTITY }
  let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  if b1
  then ok true
  else
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) a
        { start := keygen.IDENTITY }
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := keygen.IDENTITY }
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 s3

/-- [rime_wider::dealer::repeated]: loop body 1:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.repeated_loop0_loop0.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let v ← Slice.index_usize keys j
    let s := alloc.vec.Vec.deref v
    let v1 ← Slice.index_usize keys k
    let s1 := alloc.vec.Vec.deref v1
    let b ← dealer.alike s s1
    ok (cont (iter1, found || b))

/-- [rime_wider::dealer::repeated]: loop 1:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.repeated_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (found : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => dealer.repeated_loop0_loop0.body keys j iter1
      found1)
    (iter, found)

/-- [rime_wider::dealer::repeated]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.repeated_loop0.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let found1 ←
      dealer.repeated_loop0_loop0 { start := 0#usize, «end» := j } keys found j
    ok (cont (iter1, found1))

/-- [rime_wider::dealer::repeated]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.repeated_loop0
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => dealer.repeated_loop0.body keys iter1 found1)
    (iter, found)

/-- [rime_wider::dealer::repeated]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.repeated (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  dealer.repeated_loop0 { start := 0#usize, «end» := i } keys false

/-- [rime_wider::dealer::parcel]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.parcel
  (seed : Array Std.U8 64#usize) (i : Std.U16) (ek : Slice Std.U8)
  (seeds : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × (wipe.Wiped (Array Std.U8 32#usize)))
  := do
  let i1 ← lift (core.convert.num.FromU64U16.from i)
  let w ← hash.deal seed 3#u8 i1 32#usize
  let s := alloc.vec.Vec.deref w
  let w1 ← wipe.cut 32#usize s 0#usize
  let (ct1, shared) ← ext.encaps ek w1
  let i2 := alloc.vec.Vec.len seeds
  let pad ← hash.parcel_pad shared i2
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seeds)
  let s2 := alloc.vec.Vec.deref pad
  let s3 ← wipe.xor s1 s2
  let v := deref_mut_back s3
  let s4 := alloc.vec.Vec.deref v
  ct.open_slice core.marker.CopyU8 s4
  let i3 := alloc.vec.Vec.len ct1
  let i4 := alloc.vec.Vec.len v
  let i5 ← i3 + i4
  let i6 ← i5 + 32#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i6
  let s5 := alloc.vec.Vec.deref ct1
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
  let s6 := alloc.vec.Vec.deref v
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s6
  ok (out2, shared)

/-- [rime_wider::dealer::seal]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.seal_loop.body
  (shared : Slice (wipe.Wiped (Array Std.U8 32#usize)))
  (gid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (parcels : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parcels)
  | some j =>
    let w ← Slice.index_usize shared j
    let i ← lift (UScalar.cast .U16 j)
    let i1 ← i + 1#u16
    let a ← labels.record_tag w i1 gid
    let tag ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a
    let (v, index_mut_back) ← Slice.index_mut_usize parcels j
    let s ← lift (Array.to_slice tag)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let s1 := index_mut_back v1
    ok (cont (iter1, s1))

/-- [rime_wider::dealer::seal]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.seal_loop
  (iter : core.ops.range.Range Std.Usize)
  (parcels : Slice (alloc.vec.Vec Std.U8))
  (shared : Slice (wipe.Wiped (Array Std.U8 32#usize)))
  (gid : Array Std.U8 64#usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parcels1) => dealer.seal_loop.body shared gid iter1 parcels1)
    (iter, parcels)

/-- [rime_wider::dealer::seal]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.seal
  (parcels : Slice (alloc.vec.Vec Std.U8))
  (shared : Slice (wipe.Wiped (Array Std.U8 32#usize)))
  (gid : Array Std.U8 64#usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len parcels
  dealer.seal_loop { start := 0#usize, «end» := i } parcels shared gid

/-- [rime_wider::dealer::origin]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.origin_loop.body
  (enrolments : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let v ← Slice.index_usize enrolments j
    let s := alloc.vec.Vec.deref v
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    ok (cont (iter1, all1))

/-- [rime_wider::dealer::origin]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.origin_loop
  (iter : core.ops.range.Range Std.Usize)
  (enrolments : Slice (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => dealer.origin_loop.body enrolments iter1 all1)
    (iter, all)

/-- [rime_wider::dealer::origin]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.origin
  (enrolments : Slice (alloc.vec.Vec Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len enrolments
  let all ←
    dealer.origin_loop { start := 0#usize, «end» := i } enrolments
      (alloc.vec.Vec.new Std.U8)
  let s := alloc.vec.Vec.deref all
  labels.enrolments s

/-- [rime_wider::dealer::whole]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.whole_loop.body
  (enrolments : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let v ← Slice.index_usize enrolments j
    let i := alloc.vec.Vec.len v
    let i1 ← keygen.IDENTITY + params.KEM
    ok (cont (iter1, all && (i = i1)))

/-- [rime_wider::dealer::whole]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.whole_loop
  (iter : core.ops.range.Range Std.Usize)
  (enrolments : Slice (alloc.vec.Vec Std.U8)) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => dealer.whole_loop.body enrolments iter1 all1)
    (iter, all)

/-- [rime_wider::dealer::whole]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.whole
  (enrolments : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len enrolments
  dealer.whole_loop { start := 0#usize, «end» := i } enrolments true

/-- [rime_wider::dealer::trusted]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.trusted
  (row : params.Row) (record : Slice Std.U8)
  (enrolments : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result group.Group Abort)
  := do
  let i := Slice.len enrolments
  let i1 ← params.Row.parties row
  if i != i1
  then ok (core.result.Result.Err Abort.Refused)
  else
    let b ← dealer.whole enrolments
    if b
    then
      let a ← dealer.origin enrolments
      let r ← group.comes_from row record a
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        group.Group.read_row record row
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          group.Group (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Refused)

/-- [rime_wider::dealer::pieces]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.pieces_loop.body
  (seed : Array Std.U8 64#usize) (salt : Array Std.U8 64#usize)
  (shape : gauss.Shape) (iter : core.ops.range.Range Std.Usize)
  (total : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (seeds : wipe.Wiped (alloc.vec.Vec Std.U8)) (drawn : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    Std.U8)) × Bool) ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (seeds, total, drawn))
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i, «end» := i2 }
    let i3 ← lift (UScalar.cast .U64 m)
    let w ← hash.deal seed 1#u8 i3 32#usize
    let s1 := alloc.vec.Vec.deref w
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v := index_mut_back s2
    let i4 ← 32#usize * m
    let i5 ← 32#usize * m
    let i6 ← i5 + 32#usize
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i4, «end» := i6 }
    let (x, good) ← piece.piece shape s3 salt m
    let b ← ct.open core.core.marker.CopyBool good
    let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut total)
    let s5 := alloc.vec.Vec.deref x
    let s6 ← piece.add_small s4 s5
    let v1 := deref_mut_back s6
    ok (cont (iter1, v1, v, drawn && b))

/-- [rime_wider::dealer::pieces]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.pieces_loop
  (iter : core.ops.range.Range Std.Usize) (seed : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (shape : gauss.Shape)
  (total : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (seeds : wipe.Wiped (alloc.vec.Vec Std.U8)) (drawn : Bool) :
  Result ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, total1, seeds1, drawn1) => dealer.pieces_loop.body seed salt
      shape iter1 total1 seeds1 drawn1)
    (iter, total, seeds, drawn)

/-- [rime_wider::dealer::pieces]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.pieces
  (row : params.Row) (seed : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (count : Std.Usize) :
  Result ((wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))) × Bool)
  := do
  let shape ← piece.piece_shape row
  let total ← piece.zero_long
  let i ← 32#usize * count
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let seeds ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  dealer.pieces_loop { start := 0#usize, «end» := count } seed salt shape total
    seeds true

/-- [rime_wider::dealer::split]: loop body 1:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.split_loop0_loop0.body
  (grid : Std.U32) (total : alloc.vec.Vec (Array Std.I64 256#usize))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (phi : alloc.vec.Vec (Array Std.U32 256#usize))
  (key : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize)))) ((alloc.vec.Vec (Array Std.U32 256#usize)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (phi, key))
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) total l
    let i ← Array.index_usize a j
    let i1 ← 1#i64 <<< grid
    let i2 ← i1 - 1#i64
    let i3 ← lift (i &&& i2)
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) phi l
    let i4 ← lift (IScalar.hcast .U32 i3)
    let a2 ← Array.update a1 j i4
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) total l
    let i5 ← Array.index_usize a3 j
    let i6 ← i5 >>> grid
    let i7 ← mldsa.ring.reduce_signed i6
    let (a4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) key l
    let a5 ← Array.update a4 j i7
    let v := index_mut_back1 a5
    let v1 := index_mut_back a2
    ok (cont (iter1, v1, v))

/-- [rime_wider::dealer::split]: loop 1:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.split_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (grid : Std.U32)
  (total : alloc.vec.Vec (Array Std.I64 256#usize))
  (phi : alloc.vec.Vec (Array Std.U32 256#usize))
  (key : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) (l : Std.Usize)
  :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, phi1, key1) => dealer.split_loop0_loop0.body grid total l
      iter1 phi1 key1)
    (iter, phi, key)

/-- [rime_wider::dealer::split]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.split_loop0.body
  (grid : Std.U32) (total : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (phi : alloc.vec.Vec (Array Std.U32 256#usize))
  (key : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize)))) ((alloc.vec.Vec (Array Std.U32 256#usize)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (phi, key))
  | some l =>
    let (phi1, key1) ←
      dealer.split_loop0_loop0 { start := 0#usize, «end» := 256#usize } grid
        total phi key l
    ok (cont (iter1, phi1, key1))

/-- [rime_wider::dealer::split]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.split_loop0
  (iter : core.ops.range.Range Std.Usize) (grid : Std.U32)
  (total : alloc.vec.Vec (Array Std.I64 256#usize))
  (phi : alloc.vec.Vec (Array Std.U32 256#usize))
  (key : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, phi1, key1) => dealer.split_loop0.body grid total iter1 phi1
      key1)
    (iter, phi, key)

/-- [rime_wider::dealer::split]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.split
  (grid : Std.U32) (total : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.L + params.K
  let phi ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let a1 := Array.repeat 256#usize 0#u32
  let i1 ← params.L + params.K
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 i1
  let key ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i2 ← params.L + params.K
  dealer.split_loop0 { start := 0#usize, «end» := i2 } grid total phi key

/-- [rime_wider::dealer::held_by]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.held_by_loop.body
  (seeds : Slice Std.U8) (mine : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (held : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some a =>
    let i ← 32#usize * a
    let i1 ← 32#usize * a
    let i2 ← i1 + 32#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) held { start := i, «end» := i2 }
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        mine a
    let i4 ← 32#usize * i3
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        mine a
    let i6 ← 32#usize * i5
    let i7 ← i6 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i4, «end» := i7 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let v := index_mut_back s2
    ok (cont (iter1, v))

/-- [rime_wider::dealer::held_by]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.held_by_loop
  (iter : core.ops.range.Range Std.Usize) (seeds : Slice Std.U8)
  (mine : alloc.vec.Vec Std.Usize) (held : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, held1) => dealer.held_by_loop.body seeds mine iter1 held1)
    (iter, held)

/-- [rime_wider::dealer::held_by]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.held_by
  (i : Std.U16) (holders : Slice Std.U64) (seeds : Slice Std.U8)
  (head : Array Std.U8 64#usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i1 ← sets.one i
  let mine ← sets.holding holders i1
  let i2 := alloc.vec.Vec.len mine
  let i3 ← 32#usize * i2
  let i4 ← i3 + 64#usize
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
  let held ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i5 := alloc.vec.Vec.len mine
  let held1 ←
    dealer.held_by_loop { start := 0#usize, «end» := i5 } seeds mine held
  let i6 := alloc.vec.Vec.len mine
  let i7 ← 32#usize * i6
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      held1 { «end» := i7 }
  let tag ← hash.seeds_tag head i s
  let i8 := alloc.vec.Vec.len mine
  let i9 ← 32#usize * i8
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) held1 { start := i9 }
  let s2 ← lift (Array.to_slice tag)
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
  let v1 := index_mut_back s3
  ok v1

/-- [rime_wider::dealer::digests]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.digests_loop.body
  (parcels : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize parcels j
    let s := alloc.vec.Vec.deref v
    let a ← hash.parcel_digest s
    let s1 ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [rime_wider::dealer::digests]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.digests_loop
  (iter : core.ops.range.Range Std.Usize)
  (parcels : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealer.digests_loop.body parcels iter1 out1)
    (iter, out)

/-- [rime_wider::dealer::digests]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.digests
  (parcels : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parcels
  dealer.digests_loop { start := 0#usize, «end» := i } parcels
    (alloc.vec.Vec.new Std.U8)

/-- [rime_wider::dealer::deal]: loop body 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop_body]
def _root_.rime_wider.dealer.deal_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (seed : Array Std.U8 64#usize)
  (holders : alloc.vec.Vec Std.U64) (head : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.U16)
  (seeds : wipe.Wiped (alloc.vec.Vec Std.U8))
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (shared : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize)))) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (wipe.Wiped (Array Std.U8
    32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (parcels, shared))
  | some i =>
    let s := alloc.vec.Vec.deref holders
    let s1 := alloc.vec.Vec.deref seeds
    let held ← dealer.held_by i s s1 head
    let i1 ← lift (core.convert.num.FromUsizeU16.from i)
    let i2 ← i1 - 1#usize
    let v ← Slice.index_usize keys i2
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := keygen.IDENTITY }
    let (bytes, key) ← dealer.parcel seed i s2 held
    let parcels1 ← alloc.vec.Vec.push parcels bytes
    let shared1 ← alloc.vec.Vec.push shared key
    ok (cont (iter1, seeds, parcels1, shared1))

/-- [rime_wider::dealer::deal]: loop 0:
    Source: 'rime-wider/src/dealer.rs' -/
@[rust_loop]
def _root_.rime_wider.dealer.deal_loop
  (iter : core.ops.range.Range Std.U16) (keys : Slice (alloc.vec.Vec Std.U8))
  (seed : Array Std.U8 64#usize) (holders : alloc.vec.Vec Std.U64)
  (seeds : wipe.Wiped (alloc.vec.Vec Std.U8)) (head : Array Std.U8 64#usize)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (shared : alloc.vec.Vec (wipe.Wiped (Array Std.U8 32#usize))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (wipe.Wiped
    (Array Std.U8 32#usize))))
  := do
  loop
    (fun (iter1, seeds1, parcels1, shared1) => dealer.deal_loop.body keys seed
      holders head iter1 seeds1 parcels1 shared1)
    (iter, seeds, parcels, shared)

/-- [rime_wider::dealer::deal]:
    Source: 'rime-wider/src/dealer.rs' -/
def _root_.rime_wider.dealer.deal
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
    then ok (core.result.Result.Err (Abort.Party bad))
    else
      let b ← dealer.repeated keys
      if b
      then ok (core.result.Result.Err Abort.Nobody)
      else
        let origin ← dealer.origin keys
        let a ← params.Row.digest row
        let dealt ← hash.deal_key seed a origin
        let holders ← family.holders row
        let salt := Array.repeat 64#usize 0#u8
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut salt)
        let w ← hash.deal dealt 4#u8 0#u64 64#usize
        let s1 := alloc.vec.Vec.deref w
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let salt1 := to_slice_mut_back s2
        let s3 ← lift (Array.to_slice salt1)
        ct.open_slice core.marker.CopyU8 s3
        let i2 := alloc.vec.Vec.len holders
        let (seeds, total, drawn) ← dealer.pieces row dealt salt1 i2
        if drawn
        then
          let (phi, key) ← dealer.split row.grid total
          let s4 := alloc.vec.Vec.deref phi
          ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize
            core.marker.CopyU32) s4
          let w1 ← hash.deal dealt 0#u8 0#u64 32#usize
          let s5 := alloc.vec.Vec.deref w1
          let rho ← wipe.cut 32#usize s5 0#usize
          let s6 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) rho ()
          ct.open_slice core.marker.CopyU8 s6
          let (m, _) ← labels.matrix rho
          let s7 := alloc.vec.Vec.deref key
          let t ← piece.image m s7
          let s8 := alloc.vec.Vec.deref t
          ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize
            core.marker.CopyU32) s8
          let s9 := alloc.vec.Vec.deref t
          let s10 := alloc.vec.Vec.deref phi
          let s11 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let v ← group.record row rho s9 s10 salt1 origin s11
          let s12 := alloc.vec.Vec.deref v
          let head ← hash.head s12
          let i3 ← row.n + 1#u16
          let (parcels, shared) ←
            dealer.deal_loop { start := 1#u16, «end» := i3 } keys dealt holders
              seeds head (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
              (alloc.vec.Vec.new (wipe.Wiped (Array Std.U8 32#usize)))
          let s13 := alloc.vec.Vec.deref t
          let s14 := alloc.vec.Vec.deref phi
          let s15 := alloc.vec.Vec.deref parcels
          let v1 ← dealer.digests s15
          let s16 := alloc.vec.Vec.deref v1
          let made ← group.record row rho s13 s14 salt1 origin s16
          let (s17, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parcels)
          let s18 := alloc.vec.Vec.deref shared
          let s19 := alloc.vec.Vec.deref made
          let a1 ← hash.group s19
          let s20 ← dealer.seal s17 s18 a1
          let parcels1 := deref_mut_back s20
          ok (core.result.Result.Ok (made, parcels1))
        else ok (core.result.Result.Err Abort.Nobody)

end rime_wider
