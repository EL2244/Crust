-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Describe
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Piece
import Rust.Rime.Funs.Sample
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Transcript
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::share::mac_of]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.mac_of (boxed : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let out := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i := Slice.len boxed
  let i1 ← i - 64#usize
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) boxed
      { start := i1 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [rime::share::add_pieces]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.add_pieces_loop.body
  (row : params.Row) (i : Std.U16) (s : Std.U16) (held : Slice Std.U16)
  (pieces : Slice (wipe.Wiped arith.Pair))
  (iter : core.ops.range.Range Std.Usize) (x : arith.Pair) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arith.Pair)
    arith.Pair)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some m =>
    let i1 ← Slice.index_usize held m
    let i2 ← params.Row.weight row i s i1
    let w ← Slice.index_usize pieces m
    let x1 ← arith.add_scaled i2 w x
    ok (cont (iter1, x1))

/-- [rime::share::add_pieces]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.add_pieces_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) (i : Std.U16)
  (s : Std.U16) (held : Slice Std.U16) (pieces : Slice (wipe.Wiped arith.Pair))
  (x : arith.Pair) :
  Result arith.Pair
  := do
  loop
    (fun (iter1, x1) => share.add_pieces_loop.body row i s held pieces iter1
      x1)
    (iter, x)

/-- [rime::share::add_pieces]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.add_pieces
  (row : params.Row) (i : Std.U16) (s : Std.U16) (held : Slice Std.U16)
  (pieces : Slice (wipe.Wiped arith.Pair)) (x : arith.Pair) :
  Result arith.Pair
  := do
  let i1 := Slice.len held
  share.add_pieces_loop { start := 0#usize, «end» := i1 } row i s held pieces x

/-- [rime::share::{rime::share::Share}::scaled]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.Share.scaled
  (self : share.Share) (row : params.Row) (s : Std.U16) :
  Result (wipe.Wiped arith.Pair)
  := do
  let x ← arith.zero row.level
  let s1 := alloc.vec.Vec.deref self.held
  let s2 := alloc.vec.Vec.deref self.pieces
  let p ← share.add_pieces row self.i s s1 s2 x
  ok p

/-- [rime::estimate::lessen_poly]: loop body 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.lessen_poly_loop.body
  (acc : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (p : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← Array.index_usize acc i
    let i2 ← i1 >>> 16#i32
    let i3 ← lift (IScalar.cast .I32 i2)
    let i4 ← Array.index_usize p i
    let i5 ← i4 - i3
    let a ← Array.update p i i5
    ok (cont (iter1, a))

/-- [rime::estimate::lessen_poly]: loop 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.lessen_poly_loop
  (iter : core.ops.range.Range Std.Usize) (acc : Array Std.I64 256#usize)
  (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, p1) => estimate.lessen_poly_loop.body acc iter1 p1)
    (iter, p)

/-- [rime::estimate::lessen_poly]:
    Source: 'rime/src/estimate.rs' -/
@[reducible]
def _root_.rime.estimate.lessen_poly
  (acc : Array Std.I64 256#usize) (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  estimate.lessen_poly_loop { start := 0#usize, «end» := 256#usize } acc p

/-- [rime::estimate::add_poly]: loop body 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.add_poly_loop.body
  (weight : Std.I64) (p : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← weight * i2
    let i4 ← Array.index_usize acc i
    let i5 ← i4 + i3
    let a ← Array.update acc i i5
    ok (cont (iter1, a))

/-- [rime::estimate::add_poly]: loop 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.add_poly_loop
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I64)
  (p : Array Std.I32 256#usize) (acc : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, acc1) => estimate.add_poly_loop.body weight p iter1 acc1)
    (iter, acc)

/-- [rime::estimate::add_poly]:
    Source: 'rime/src/estimate.rs' -/
@[reducible]
def _root_.rime.estimate.add_poly
  (weight : Std.I64) (p : Array Std.I32 256#usize)
  (acc : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  estimate.add_poly_loop { start := 0#usize, «end» := 256#usize } weight p acc

/-- [rime::estimate::lessen]: loop body 1:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.lessen_loop0_loop0.body
  (weight : Std.I64) (est : arith.Pair) (iter : core.ops.range.Range Std.Usize)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))) ((wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))) × arith.Pair))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (acc, est))
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) est.one l
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) acc l
    let a2 ← estimate.add_poly weight a a1
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime::estimate::lessen]: loop 1:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.lessen_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (weight : Std.I64) (est : arith.Pair) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × arith.Pair)
  := do
  loop
    (fun (iter1, acc1) => estimate.lessen_loop0_loop0.body weight est iter1
      acc1)
    (iter, acc)

/-- [rime::estimate::lessen]: loop body 2:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.lessen_loop0_loop1.body
  (row : params.Row) (weight : Std.I64) (est : arith.Pair)
  (iter : core.ops.range.Range Std.Usize)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) est.two l
    let i ← row.level.l + l
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) acc i
    let a2 ← estimate.add_poly weight a a1
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime::estimate::lessen]: loop 2:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.lessen_loop0_loop1
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (weight : Std.I64) (est : arith.Pair) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, acc1) => estimate.lessen_loop0_loop1.body row weight est iter1
      acc1)
    (iter, acc)

/-- [rime::estimate::lessen]: loop body 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.lessen_loop0.body
  (row : params.Row) (a : Array Std.I64 7#usize) (i : Std.U16)
  (v : alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair))) (s : Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some m =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U16 ×
        (wipe.Wiped arith.Pair))) v m
    let j ← ct.open core.marker.CopyU16 i1
    let b ← sets.has s j
    let i2 ← lift (core.convert.num.FromUsizeBool.from b)
    let i3 ← 2#usize + i2
    let i4 ← lift (core.convert.num.FromUsizeBool.from (j = i))
    let i5 ← 3#usize * i4
    let i6 ← i3 + i5
    let weight ← Array.index_usize a i6
    let (_, w) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U16 ×
        (wipe.Wiped arith.Pair))) v m
    let (acc1, est) ←
      estimate.lessen_loop0_loop0 { start := 0#usize, «end» := row.level.l }
        acc weight w
    let acc2 ←
      estimate.lessen_loop0_loop1 row
        { start := 0#usize, «end» := row.level.k } acc1 weight est
    ok (cont (iter1, acc2))

/-- [rime::estimate::lessen]: loop 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.lessen_loop0
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.I64 7#usize) (i : Std.U16)
  (v : alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair))) (s : Std.U16)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, acc1) => estimate.lessen_loop0.body row a i v s iter1 acc1)
    (iter, acc)

/-- [rime::estimate::lessen]: loop body 3:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.lessen_loop1.body
  (iter : core.ops.range.Range Std.Usize) (x : arith.Pair)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arith.Pair ×
    (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))) (arith.Pair ×
    (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, acc))
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) acc l
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) x.one l
    let a2 ← estimate.lessen_poly a a1
    let v := index_mut_back a2
    ok (cont (iter1, { x with one := v }, acc))

/-- [rime::estimate::lessen]: loop 3:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.lessen_loop1
  (iter : core.ops.range.Range Std.Usize) (x : arith.Pair)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (arith.Pair × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, x1, acc1) => estimate.lessen_loop1.body iter1 x1 acc1)
    (iter, x, acc)

/-- [rime::estimate::lessen]: loop body 4:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.lessen_loop2.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize) (x : arith.Pair)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × arith.Pair ×
    (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))) arith.Pair)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let i ← row.level.l + l
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) acc i
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) x.two l
    let a2 ← estimate.lessen_poly a a1
    let v := index_mut_back a2
    ok (cont (iter1, { x with two := v }, acc))

/-- [rime::estimate::lessen]: loop 4:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.lessen_loop2
  (row : params.Row) (iter : core.ops.range.Range Std.Usize) (x : arith.Pair)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result arith.Pair
  := do
  loop
    (fun (iter1, x1, acc1) => estimate.lessen_loop2.body row iter1 x1 acc1)
    (iter, x, acc)

/-- [rime::estimate::lessen]:
    Source: 'rime/src/estimate.rs' -/
def _root_.rime.estimate.lessen
  (row : params.Row) (share1 : share.Share) (s : Std.U16) (x : arith.Pair) :
  Result arith.Pair
  := do
  let a := Array.repeat 256#usize 0#i64
  let i ← row.level.l + row.level.k
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let acc ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := alloc.vec.Vec.len share1.estimates
  let acc1 ←
    estimate.lessen_loop0 row { start := 0#usize, «end» := i1 } row.estimate
      share1.i share1.estimates s acc
  let (x1, acc2) ←
    estimate.lessen_loop1 { start := 0#usize, «end» := row.level.l } x acc1
  estimate.lessen_loop2 row { start := 0#usize, «end» := row.level.k } x1 acc2

/-- [rime::share::{rime::share::Share}::rest]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.Share.rest
  (self : share.Share) (row : params.Row) (s : Std.U16) :
  Result (wipe.Wiped arith.Pair)
  := do
  let x ← share.Share.scaled self row s
  let b ← alloc.vec.Vec.is_empty Global self.estimates
  if b
  then ok x
  else let p ← estimate.lessen row self s x
       ok p

/-- [rime::share::short_in]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.short_in
  (row : params.Row) (share1 : share.Share) (s : Std.U16) : Result Bool := do
  let b ← sets.has s share1.i
  if b
  then
    let i ← params.Row.at row s share1.i
    let w ← share.Share.rest share1 row s
    piece.short row i w
  else ok true

/-- [rime::share::short_in_all]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.short_in_all_loop.body
  (row : params.Row) (share1 : share.Share) (all : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some m =>
    let i ← Slice.index_usize all m
    let b ← share.short_in row share1 i
    ok (cont (iter1, fine && b))

/-- [rime::share::short_in_all]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.short_in_all_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (share1 : share.Share) (all : Slice Std.U16) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => share.short_in_all_loop.body row share1 all iter1
      fine1)
    (iter, fine)

/-- [rime::share::short_in_all]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.short_in_all
  (row : params.Row) (share1 : share.Share) (all : Slice Std.U16) :
  Result Bool
  := do
  let i := Slice.len all
  share.short_in_all_loop { start := 0#usize, «end» := i } row share1 all true

/-- [rime::share::noisy_sum]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.noisy_sum_loop.body
  (v : alloc.vec.Vec Std.U16) (v1 : alloc.vec.Vec (wipe.Wiped arith.Pair))
  (j : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (x : wipe.Wiped arith.Pair) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    arith.Pair)) (wipe.Wiped arith.Pair))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v m
    let b ← sets.has i j
    if b
    then ok (cont (iter1, x))
    else
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (wipe.Wiped
          arith.Pair)) v1 m
      let p ← arith.add_scaled 1#i32 w x
      ok (cont (iter1, p))

/-- [rime::share::noisy_sum]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.noisy_sum_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (wipe.Wiped arith.Pair)) (j : Std.U16)
  (x : wipe.Wiped arith.Pair) :
  Result (wipe.Wiped arith.Pair)
  := do
  loop
    (fun (iter1, x1) => share.noisy_sum_loop.body v v1 j iter1 x1)
    (iter, x)

/-- [rime::share::noisy_sum]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.noisy_sum
  (g : group.Group) (share1 : share.Share) (j : Std.U16)
  (key : Array Std.U8 32#usize) (v : Slice Std.I64) :
  Result (core.result.Result (wipe.Wiped arith.Pair) Abort)
  := do
  let i ← Slice.index_usize v 0#usize
  let i1 ← lift (IScalar.hcast .U64 i)
  let i2 ← Slice.index_usize v 1#usize
  let i3 ← lift (IScalar.hcast .U64 i2)
  let shape ←
    gauss.Shape.new (i1, 1#u64) (i3, 1#u64) g.row.level.l g.row.level.k
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        101#u8, 115#u8, 116#u8, 105#u8, 109#u8, 97#u8, 116#u8, 101#u8
        ]))
  let f ← frame.h g.row s
  let s1 ← lift (Array.to_slice g.sid)
  let f1 ← frame.Framed.part f s1
  let label ← frame.Framed.public 64#usize f1
  let (x, good) ← sample.gaussian g.row.level shape key frame.ESTIMATE label
  let b ← ct.open core.core.marker.CopyBool good
  if b
  then
    let i4 := alloc.vec.Vec.len share1.held
    let x1 ←
      share.noisy_sum_loop { start := 0#usize, «end» := i4 } share1.held
        share1.pieces j x
    ok (core.result.Result.Ok x1)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime::estimate::derive]: loop body 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.derive_loop.body
  (g : group.Group) (s : params.Suite) (b : Bool) (b1 : Bool)
  (l : params.Level) (i : Std.U16) (i1 : Std.U16) (a : Array Std.U64 2#usize)
  (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64)
  (i7 : Std.U64) (v : alloc.vec.Vec params.Place) (e : Array Std.I64 7#usize)
  (a1 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.Usize 2#usize) (a3 : Array Std.I64 5#usize)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a7 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (i8 : Std.U16) (w : wipe.Wiped (Array Std.U8 32#usize))
  (v9 : alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (w1 : wipe.Wiped (Array Std.U8 32#usize)) (v10 : alloc.vec.Vec Std.U16)
  (v11 : alloc.vec.Vec (wipe.Wiped arith.Pair))
  (w2 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (v12 : alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U16 × (wipe.Wiped arith.Pair)))) ((core.result.Result Unit Abort) ×
    (wipe.Wiped (Array Std.U8 32#usize)) × (alloc.vec.Vec (Std.U16 ×
    (wipe.Wiped arith.Pair)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none =>
    let i9 ← Array.index_usize g.row.estimate 4#usize
    if i9 != 0#i64
    then
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)) g.row.estimate
          { start := 4#usize, «end» := 6#usize }
      let r ←
        share.noisy_sum
          {
            row :=
              {
                suite := s,
                bound := b,
                wanted := b1,
                level := l,
                t := i,
                n := i1,
                piece := a,
                attempts := i2,
                hidden := i3,
                tilt := i4,
                off := i5,
                filter := i6,
                d := i7,
                places := v,
                estimate := e,
                wide := a1,
                bases := v1,
                modes := a2,
                shape := a3
              },
            pid := a4,
            gid := a5,
            sid := a6,
            ids := v2,
            a := m,
            images := v3,
            pk := v4,
            set := s1,
            «public» := o,
            tr := a7,
            steer := t,
            piece := s2,
            nonce := v5,
            trials := v6,
            blur := v7,
            wide := v8
          }
          {
            i := i8,
            key := w,
            pairs := v9,
            session := w1,
            held := v10,
            pieces := v11,
            seeds := w2,
            estimates := v12
          } i8 w s3
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v13 ← alloc.vec.Vec.push v12 (i8, val)
        ok (done (core.result.Result.Ok (), w, v13))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (done (r1, w, v12))
    else ok (done (core.result.Result.Ok (), w, v12))
  | some m1 =>
    let (j, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U16 ×
        (wipe.Wiped (Array Std.U8 32#usize)))) v9 m1
    let (_, w3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U16 ×
        (wipe.Wiped (Array Std.U8 32#usize)))) v9 m1
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)) g.row.estimate
        { start := 0#usize, «end» := 2#usize }
    let r ←
      share.noisy_sum
        {
          row :=
            {
              suite := s,
              bound := b,
              wanted := b1,
              level := l,
              t := i,
              n := i1,
              piece := a,
              attempts := i2,
              hidden := i3,
              tilt := i4,
              off := i5,
              filter := i6,
              d := i7,
              places := v,
              estimate := e,
              wide := a1,
              bases := v1,
              modes := a2,
              shape := a3
            },
          pid := a4,
          gid := a5,
          sid := a6,
          ids := v2,
          a := m,
          images := v3,
          pk := v4,
          set := s1,
          «public» := o,
          tr := a7,
          steer := t,
          piece := s2,
          nonce := v5,
          trials := v6,
          blur := v7,
          wide := v8
        }
        {
          i := i8,
          key := w,
          pairs := v9,
          session := w1,
          held := v10,
          pieces := v11,
          seeds := w2,
          estimates := v12
        } j w3 s3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v13 ← alloc.vec.Vec.push v12 (j, val)
      ok (cont (iter1, v13))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, w, v12))

/-- [rime::estimate::derive]: loop 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.derive_loop
  (g : group.Group) (iter : core.ops.range.Range Std.Usize) (s : params.Suite)
  (b : Bool) (b1 : Bool) (l : params.Level) (i : Std.U16) (i1 : Std.U16)
  (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64) (v : alloc.vec.Vec params.Place)
  (e : Array Std.I64 7#usize) (a1 : Array Std.U64 4#usize)
  (v1 : alloc.vec.Vec Std.U8) (a2 : Array Std.Usize 2#usize)
  (a3 : Array Std.I64 5#usize) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a7 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (i8 : Std.U16) (w : wipe.Wiped (Array Std.U8 32#usize))
  (v9 : alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (w1 : wipe.Wiped (Array Std.U8 32#usize)) (v10 : alloc.vec.Vec Std.U16)
  (v11 : alloc.vec.Vec (wipe.Wiped arith.Pair))
  (w2 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v12 : alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair))) :
  Result ((core.result.Result Unit Abort) × (wipe.Wiped (Array Std.U8
    32#usize)) × (alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair))))
  := do
  loop
    (fun (iter1, v13) => estimate.derive_loop.body g s b b1 l i i1 a i2 i3 i4
      i5 i6 i7 v e a1 v1 a2 a3 a4 a5 a6 v2 m v3 v4 s1 o a7 t s2 v5 v6 v7 v8 i8
      w v9 w1 v10 v11 w2 iter1 v13)
    (iter, v12)

/-- [rime::estimate::derive]:
    Source: 'rime/src/estimate.rs' -/
def _root_.rime.estimate.derive
  (g : group.Group) (share1 : share.Share) :
  Result ((core.result.Result Unit Abort) × share.Share)
  := do
  let i ← Array.index_usize g.row.estimate 0#usize
  if i != 0#i64
  then
    let i1 := alloc.vec.Vec.len share1.pairs
    let (r, w, v) ←
      estimate.derive_loop g { start := 0#usize, «end» := i1 } g.row.suite
        g.row.bound g.row.wanted g.row.level g.row.t g.row.n g.row.piece
        g.row.attempts g.row.hidden g.row.tilt g.row.off g.row.filter 
        g.row.d g.row.places g.row.estimate g.row.wide g.row.bases g.row.modes
        g.row.shape g.pid g.gid g.sid g.ids g.a g.images g.pk g.set g.public
        g.tr g.steer g.piece g.nonce g.trials g.blur g.wide share1.i 
        share1.key share1.pairs share1.session share1.held share1.pieces
        share1.seeds share1.estimates
    ok (r, { share1 with key := w, estimates := v })
  else
    let i1 ← Array.index_usize g.row.estimate 4#usize
    if i1 != 0#i64
    then
      let a := share1.key
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)) g.row.estimate
          { start := 4#usize, «end» := 6#usize }
      let r ← share.noisy_sum g share1 share1.i a s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v ← alloc.vec.Vec.push share1.estimates (share1.i, val)
        ok (core.result.Result.Ok (), { share1 with estimates := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, share1)
    else ok (core.result.Result.Ok (), share1)

/-- [rime::share::estimated]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.estimated
  (g : group.Group) (share1 : share.Share) :
  Result (core.result.Result share.Share Abort)
  := do
  let i ← Array.index_usize g.row.estimate 2#usize
  if i != 0#i64
  then
    let (r, share2) ← estimate.derive g share1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok share2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        share.Share (core.convert.FromSame Abort) residual
  else
    let i1 ← Array.index_usize g.row.estimate 6#usize
    if i1 != 0#i64
    then
      let (r, share2) ← estimate.derive g share1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok share2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          share.Share (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Ok share1)

/-- [rime::share::image_listed]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.image_listed
  (g : group.Group) (e : arith.Pair) (c : Std.U16) : Result Bool := do
  let w ← arith.image g.a e
  let s := alloc.vec.Vec.deref w
  let s1 ← group.Group.image g c
  arith.equal s s1

/-- [rime::share::least]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.least (a : Std.U16) (b : Std.U16) : Result Std.U16 := do
  if a = 0#u16
  then ok b
  else if b != 0#u16
       then if b < a
            then ok b
            else ok a
       else ok a

/-- [rime::share::wrong_image]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.wrong_image_loop.body
  (g : group.Group) (held : Slice Std.U16)
  (pieces : Slice (wipe.Wiped arith.Pair))
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some m =>
    let w ← Slice.index_usize pieces m
    let i ← Slice.index_usize held m
    let b ← share.image_listed g w i
    if b
    then ok (cont (iter1, failed))
    else
      let i1 ← Slice.index_usize held m
      let i2 ← sets.dealer i1
      let failed1 ← share.least failed i2
      ok (cont (iter1, failed1))

/-- [rime::share::wrong_image]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.wrong_image_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (held : Slice Std.U16) (pieces : Slice (wipe.Wiped arith.Pair))
  (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => share.wrong_image_loop.body g held pieces iter1
      failed1)
    (iter, failed)

/-- [rime::share::wrong_image]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.wrong_image
  (g : group.Group) (held : Slice Std.U16)
  (pieces : Slice (wipe.Wiped arith.Pair)) :
  Result Std.U16
  := do
  let i := Slice.len held
  share.wrong_image_loop { start := 0#usize, «end» := i } g held pieces 0#u16

/-- [rime::share::held_piece]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.held_piece
  (g : group.Group) (seed : Slice Std.U8) (c : Std.U16) :
  Result ((wipe.Wiped arith.Pair) × Bool)
  := do
  let s ← lift (Array.to_slice g.sid)
  let o ← piece.piece g.row g.piece seed s c
  match o with
  | none => let w ← arith.zero g.row.level
            ok (w, false)
  | some e => ok (e, true)

/-- [rime::share::draw_pieces]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.draw_pieces_loop.body
  (g : group.Group) (held : Slice Std.U16) (seeds : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (pieces : alloc.vec.Vec (wipe.Wiped arith.Pair)) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (wipe.Wiped arith.Pair)) × Std.U16) ((alloc.vec.Vec (wipe.Wiped
    arith.Pair)) × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pieces, failed))
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i, «end» := i2 }
    let i3 ← Slice.index_usize held m
    let (e, drawn) ← share.held_piece g s i3
    let failed1 ←
      if drawn
      then ok failed
      else
        do
        let i4 ← Slice.index_usize held m
        let i5 ← sets.dealer i4
        share.least failed i5
    let pieces1 ← alloc.vec.Vec.push pieces e
    ok (cont (iter1, pieces1, failed1))

/-- [rime::share::draw_pieces]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.draw_pieces_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (held : Slice Std.U16) (seeds : Slice Std.U8)
  (pieces : alloc.vec.Vec (wipe.Wiped arith.Pair)) (failed : Std.U16) :
  Result ((alloc.vec.Vec (wipe.Wiped arith.Pair)) × Std.U16)
  := do
  loop
    (fun (iter1, pieces1, failed1) => share.draw_pieces_loop.body g held seeds
      iter1 pieces1 failed1)
    (iter, pieces, failed)

/-- [rime::share::draw_pieces]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.draw_pieces
  (g : group.Group) (held : Slice Std.U16) (seeds : Slice Std.U8) :
  Result ((alloc.vec.Vec (wipe.Wiped arith.Pair)) × Std.U16)
  := do
  let i := Slice.len held
  share.draw_pieces_loop { start := 0#usize, «end» := i } g held seeds
    (alloc.vec.Vec.new (wipe.Wiped arith.Pair)) 0#u16

/-- [rime::share::key_id]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.key_id
  (row : params.Row) (key : Array Std.U8 32#usize) (sid : Slice Std.U8)
  (i : Std.U16) (j : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 105#u8, 100#u8 ]))
  let f ← frame.h row s
  let f1 ← frame.Framed.part f sid
  let label ← frame.Framed.public 64#usize f1
  let out := Array.repeat 64#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i1 ← frame.pair_number i j
  let w ← hash.f key frame.ID i1 1#usize label
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      136#usize)) w 0#usize
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := 64#usize }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
  ok (to_slice_mut_back s3)

/-- [rime::share::pair_listed]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.pair_listed
  (g : group.Group) (i : Std.U16) (j : Std.U16) (key : Array Std.U8 32#usize) :
  Result Bool
  := do
  let s ← lift (Array.to_slice g.sid)
  let a ← share.key_id g.row key s i j
  let s1 ← lift (Array.to_slice a)
  let s2 ← group.Group.key_id g i j
  wipe.same s1 s2

/-- [rime::share::unlisted_pair]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.unlisted_pair_loop.body
  (g : group.Group) (i : Std.U16)
  (pairs : Slice (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some m =>
    let (i1, _) ← Slice.index_usize pairs m
    let (_, w) ← Slice.index_usize pairs m
    let b ← share.pair_listed g i i1 w
    if b
    then ok (cont (iter1, failed))
    else
      let (i2, _) ← Slice.index_usize pairs m
      let failed1 ← share.least failed i2
      ok (cont (iter1, failed1))

/-- [rime::share::unlisted_pair]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.unlisted_pair_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group) (i : Std.U16)
  (pairs : Slice (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => share.unlisted_pair_loop.body g i pairs iter1
      failed1)
    (iter, failed)

/-- [rime::share::unlisted_pair]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.unlisted_pair
  (g : group.Group) (i : Std.U16)
  (pairs : Slice (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize)))) :
  Result Std.U16
  := do
  let i1 := Slice.len pairs
  share.unlisted_pair_loop { start := 0#usize, «end» := i1 } g i pairs 0#u16

/-- [rime::share::other]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.other (i : Std.U16) (a : Std.Usize) : Result Std.U16 := do
  let i1 ← lift (UScalar.cast .U16 a)
  if i1 < i
  then ok (UScalar.cast .U16 a)
  else let i2 ← lift (UScalar.cast .U16 a)
       i2 + 1#u16

/-- [rime::share::pair_keys]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.pair_keys_loop.body
  (i : Std.U16) (secret : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))) (alloc.vec.Vec (Std.U16
    × (wipe.Wiped (Array Std.U8 32#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some a =>
    let i1 ← share.other i a
    let i2 ← 32#usize * a
    let w ← wipe.cut 32#usize secret i2
    let pairs1 ← alloc.vec.Vec.push pairs (i1, w)
    ok (cont (iter1, pairs1))

/-- [rime::share::pair_keys]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.pair_keys_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U16) (secret : Slice Std.U8)
  (pairs : alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize)))) :
  Result (alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  := do
  loop
    (fun (iter1, pairs1) => share.pair_keys_loop.body i secret iter1 pairs1)
    (iter, pairs)

/-- [rime::share::pair_keys]:
    Source: 'rime/src/share.rs' -/
@[reducible]
def _root_.rime.share.pair_keys
  (i : Std.U16) (secret : Slice Std.U8) (count : Std.Usize) :
  Result (alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  := do
  share.pair_keys_loop { start := 1#usize, «end» := count } i secret
    (alloc.vec.Vec.new (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))

/-- [rime::share::own_listed]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.own_listed
  (g : group.Group) (i : Std.U16) (key : Array Std.U8 32#usize) :
  Result Bool
  := do
  let s ← lift (Array.to_slice g.sid)
  let a ← share.key_id g.row key s i i
  let s1 ← lift (Array.to_slice a)
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let i2 ← i1 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) g.ids i2
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := 64#usize }
  wipe.same s1 s2

/-- [rime::share::session_listed]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.session_listed
  (g : group.Group) (i : Std.U16) (session1 : Array Std.U8 32#usize) :
  Result Bool
  := do
  let f ← params.Row.form g.row
  let b ←
    core.cmp.PartialEq.ne.trait_default params.Form.Insts.CoreCmpPartialEqForm
      f params.Form.Open
  if b
  then ok true
  else
    let v ← ext.identity session1
    let w ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let s := alloc.vec.Vec.deref w
    let i1 ← lift (core.convert.num.FromUsizeU16.from i)
    let i2 ← i1 - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) g.ids i2
    let i3 ← 64#usize + params.IDENTITY
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := 64#usize, «end» := i3 }
    wipe.same s s1

/-- [rime::share::root_keys]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.root_keys
  (row : params.Row) (root : Slice Std.U8) :
  Result ((wipe.Wiped (Array Std.U8 32#usize)) × (wipe.Wiped (Array Std.U8
    32#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        114#u8, 111#u8, 111#u8, 116#u8, 47#u8, 107#u8, 101#u8, 121#u8
        ]))
  let f ← frame.h row s
  let f1 ← frame.Framed.part f root
  let both ← frame.Framed.secret 64#usize f1
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) both ()
  let w ← wipe.cut 32#usize s1 0#usize
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) both ()
  let w1 ← wipe.cut 32#usize s2 32#usize
  ok (w, w1)

/-- [rime::share::boxed_keys]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.boxed_keys
  (g : group.Group) (secret : Slice Std.U8) (share1 : share.Share) :
  Result (core.result.Result share.Share Abort)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) secret { «end» := 32#usize }
  let (key, session1) ← share.root_keys g.row s
  let b ← share.session_listed g share1.i session1
  if b
  then
    let b1 ← share.own_listed g share1.i key
    if b1
    then
      let i ← params.Row.keys g.row
      let v ← share.pair_keys share1.i secret i
      let s1 := alloc.vec.Vec.deref v
      let i1 ← share.unlisted_pair g share1.i s1
      let r ← transcript.require i1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok
          { share1 with key := key, pairs := v, session := session1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          share.Share (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Nobody)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime::share::seed_id]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.seed_id
  (row : params.Row) (seed : Slice Std.U8) (sid : Slice Std.U8) (c : Std.U16) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        112#u8, 105#u8, 101#u8, 99#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8
        ]))
  let f ← frame.h row s
  let f1 ← frame.Framed.part f seed
  let f2 ← frame.Framed.part f1 sid
  let f3 ← frame.Framed.word f2 c
  let both ← frame.Framed.secret 96#usize f3
  let out := Array.repeat 64#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) both
      { start := 32#usize }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
  ok (to_slice_mut_back s3)

/-- [rime::share::seed_listed]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.seed_listed
  (g : group.Group) (seed : Slice Std.U8) (c : Std.U16) : Result Bool := do
  let s ← lift (Array.to_slice g.sid)
  let a ← share.seed_id g.row seed s c
  let s1 ← lift (Array.to_slice a)
  let s2 ← group.Group.seed_id g c
  wipe.same s1 s2

/-- [rime::share::unlisted_seed]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.unlisted_seed_loop.body
  (g : group.Group) (held : Slice Std.U16) (seeds : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i, «end» := i2 }
    let i3 ← Slice.index_usize held m
    let b ← share.seed_listed g s i3
    if b
    then ok (cont (iter1, failed))
    else
      let i4 ← Slice.index_usize held m
      let i5 ← sets.dealer i4
      let failed1 ← share.least failed i5
      ok (cont (iter1, failed1))

/-- [rime::share::unlisted_seed]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.unlisted_seed_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (held : Slice Std.U16) (seeds : Slice Std.U8) (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => share.unlisted_seed_loop.body g held seeds iter1
      failed1)
    (iter, failed)

/-- [rime::share::unlisted_seed]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.unlisted_seed
  (g : group.Group) (held : Slice Std.U16) (seeds : Slice Std.U8) :
  Result Std.U16
  := do
  let i := Slice.len held
  share.unlisted_seed_loop { start := 0#usize, «end» := i } g held seeds 0#u16

/-- [rime::share::seeds_of]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.seeds_of_loop.body
  (share1 : share.Share) (list : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let s := alloc.vec.Vec.deref share1.held
    let i ← Slice.index_usize list m
    let «at» ← sets.index s i
    let v := share1.seeds
    let i1 ← 32#usize * «at»
    let i2 ← 32#usize * «at»
    let i3 ← i2 + 32#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i1, «end» := i3 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, v1))

/-- [rime::share::seeds_of]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.seeds_of_loop
  (iter : core.ops.range.Range Std.Usize) (share1 : share.Share)
  (list : Slice Std.U16) (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => share.seeds_of_loop.body share1 list iter1 out1)
    (iter, out)

/-- [rime::share::seeds_of]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.seeds_of
  (share1 : share.Share) (list : Slice Std.U16) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len list
  let i1 ← 32#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len list
  share.seeds_of_loop { start := 0#usize, «end» := i2 } share1 list out

/-- [rime::estimate::pair_key]: loop body 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.pair_key_loop.body
  (v : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (frame1 : frame.Framed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × frame.Framed)
    frame.Framed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done frame1)
  | some m =>
    let i ← 32#usize * m
    let i1 ← 32#usize * m
    let i2 ← i1 + 32#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i, «end» := i2 }
    let frame2 ← frame.Framed.part frame1 s
    ok (cont (iter1, frame2))

/-- [rime::estimate::pair_key]: loop 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.pair_key_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (frame1 : frame.Framed) :
  Result frame.Framed
  := do
  loop
    (fun (iter1, frame2) => estimate.pair_key_loop.body v iter1 frame2)
    (iter, frame1)

/-- [rime::estimate::pair_key]:
    Source: 'rime/src/estimate.rs' -/
def _root_.rime.estimate.pair_key
  (g : group.Group) (share1 : share.Share) (j : Std.U16) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let v ← sets.common g.row.t g.row.n share1.i j
  let s := alloc.vec.Vec.deref v
  let seeds ← share.seeds_of share1 s
  let s1 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 97#u8, 105#u8, 114#u8 ]))
  let f ← frame.h g.row s1
  let s2 ← lift (Array.to_slice g.sid)
  let f1 ← frame.Framed.part f s2
  let i ← share1.i - 1#u16
  let i1 ← 1#u16 <<< i
  let i2 ← j - 1#u16
  let i3 ← 1#u16 <<< i2
  let i4 ← lift (i1 ||| i3)
  let frame1 ← frame.Framed.word f1 i4
  let i5 := alloc.vec.Vec.len seeds
  let i6 ← i5 / 32#usize
  let frame2 ←
    estimate.pair_key_loop { start := 0#usize, «end» := i6 } seeds frame1
  frame.Framed.secret 32#usize frame2

/-- [rime::estimate::keys]: loop body 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop_body]
def _root_.rime.estimate.keys_loop.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (l : params.Level) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (a5 : Array Std.U8 64#usize) (a6 : Array Std.U8 64#usize)
  (a7 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (i8 : Std.U16) (w : wipe.Wiped (Array Std.U8 32#usize))
  (w1 : wipe.Wiped (Array Std.U8 32#usize)) (v9 : alloc.vec.Vec Std.U16)
  (v10 : alloc.vec.Vec (wipe.Wiped arith.Pair))
  (w2 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v11 : alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair)))
  (iter : core.ops.range.Range Std.U16)
  (v12 : alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec (Std.U16
    × (wipe.Wiped (Array Std.U8 32#usize))))) (alloc.vec.Vec (Std.U16 ×
    (wipe.Wiped (Array Std.U8 32#usize)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o1 with
  | none => ok (done v12)
  | some j =>
    if j != i8
    then
      let key ←
        estimate.pair_key
          {
            row :=
              {
                suite := s,
                bound := b,
                wanted := b1,
                level := l,
                t := i,
                n := i1,
                piece := a,
                attempts := i2,
                hidden := i3,
                tilt := i4,
                off := i5,
                filter := i6,
                d := i7,
                places := v,
                estimate := a1,
                wide := a2,
                bases := v1,
                modes := a3,
                shape := a4
              },
            pid := a5,
            gid := a6,
            sid := a7,
            ids := v2,
            a := m,
            images := v3,
            pk := v4,
            set := s1,
            «public» := o,
            tr := a8,
            steer := t,
            piece := s2,
            nonce := v5,
            trials := v6,
            blur := v7,
            wide := v8
          }
          {
            i := i8,
            key := w,
            pairs := v12,
            session := w1,
            held := v9,
            pieces := v10,
            seeds := w2,
            estimates := v11
          } j
      let v13 ← alloc.vec.Vec.push v12 (j, key)
      ok (cont (iter1, v13))
    else ok (cont (iter1, v12))

/-- [rime::estimate::keys]: loop 0:
    Source: 'rime/src/estimate.rs' -/
@[rust_loop]
def _root_.rime.estimate.keys_loop
  (iter : core.ops.range.Range Std.U16) (s : params.Suite) (b : Bool)
  (b1 : Bool) (l : params.Level) (i : Std.U16) (i1 : Std.U16)
  (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64) (v : alloc.vec.Vec params.Place)
  (a1 : Array Std.I64 7#usize) (a2 : Array Std.U64 4#usize)
  (v1 : alloc.vec.Vec Std.U8) (a3 : Array Std.Usize 2#usize)
  (a4 : Array Std.I64 5#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array Std.U8 64#usize) (a7 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (m : mldsa.ring.Matrix)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v4 : alloc.vec.Vec Std.U8) (s1 : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a8 : Array Std.U8 64#usize)
  (t : steer.Table) (s2 : gauss.Shape) (v5 : alloc.vec.Vec gauss.Shape)
  (v6 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v7 : alloc.vec.Vec gauss.Shape) (v8 : alloc.vec.Vec gauss.Shape)
  (i8 : Std.U16) (w : wipe.Wiped (Array Std.U8 32#usize))
  (v9 : alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (w1 : wipe.Wiped (Array Std.U8 32#usize)) (v10 : alloc.vec.Vec Std.U16)
  (v11 : alloc.vec.Vec (wipe.Wiped arith.Pair))
  (w2 : wipe.Wiped (alloc.vec.Vec Std.U8))
  (v12 : alloc.vec.Vec (Std.U16 × (wipe.Wiped arith.Pair))) :
  Result (alloc.vec.Vec (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  := do
  loop
    (fun (iter1, v13) => estimate.keys_loop.body s b b1 l i i1 a i2 i3 i4 i5 i6
      i7 v a1 a2 v1 a3 a4 a5 a6 a7 v2 m v3 v4 s1 o a8 t s2 v5 v6 v7 v8 i8 w w1
      v10 v11 w2 v12 iter1 v13)
    (iter, v9)

/-- [rime::estimate::keys]:
    Source: 'rime/src/estimate.rs' -/
def _root_.rime.estimate.keys
  (g : group.Group) (share1 : share.Share) : Result share.Share := do
  let w ← estimate.pair_key g share1 share1.i
  let i ← g.row.n + 1#u16
  let v ←
    estimate.keys_loop { start := 1#u16, «end» := i } g.row.suite g.row.bound
      g.row.wanted g.row.level g.row.t g.row.n g.row.piece g.row.attempts
      g.row.hidden g.row.tilt g.row.off g.row.filter g.row.d g.row.places
      g.row.estimate g.row.wide g.row.bases g.row.modes g.row.shape g.pid 
      g.gid g.sid g.ids g.a g.images g.pk g.set g.public g.tr g.steer 
      g.piece g.nonce g.trials g.blur g.wide share1.i w share1.pairs
      share1.session share1.held share1.pieces share1.seeds share1.estimates
  ok { share1 with key := w, pairs := v }

/-- [rime::share::seeded_keys]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.seeded_keys
  (g : group.Group) (share1 : share.Share) :
  Result (core.result.Result share.Share Abort)
  := do
  let s := alloc.vec.Vec.deref share1.held
  let v := share1.seeds
  let s1 := alloc.vec.Vec.deref v
  let i ← share.unlisted_seed g s s1
  let r ← transcript.require i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let share2 ← estimate.keys g share1
    ok (core.result.Result.Ok share2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      share.Share (core.convert.FromSame Abort) residual

/-- [rime::share::unkeyed]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.unkeyed
  (row : params.Row) (i : Std.U16) (secret : Slice Std.U8) :
  Result share.Share
  := do
  let a := Array.repeat 32#usize 0#u8
  let w ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 := Array.repeat 32#usize 0#u8
  let w1 ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let v ← sets.held row.t row.n i
  let i1 ← params.Row.keys row
  let i2 ← 32#usize * i1
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) secret
      { start := i2 }
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let w2 ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v1
  ok
    {
      i,
      key := w,
      pairs :=
        (alloc.vec.Vec.new (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize)))),
      session := w1,
      held := v,
      pieces := (alloc.vec.Vec.new (wipe.Wiped arith.Pair)),
      seeds := w2,
      estimates := (alloc.vec.Vec.new (Std.U16 × (wipe.Wiped arith.Pair)))
    }

/-- [rime::share::keyed]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.keyed
  (g : group.Group) (i : Std.U16) (secret : Slice Std.U8) :
  Result (core.result.Result share.Share Abort)
  := do
  let share1 ← share.unkeyed g.row i secret
  let b ← params.Suite.seeded g.row.suite
  if b
  then share.seeded_keys g share1
  else share.boxed_keys g secret share1

/-- [rime::share::load]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.load
  (g : group.Group) (i : Std.U16) (secret : Slice Std.U8) :
  Result (core.result.Result share.Share Abort)
  := do
  let r ← share.keyed g i secret
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val.held
    let v := val.seeds
    let s1 := alloc.vec.Vec.deref v
    let (pieces, failed) ← share.draw_pieces g s s1
    let r1 ← transcript.require failed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref val.held
      let s3 := alloc.vec.Vec.deref pieces
      let i1 ← share.wrong_image g s2 s3
      let r2 ← transcript.require i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let r3 ← share.estimated g { val with pieces }
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let v1 ← sets.sets g.row.n g.row.t
          let s4 := alloc.vec.Vec.deref v1
          let short ← share.short_in_all g.row val1 s4
          let b ← ct.open core.core.marker.CopyBool short
          if b
          then ok (core.result.Result.Ok val1)
          else ok (core.result.Result.Err Abort.KeyCheck)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            share.Share (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          share.Share (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        share.Share (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      share.Share (core.convert.FromSame Abort) residual

/-- [rime::share::open_box]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.open_box
  (seed : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize) (i : Std.U16)
  (boxed : Slice Std.U8) :
  Result (core.result.Result (wipe.Wiped (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i1 := Slice.len boxed
  let len ← i1 - 64#usize
  let s ← lift (Array.to_slice (Array.make 3#usize [ 98#u8, 111#u8, 120#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) boxed
      { start := len }
  let f2 ← frame.Framed.part f1 s2
  let secret ← frame.Framed.stream f2 len
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut secret)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) boxed { «end» := len }
  let s5 ← wipe.xor s3 s4
  let s6 ← lift (Array.to_slice (Array.make 3#usize [ 109#u8, 97#u8, 99#u8 ]))
  let f3 ← frame.hk s6
  let s7 ← lift (Array.to_slice seed)
  let f4 ← frame.Framed.part f3 s7
  let s8 ← lift (Array.to_slice gid)
  let f5 ← frame.Framed.part f4 s8
  let f6 ← frame.Framed.word f5 i
  let v := deref_mut_back s5
  let s9 := alloc.vec.Vec.deref v
  let f7 ← frame.Framed.part f6 s9
  let a ← frame.Framed.public 64#usize f7
  let s10 ← lift (Array.to_slice a)
  let s11 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) boxed
      { start := len }
  let b ← wipe.same s10 s11
  if b
  then ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err Abort.Nobody)

/-- [rime::share::recover]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.recover
  (seed : Array Std.U8 32#usize) (data : Slice Std.U8) :
  Result (core.result.Result (group.Group × share.Share × (Array Std.U8
    64#usize)) Abort)
  := do
  let r ← group.check data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← describe.Description.party_of val.description seed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← lift (core.convert.num.FromUsizeU16.from val1)
      let i1 ← i - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) val.boxes i1
      let s := alloc.vec.Vec.deref v
      let r2 ← share.open_box seed val.g.gid val1 s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s1 := alloc.vec.Vec.deref val2
        let r3 ← share.load val.g val1 s1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i2 ← lift (core.convert.num.FromUsizeU16.from val1)
          let i3 ← i2 - 1#usize
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) val.boxes i3
          let s2 := alloc.vec.Vec.deref v1
          let mac ← share.mac_of s2
          ok (core.result.Result.Ok (val.g, val3, mac))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (group.Group × share.Share × (Array Std.U8 64#usize))
            (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (group.Group × share.Share × (Array Std.U8 64#usize))
          (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (group.Group × share.Share × (Array Std.U8 64#usize))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (group.Group × share.Share × (Array Std.U8 64#usize))
      (core.convert.FromSame Abort) residual

/-- [rime::share::close_box]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.close_box
  (seed : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize) (i : Std.U16)
  (secret : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 109#u8, 97#u8, 99#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice gid)
  let f2 ← frame.Framed.part f1 s2
  let f3 ← frame.Framed.word f2 i
  let f4 ← frame.Framed.part f3 secret
  let mac ← frame.Framed.public 64#usize f4
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ 98#u8, 111#u8, 120#u8 ]))
  let f5 ← frame.hk s3
  let s4 ← lift (Array.to_slice seed)
  let f6 ← frame.Framed.part f5 s4
  let s5 ← lift (Array.to_slice mac)
  let f7 ← frame.Framed.part f6 s5
  let i1 := Slice.len secret
  let w ← frame.Framed.stream f7 i1
  let s6 := alloc.vec.Vec.deref w
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
  let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s8 ← wipe.xor s7 secret
  let out1 := deref_mut_back s8
  let s9 ← lift (Array.to_slice mac)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s9

/-- [rime::share::place_of]: loop body 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop_body]
def _root_.rime.share.place_of_loop.body
  (pairs : Slice (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (j : Std.U16) (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some m =>
    let i := Slice.len pairs
    if «at» = i
    then
      let (i1, _) ← Slice.index_usize pairs m
      if i1 = j
      then ok (cont (iter1, m))
      else ok (cont (iter1, «at»))
    else ok (cont (iter1, «at»))

/-- [rime::share::place_of]: loop 0:
    Source: 'rime/src/share.rs' -/
@[rust_loop]
def _root_.rime.share.place_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (pairs : Slice (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (j : Std.U16) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => share.place_of_loop.body pairs j iter1 at1)
    (iter, «at»)

/-- [rime::share::place_of]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.place_of
  (pairs : Slice (Std.U16 × (wipe.Wiped (Array Std.U8 32#usize))))
  (j : Std.U16) :
  Result Std.Usize
  := do
  let «at» := Slice.len pairs
  let i := Slice.len pairs
  share.place_of_loop { start := 0#usize, «end» := i } pairs j «at»

/-- [rime::share::{rime::share::Share}::pair]:
    Source: 'rime/src/share.rs' -/
def _root_.rime.share.Share.pair
  (self : share.Share) (j : Std.U16) : Result (Array Std.U8 32#usize) := do
  let s := alloc.vec.Vec.deref self.pairs
  let i ← share.place_of s j
  let (_, w) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U16 ×
      (wipe.Wiped (Array Std.U8 32#usize)))) self.pairs i
  ok w

end rime
