-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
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

/-- [rime_wider::share::scale]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.scale (row : params.Row) : Result Std.I64 := do
  let i ← params.Row.lcm row
  i <<< row.grid

/-- [rime_wider::share::SIZE]
    Source: 'rime-wider/src/share.rs' -/
@[global_simps, irreducible]
def _root_.rime_wider.share.SIZE : Result Std.Usize := do
  let i ← params.L + params.K
  256#usize * i

/-- [rime_wider::share::kinds]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.kinds (row : params.Row) : Result Std.Usize := do
  let i ← params.Row.g row
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i row.t
  ok (core.convert.num.FromUsizeU16.from i1)

/-- [rime_wider::share::add_class]: loop body 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.add_class_loop0_loop0.body
  (w : Std.I64) («class» : Slice Std.I64) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let a ← Slice.index_usize x l
    let i ← Array.index_usize a j
    let i1 ← 256#usize * l
    let i2 ← i1 + j
    let i3 ← Slice.index_usize «class» i2
    let i4 ← lift (core.num.I64.wrapping_mul w i3)
    let i5 ← lift (core.num.I64.wrapping_add i i4)
    let (a1, index_mut_back) ← Slice.index_mut_usize x l
    let a2 ← Array.update a1 j i5
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime_wider::share::add_class]: loop 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.add_class_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (w : Std.I64) («class» : Slice Std.I64) (l : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => share.add_class_loop0_loop0.body w «class» l iter1 x1)
    (iter, x)

/-- [rime_wider::share::add_class]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.add_class_loop0.body
  (w : Std.I64) («class» : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let x1 ←
      share.add_class_loop0_loop0 { start := 0#usize, «end» := 256#usize } x w
        «class» l
    ok (cont (iter1, x1))

/-- [rime_wider::share::add_class]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.add_class_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (w : Std.I64) («class» : Slice Std.I64) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => share.add_class_loop0.body w «class» iter1 x1)
    (iter, x)

/-- [rime_wider::share::add_class]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.add_class
  (x : Slice (Array Std.I64 256#usize)) (w : Std.I64) (v : Slice Std.I64)
  («at» : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i ← share.SIZE
  let i1 ← «at» + i
  let «class» ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) v { start := «at», «end» := i1 }
  let i2 ← params.L + params.K
  share.add_class_loop0 { start := 0#usize, «end» := i2 } x w «class»

/-- [rime_wider::share::scaled_share]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.scaled_share_loop.body
  (row : params.Row) («class» : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let i ← params.Row.lcm row
    let i1 ← lift (UScalar.hcast .I64 k)
    let i2 ← i / i1
    let i3 ← k - 1#usize
    let i4 ← share.SIZE
    let i5 ← i3 * i4
    let s1 ← share.add_class s i2 «class» i5
    let v := deref_mut_back s1
    ok (cont (iter1, v))

/-- [rime_wider::share::scaled_share]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.scaled_share_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  («class» : Slice Std.I64)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, x1) => share.scaled_share_loop.body row «class» iter1 x1)
    (iter, x)

/-- [rime_wider::share::scaled_share]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.scaled_share
  (row : params.Row) («class» : Slice Std.I64) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let x ← piece.zero_long
  let i ← share.kinds row
  let i1 ← i + 1#usize
  share.scaled_share_loop { start := 1#usize, «end» := i1 } row «class» x

/-- [rime_wider::share::add_noise]: loop body 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.add_noise_loop0_loop0.body
  (w : Std.I64) (noise : Slice (Array Std.I32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let a ← Slice.index_usize x l
    let i ← Array.index_usize a j
    let a1 ← Slice.index_usize noise l
    let i1 ← Array.index_usize a1 j
    let i2 ← lift (core.convert.num.FromI64I32.from i1)
    let i3 ← lift (core.num.I64.wrapping_mul w i2)
    let i4 ← lift (core.num.I64.wrapping_add i i3)
    let (a2, index_mut_back) ← Slice.index_mut_usize x l
    let a3 ← Array.update a2 j i4
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [rime_wider::share::add_noise]: loop 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.add_noise_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (w : Std.I64) (noise : Slice (Array Std.I32 256#usize)) (l : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => share.add_noise_loop0_loop0.body w noise l iter1 x1)
    (iter, x)

/-- [rime_wider::share::add_noise]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.add_noise_loop0.body
  (w : Std.I64) (noise : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let x1 ←
      share.add_noise_loop0_loop0 { start := 0#usize, «end» := 256#usize } x w
        noise l
    ok (cont (iter1, x1))

/-- [rime_wider::share::add_noise]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.add_noise_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (w : Std.I64) (noise : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, x1) => share.add_noise_loop0.body w noise iter1 x1)
    (iter, x)

/-- [rime_wider::share::add_noise]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.add_noise
  (x : Slice (Array Std.I64 256#usize)) (w : Std.I64)
  (noise : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i ← params.L + params.K
  share.add_noise_loop0 { start := 0#usize, «end» := i } x w noise

/-- [rime_wider::share::group_weight]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.group_weight
  (row : params.Row) (a : Std.Usize) : Result Std.I64 := do
  match row.estimates with
  | params.Estimates.Every _ beta => Array.index_usize beta a
  | params.Estimates.Family _ _ => ok 0#i64

/-- [rime_wider::share::choose]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.choose_loop.body
  (n : Std.I64) (iter : core.ops.range.Range Std.I64) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.I64) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI64 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← n - j
    let i1 ← out * i
    let i2 ← j + 1#i64
    let out1 ← i1 / i2
    ok (cont (iter1, out1))

/-- [rime_wider::share::choose]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.choose_loop
  (iter : core.ops.range.Range Std.I64) (n : Std.I64) (out : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => share.choose_loop.body n iter1 out1)
    (iter, out)

/-- [rime_wider::share::choose]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.choose (n : Std.I64) (k : Std.I64) : Result Std.I64 := do
  if k < 0#i64
  then ok 0#i64
  else
    if k > n
    then ok 0#i64
    else share.choose_loop { start := 0#i64, «end» := k } n 1#i64

/-- [rime_wider::share::weight]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.weight_loop.body
  (g : Std.I64) (s : Std.I64) (beta : Array Std.I64 3#usize) (k : Std.I64)
  (iter : core.ops.range.Range Std.I64) (w : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.I64) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI64 iter
  match o with
  | none => ok (done w)
  | some a =>
    let i ← lift (IScalar.hcast .Usize a)
    let i1 ← Array.index_usize beta i
    let i2 ← k - 1#i64
    let i3 ← share.choose i2 a
    let i4 ← i1 * i3
    let i5 ← g - k
    let i6 ← s - 1#i64
    let i7 ← i6 - a
    let i8 ← share.choose i5 i7
    let i9 ← i4 * i8
    let w1 ← w + i9
    ok (cont (iter1, w1))

/-- [rime_wider::share::weight]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.weight_loop
  (iter : core.ops.range.Range Std.I64) (g : Std.I64) (s : Std.I64)
  (beta : Array Std.I64 3#usize) (k : Std.I64) (w : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, w1) => share.weight_loop.body g s beta k iter1 w1)
    (iter, w)

/-- [rime_wider::share::weight]:
    Source: 'rime-wider/src/share.rs' -/
@[reducible]
def _root_.rime_wider.share.weight
  (g : Std.I64) (s : Std.I64) (beta : Array Std.I64 3#usize) (k : Std.I64) :
  Result Std.I64
  := do
  share.weight_loop { start := 0#i64, «end» := s } g s beta k 0#i64

/-- [rime_wider::share::piece_weight]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.piece_weight (row : params.Row) (k : Std.I64) : Result Std.I64 := do
  match row.estimates with
  | params.Estimates.Every size beta =>
    let i ← params.Row.g row
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ← lift (UScalar.hcast .I64 size)
    share.weight i1 i2 beta k
  | params.Estimates.Family _ _ => ok 0#i64

/-- [rime_wider::share::finish]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.finish_loop0.body
  (row : params.Row) (p : Slice Std.I64)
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
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut acc)
    let i ← lift (UScalar.hcast .I64 k)
    let i1 ← share.piece_weight row i
    let i2 ← k - 1#usize
    let i3 ← share.SIZE
    let i4 ← i2 * i3
    let s1 ← share.add_class s i1 p i4
    let v := deref_mut_back s1
    ok (cont (iter1, v))

/-- [rime_wider::share::finish]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (p : Slice Std.I64)
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, acc1) => share.finish_loop0.body row p iter1 acc1)
    (iter, acc)

/-- [rime_wider::share::finish]: loop body 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.finish_loop1.body
  (row : params.Row) (i : Std.U16) (s : Std.U64)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (iter : core.ops.range.Range Std.Usize)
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
    let (i1, _) ← Slice.index_usize noises m
    let i2 ← lift (i1 &&& s)
    let i3 ← sets.one i
    let i4 ← lift (~~~ i3)
    let i5 ← lift (i2 &&& i4)
    let a ← sets.size i5
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut acc)
    let i6 ← share.group_weight row a
    let (_, w) ← Slice.index_usize noises m
    let s2 := alloc.vec.Vec.deref w
    let s3 ← share.add_noise s1 i6 s2
    let v := deref_mut_back s3
    ok (cont (iter1, v))

/-- [rime_wider::share::finish]: loop 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.finish_loop1
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) (i : Std.U16)
  (s : Std.U64)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, acc1) => share.finish_loop1.body row i s noises iter1 acc1)
    (iter, acc)

/-- [rime_wider::share::finish]: loop body 3:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.finish_loop2_loop0.body
  (lcm : Std.I64) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (rest : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64
    256#usize)))) ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) ×
    (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, acc, rest))
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) acc l
    let i ← Array.index_usize a j
    let i1 ← lcm * i
    let i2 ← params.WEIGHT - 1#u32
    let i3 ← 1#i64 <<< i2
    let i4 ← i1 + i3
    let cut ← i4 >>> params.WEIGHT
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) x l
    let i5 ← Array.index_usize a1 j
    let left ← i5 - cut
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) rest l
    let a3 ← Array.update a2 j left
    let v := index_mut_back a3
    ok (cont (iter1, x, acc, v))

/-- [rime_wider::share::finish]: loop 3:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.finish_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (lcm : Std.I64)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (rest : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) (l : Std.Usize)
  :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, x1, acc1, rest1) => share.finish_loop2_loop0.body lcm l iter1
      x1 acc1 rest1)
    (iter, x, acc, rest)

/-- [rime_wider::share::finish]: loop body 2:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.finish_loop2.body
  (lcm : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (rest : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64
    256#usize)))) ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) ×
    (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, rest))
  | some l =>
    let (x1, acc1, rest1) ←
      share.finish_loop2_loop0 { start := 0#usize, «end» := 256#usize } lcm x
        acc rest l
    ok (cont (iter1, x1, acc1, rest1))

/-- [rime_wider::share::finish]: loop 2:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.finish_loop2
  (iter : core.ops.range.Range Std.Usize) (lcm : Std.I64)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (acc : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (rest : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, x1, acc1, rest1) => share.finish_loop2.body lcm iter1 x1 acc1
      rest1)
    (iter, x, acc, rest)

/-- [rime_wider::share::finish]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.finish
  (row : params.Row) (i : Std.U16) (s : Std.U64) (p : Slice Std.I64)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let lcm ← params.Row.lcm row
  let x ← share.scaled_share row p
  let acc ← piece.zero_long
  let i1 ← share.kinds row
  let i2 ← i1 + 1#usize
  let acc1 ← share.finish_loop0 { start := 1#usize, «end» := i2 } row p acc
  let i3 := Slice.len noises
  let acc2 ←
    share.finish_loop1 { start := 0#usize, «end» := i3 } row i s noises acc1
  let rest ← piece.zero_long
  let i4 ← params.L + params.K
  share.finish_loop2 { start := 0#usize, «end» := i4 } lcm x acc2 rest

/-- [rime_wider::share::add_wide]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.add_wide_loop.body
  (w : Std.I64) (y : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (acc : Slice Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128))
    (Slice Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some c =>
    let i ← lift (core.convert.num.FromI128I64.from w)
    let i1 ← Slice.index_usize y c
    let i2 ← lift (core.convert.num.FromI128I64.from i1)
    let i3 ← i * i2
    let i4 ← Slice.index_usize acc c
    let i5 ← i4 + i3
    let s ← Slice.update acc c i5
    ok (cont (iter1, s))

/-- [rime_wider::share::add_wide]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.add_wide_loop
  (iter : core.ops.range.Range Std.Usize) (acc : Slice Std.I128) (w : Std.I64)
  (y : Slice Std.I64) :
  Result (Slice Std.I128)
  := do
  loop
    (fun (iter1, acc1) => share.add_wide_loop.body w y iter1 acc1)
    (iter, acc)

/-- [rime_wider::share::add_wide]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.add_wide
  (acc : Slice Std.I128) (w : Std.I64) (v : Slice Std.I64) («at» : Std.Usize) :
  Result (Slice Std.I128)
  := do
  let i ← share.SIZE
  let i1 ← «at» + i
  let y ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I64) v { start := «at», «end» := i1 }
  let i2 ← share.SIZE
  share.add_wide_loop { start := 0#usize, «end» := i2 } acc w y

/-- [rime_wider::share::less_means]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.less_means_loop0.body
  (row : params.Row) (s : Std.U64) (held : Slice Std.U64)
  (residuals : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (acc : wipe.Wiped (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.I128))) (wipe.Wiped (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some m =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut acc)
    let i ← params.Row.lcm row
    let i1 ← Slice.index_usize held m
    let i2 ← lift (i1 &&& s)
    let i3 ← core.num.U64.count_ones i2
    let i4 ← lift (UScalar.hcast .I64 i3)
    let i5 ← i / i4
    let i6 ← share.SIZE
    let i7 ← i6 * m
    let s2 ← share.add_wide s1 i5 residuals i7
    let v := deref_mut_back s2
    ok (cont (iter1, v))

/-- [rime_wider::share::less_means]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.less_means_loop0
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) (s : Std.U64)
  (held : Slice Std.U64) (residuals : Slice Std.I64)
  (acc : wipe.Wiped (alloc.vec.Vec Std.I128)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, acc1) => share.less_means_loop0.body row s held residuals
      iter1 acc1)
    (iter, acc)

/-- [rime_wider::share::less_means]: loop body 2:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.less_means_loop1_loop0.body
  (fixed : Std.U32) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (acc : wipe.Wiped (alloc.vec.Vec Std.I128))
  (rest : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    Std.I128)) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))))
    ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec Std.I128)) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64
    256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, acc, rest))
  | some j =>
    let i ← 256#usize * l
    let i1 ← i + j
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) acc
        i1
    let i3 ← fixed - 1#u32
    let i4 ← 1#i128 <<< i3
    let i5 ← i2 + i4
    let mean ← i5 >>> fixed
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) x l
    let i6 ← Array.index_usize a j
    let i7 ← lift (IScalar.cast .I64 mean)
    let left ← i6 - i7
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) rest l
    let a2 ← Array.update a1 j left
    let v := index_mut_back a2
    ok (cont (iter1, x, acc, v))

/-- [rime_wider::share::less_means]: loop 2:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.less_means_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (fixed : Std.U32)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (acc : wipe.Wiped (alloc.vec.Vec Std.I128))
  (rest : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) (l : Std.Usize)
  :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec Std.I128)) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  loop
    (fun (iter1, x1, acc1, rest1) => share.less_means_loop1_loop0.body fixed l
      iter1 x1 acc1 rest1)
    (iter, x, acc, rest)

/-- [rime_wider::share::less_means]: loop body 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.less_means_loop1.body
  (fixed : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (acc : wipe.Wiped (alloc.vec.Vec Std.I128))
  (rest : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    Std.I128)) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))))
    ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, rest))
  | some l =>
    let (x1, acc1, rest1) ←
      share.less_means_loop1_loop0 { start := 0#usize, «end» := 256#usize }
        fixed x acc rest l
    ok (cont (iter1, x1, acc1, rest1))

/-- [rime_wider::share::less_means]: loop 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.less_means_loop1
  (iter : core.ops.range.Range Std.Usize) (fixed : Std.U32)
  (x : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (acc : wipe.Wiped (alloc.vec.Vec Std.I128))
  (rest : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  loop
    (fun (iter1, x1, acc1, rest1) => share.less_means_loop1.body fixed iter1 x1
      acc1 rest1)
    (iter, x, acc, rest)

/-- [rime_wider::share::less_means]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.less_means
  (row : params.Row) (fixed : Std.U32) (s : Std.U64) (held : Slice Std.U64)
  («class» : Slice Std.I64) (residuals : Slice Std.I64) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let x ← share.scaled_share row «class»
  let i ← share.SIZE
  let v ← alloc.vec.from_elem core.clone.CloneI128 0#i128 i
  let acc ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len held
  let acc1 ←
    share.less_means_loop0 { start := 0#usize, «end» := i1 } row s held
      residuals acc
  let rest ← piece.zero_long
  let i2 ← params.L + params.K
  share.less_means_loop1 { start := 0#usize, «end» := i2 } fixed x acc1 rest

/-- [rime_wider::share::finish_family]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.finish_family
  (row : params.Row) (s : Std.U64) (held : Slice Std.U64)
  («class» : Slice Std.I64) (residuals : Slice Std.I64) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  match row.estimates with
  | params.Estimates.Every _ _ =>
    let w ← piece.zero_long
    let w1 ← piece.zero_long
    ok (w, w1)
  | params.Estimates.Family _ fixed =>
    share.less_means row fixed s held «class» residuals

/-- [rime_wider::share::from_classes]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.from_classes
  (row : params.Row) (i : Std.U16) (s : Std.U64) (held : Slice Std.U64)
  («class» : Slice Std.I64)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (residuals : Slice Std.I64) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let b ← core.slice.Slice.is_empty residuals
  if b
  then share.finish row i s «class» noises
  else share.finish_family row s held «class» residuals

/-- [rime_wider::share::move_rows]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.move_rows_loop.body
  (sums : Slice Std.I64) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some bk =>
    let i ← share.SIZE
    let i1 ← bk * i
    let i2 ← 256#usize * l
    let i3 ← i1 + i2
    let i4 ← share.SIZE
    let i5 ← bk * i4
    let i6 ← l + 1#usize
    let i7 ← 256#usize * i6
    let i8 ← i5 + i7
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) out
        { start := i3, «end» := i8 }
    let i9 ← bk * 256#usize
    let i10 ← bk + 1#usize
    let i11 ← i10 * 256#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) sums { start := i9, «end» := i11 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI64 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [rime_wider::share::move_rows]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.move_rows_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I64)
  (sums : Slice Std.I64) (l : Std.Usize) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, out1) => share.move_rows_loop.body sums l iter1 out1)
    (iter, out)

/-- [rime_wider::share::move_rows]:
    Source: 'rime-wider/src/share.rs' -/
@[reducible]
def _root_.rime_wider.share.move_rows
  (out : Slice Std.I64) (sums : Slice Std.I64) (count : Std.Usize)
  (l : Std.Usize) :
  Result (Slice Std.I64)
  := do
  share.move_rows_loop { start := 0#usize, «end» := count } out sums l

/-- [rime_wider::share::add_row]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.add_row_loop.body
  (piece1 : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ← Slice.index_usize sum c
    let i1 ← Slice.index_usize piece1 c
    let i2 ← lift (core.convert.num.FromI64I32.from i1)
    let i3 ← lift (core.num.I64.wrapping_add i i2)
    let s ← Slice.update sum c i3
    ok (cont (iter1, s))

/-- [rime_wider::share::add_row]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.I64)
  (piece1 : Slice Std.I32) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sum1) => share.add_row_loop.body piece1 iter1 sum1)
    (iter, sum)

/-- [rime_wider::share::add_row]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.add_row
  (sums : Slice Std.I64) («at» : Std.Usize) (pieces : Slice Std.I32)
  («from» : Std.Usize) :
  Result (Slice Std.I64)
  := do
  let i ← «at» + 256#usize
  let (sum, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.I64) sums
      { start := «at», «end» := i }
  let i1 ← «from» + 256#usize
  let piece1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I32) pieces { start := «from», «end» := i1 }
  let sum1 ←
    share.add_row_loop { start := 0#usize, «end» := 256#usize } sum piece1
  ok (index_mut_back sum1)

/-- [rime_wider::share::add_rows]: loop body 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.add_rows_loop0_loop0.body
  (place : Slice Std.Usize) (count : Std.Usize) (pieces : Slice Std.I32)
  (l : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some b =>
    let i ← m * count
    let i1 ← i + b
    let i2 ← Slice.index_usize place i1
    let i3 ← share.SIZE
    let i4 ← i3 * m
    let i5 ← 256#usize * l
    let i6 ← i4 + i5
    let sums1 ← share.add_row sums i2 pieces i6
    ok (cont (iter1, sums1))

/-- [rime_wider::share::add_rows]: loop 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.add_rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64)
  (place : Slice Std.Usize) (count : Std.Usize) (pieces : Slice Std.I32)
  (l : Std.Usize) (m : Std.Usize) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sums1) => share.add_rows_loop0_loop0.body place count pieces l
      m iter1 sums1)
    (iter, sums)

/-- [rime_wider::share::add_rows]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.add_rows_loop0.body
  (place : Slice Std.Usize) (count : Std.Usize) (pieces : Slice Std.I32)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some m =>
    let sums1 ←
      share.add_rows_loop0_loop0 { start := 0#usize, «end» := count } sums
        place count pieces l m
    ok (cont (iter1, sums1))

/-- [rime_wider::share::add_rows]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.add_rows_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I64)
  (place : Slice Std.Usize) (count : Std.Usize) (pieces : Slice Std.I32)
  (l : Std.Usize) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sums1) => share.add_rows_loop0.body place count pieces l iter1
      sums1)
    (iter, sums)

/-- [rime_wider::share::add_rows]:
    Source: 'rime-wider/src/share.rs' -/
@[reducible]
def _root_.rime_wider.share.add_rows
  (sums : Slice Std.I64) (place : Slice Std.Usize) (count : Std.Usize)
  (held : Std.Usize) (pieces : Slice Std.I32) (l : Std.Usize) :
  Result (Slice Std.I64)
  := do
  share.add_rows_loop0 { start := 0#usize, «end» := held } sums place count
    pieces l

/-- [rime_wider::share::clear]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.clear_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c => let s ← Slice.update v c 0#i64
              ok (cont (iter1, s))

/-- [rime_wider::share::clear]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.clear_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, v1) => share.clear_loop.body iter1 v1)
    (iter, v)

/-- [rime_wider::share::clear]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.clear (v : Slice Std.I64) : Result (Slice Std.I64) := do
  let i := Slice.len v
  share.clear_loop { start := 0#usize, «end» := i } v

/-- [rime_wider::share::places]: loop body 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.places_loop0_loop0.body
  (g : Std.Usize) (list : Slice Std.U64) (held : Slice Std.U64)
  (count : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (place : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some b =>
    let i ← Slice.index_usize held m
    let i1 ← Slice.index_usize list b
    let i2 ← lift (i &&& i1)
    let i3 ← core.num.U64.count_ones i2
    let k ← lift (UScalar.cast .Usize i3)
    let i4 ← b * g
    let i5 ← i4 + k
    let i6 ← i5 - 1#usize
    let «at» ← i6 * 256#usize
    let i7 ← m * count
    let i8 ← i7 + b
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        place i8
    let place1 := index_mut_back «at»
    ok (cont (iter1, place1))

/-- [rime_wider::share::places]: loop 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.places_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize)
  (list : Slice Std.U64) (held : Slice Std.U64) (count : Std.Usize)
  (place : alloc.vec.Vec Std.Usize) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, place1) => share.places_loop0_loop0.body g list held count m
      iter1 place1)
    (iter, place)

/-- [rime_wider::share::places]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.places_loop0.body
  (g : Std.Usize) (list : Slice Std.U64) (held : Slice Std.U64)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (place : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some m =>
    let place1 ←
      share.places_loop0_loop0 { start := 0#usize, «end» := count } g list held
        count place m
    ok (cont (iter1, place1))

/-- [rime_wider::share::places]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.places_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize)
  (list : Slice Std.U64) (held : Slice Std.U64) (count : Std.Usize)
  (place : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, place1) => share.places_loop0.body g list held count iter1
      place1)
    (iter, place)

/-- [rime_wider::share::places]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.places
  (g : Std.Usize) (list : Slice Std.U64) (held : Slice Std.U64) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let count := Slice.len list
  let i := Slice.len held
  let i1 ← i * count
  let place ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i1
  let i2 := Slice.len held
  share.places_loop0 { start := 0#usize, «end» := i2 } g list held count place

/-- [rime_wider::share::classes]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.classes_loop.body
  (held : Slice Std.U64) (pieces : Slice Std.I32) (g : Std.Usize)
  (count : Std.Usize) (place : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.I64))
  (sums : wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.I64)) × (wipe.Wiped (alloc.vec.Vec Std.I64)))
    (wipe.Wiped (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let s1 ← share.clear s
    let v := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s3 := alloc.vec.Vec.deref place
    let i := Slice.len held
    let s4 ← share.add_rows s2 s3 count i pieces l
    let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out)
    let v1 := deref_mut_back1 s4
    let s6 := alloc.vec.Vec.deref v1
    let i1 ← count * g
    let s7 ← share.move_rows s5 s6 i1 l
    let v2 := deref_mut_back2 s7
    ok (cont (iter1, v2, v1))

/-- [rime_wider::share::classes]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.classes_loop
  (iter : core.ops.range.Range Std.Usize) (held : Slice Std.U64)
  (pieces : Slice Std.I32) (g : Std.Usize) (count : Std.Usize)
  (place : alloc.vec.Vec Std.Usize) (out : wipe.Wiped (alloc.vec.Vec Std.I64))
  (sums : wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, out1, sums1) => share.classes_loop.body held pieces g count
      place iter1 out1 sums1)
    (iter, out, sums)

/-- [rime_wider::share::classes]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.classes
  (row : params.Row) (list : Slice Std.U64) (held : Slice Std.U64)
  (pieces : Slice Std.I32) :
  Result (wipe.Wiped (alloc.vec.Vec Std.I64))
  := do
  let g ← share.kinds row
  let count := Slice.len list
  let place ← share.places g list held
  let i ← count * g
  let i1 ← share.SIZE
  let i2 ← i * i1
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i2
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 ← count * g
  let i4 ← i3 * 256#usize
  let v1 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i4
  let sums ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) v1
  let i5 ← params.L + params.K
  share.classes_loop { start := 0#usize, «end» := i5 } held pieces g count
    place out sums

/-- [rime_wider::share::shares_and_rests]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.shares_and_rests_loop.body
  (row : params.Row) (i : Std.U16) (list : Slice Std.U64)
  (held : Slice Std.U64)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (residuals : Slice Std.I64) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (p : wipe.Wiped (alloc.vec.Vec Std.I64))
  (out : alloc.vec.Vec ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec ((wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64
    256#usize)))))) (alloc.vec.Vec ((wipe.Wiped (alloc.vec.Vec (Array Std.I64
    256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i1 ← b * g
    let i2 ← share.SIZE
    let i3 ← i1 * i2
    let i4 ← b + 1#usize
    let i5 ← i4 * g
    let i6 ← share.SIZE
    let i7 ← i5 * i6
    let «class» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
        p { start := i3, «end» := i7 }
    let i8 ← Slice.index_usize list b
    let p1 ← share.from_classes row i i8 held «class» noises residuals
    let out1 ← alloc.vec.Vec.push out p1
    ok (cont (iter1, p, out1))

/-- [rime_wider::share::shares_and_rests]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.shares_and_rests_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) (i : Std.U16)
  (list : Slice Std.U64) (held : Slice Std.U64)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (residuals : Slice Std.I64)
  (p : wipe.Wiped (alloc.vec.Vec Std.I64)) (g : Std.Usize)
  (out : alloc.vec.Vec ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))))) :
  Result (alloc.vec.Vec ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
    × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  loop
    (fun (iter1, p1, out1) => share.shares_and_rests_loop.body row i list held
      noises residuals g iter1 p1 out1)
    (iter, p, out)

/-- [rime_wider::share::shares_and_rests]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.shares_and_rests
  (row : params.Row) (i : Std.U16) (list : Slice Std.U64)
  (held : Slice Std.U64) (pieces : Slice Std.I32)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (residuals : Slice Std.I64) :
  Result (alloc.vec.Vec ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
    × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))))
  := do
  let p ← share.classes row list held pieces
  let g ← share.kinds row
  let i1 := Slice.len list
  let out :=
    alloc.vec.Vec.with_capacity ((wipe.Wiped (alloc.vec.Vec (Array Std.I64
      256#usize))) × (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))) i1
  let i2 := Slice.len list
  share.shares_and_rests_loop { start := 0#usize, «end» := i2 } row i list held
    noises residuals p g out

/-- [rime_wider::share::mean]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.mean_loop0.body
  (weights : Slice Std.I64) (estimates : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (acc : wipe.Wiped (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.I128))) (wipe.Wiped (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some g =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut acc)
    let i ← Slice.index_usize weights g
    let i1 ← share.SIZE
    let i2 ← g * i1
    let s1 ← share.add_wide s i estimates i2
    let v := deref_mut_back s1
    ok (cont (iter1, v))

/-- [rime_wider::share::mean]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.mean_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.I64)
  (estimates : Slice Std.I64) (acc : wipe.Wiped (alloc.vec.Vec Std.I128)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, acc1) => share.mean_loop0.body weights estimates iter1 acc1)
    (iter, acc)

/-- [rime_wider::share::mean]: loop body 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.mean_loop1.body
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.I64) (acc : wipe.Wiped (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64) ×
    (wipe.Wiped (alloc.vec.Vec Std.I128))) (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) acc
        c
    let i1 ← «at» + c
    let i2 ← lift (IScalar.cast .I64 i)
    let s ← Slice.update out i1 i2
    ok (cont (iter1, s, acc))

/-- [rime_wider::share::mean]: loop 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.mean_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I64)
  («at» : Std.Usize) (acc : wipe.Wiped (alloc.vec.Vec Std.I128)) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, out1, acc1) => share.mean_loop1.body «at» iter1 out1 acc1)
    (iter, out, acc)

/-- [rime_wider::share::mean]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.mean
  (out : Slice Std.I64) («at» : Std.Usize) (weights : Slice Std.I64)
  (estimates : Slice Std.I64) :
  Result (Slice Std.I64)
  := do
  let i ← share.SIZE
  let v ← alloc.vec.from_elem core.clone.CloneI128 0#i128 i
  let acc ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len weights
  let acc1 ←
    share.mean_loop0 { start := 0#usize, «end» := i1 } weights estimates acc
  let i2 ← share.SIZE
  share.mean_loop1 { start := 0#usize, «end» := i2 } out «at» acc1

/-- [rime_wider::share::add_piece]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.add_piece_loop.body
  («at» : Std.Usize) (pieces : Slice Std.I32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← «from» + c
    let i1 ← Slice.index_usize pieces i
    let i2 ← lift (core.convert.num.FromI64I32.from i1)
    let i3 ← «at» + c
    let i4 ← Slice.index_usize out i3
    let i5 ← i4 + i2
    let s ← Slice.update out i3 i5
    ok (cont (iter1, s))

/-- [rime_wider::share::add_piece]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.add_piece_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I64)
  («at» : Std.Usize) (pieces : Slice Std.I32) («from» : Std.Usize) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, out1) => share.add_piece_loop.body «at» pieces «from» iter1
      out1)
    (iter, out)

/-- [rime_wider::share::add_piece]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.add_piece
  (out : Slice Std.I64) («at» : Std.Usize) (pieces : Slice Std.I32)
  («from» : Std.Usize) :
  Result (Slice Std.I64)
  := do
  let i ← share.SIZE
  share.add_piece_loop { start := 0#usize, «end» := i } out «at» pieces «from»

/-- [rime_wider::share::estimate]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.estimate_loop0.body
  («at» : Std.Usize) (noise : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c / 256#usize
    let i1 ← c % 256#usize
    let a ← Slice.index_usize noise i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (core.convert.num.FromI64I32.from i2)
    let i4 ← «at» + c
    let s ← Slice.update out i4 i3
    ok (cont (iter1, s))

/-- [rime_wider::share::estimate]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.estimate_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I64)
  («at» : Std.Usize) (noise : Slice (Array Std.I32 256#usize)) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, out1) => share.estimate_loop0.body «at» noise iter1 out1)
    (iter, out)

/-- [rime_wider::share::estimate]: loop body 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.estimate_loop1.body
  («at» : Std.Usize) (group1 : Std.U64) (held : Slice Std.U64)
  (pieces : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← Slice.index_usize held m
    let i1 ← lift (i &&& group1)
    if i1 = group1
    then
      let i2 ← share.SIZE
      let i3 ← i2 * m
      let out1 ← share.add_piece out «at» pieces i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_wider::share::estimate]: loop 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.estimate_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.I64)
  («at» : Std.Usize) (group1 : Std.U64) (held : Slice Std.U64)
  (pieces : Slice Std.I32) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, out1) => share.estimate_loop1.body «at» group1 held pieces
      iter1 out1)
    (iter, out)

/-- [rime_wider::share::estimate]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.estimate
  (out : Slice Std.I64) («at» : Std.Usize) (group1 : Std.U64)
  (noise : Slice (Array Std.I32 256#usize)) (held : Slice Std.U64)
  (pieces : Slice Std.I32) :
  Result (Slice Std.I64)
  := do
  let i ← share.SIZE
  let out1 ←
    share.estimate_loop0 { start := 0#usize, «end» := i } out «at» noise
  let i1 := Slice.len held
  share.estimate_loop1 { start := 0#usize, «end» := i1 } out1 «at» group1 held
    pieces

/-- [rime_wider::share::residuals]: loop body 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.residuals_loop0.body
  (held : Slice Std.U64) (pieces : Slice Std.I32)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (iter : core.ops.range.Range Std.Usize)
  (estimates : wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.I64))) (wipe.Wiped (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done estimates)
  | some g =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut estimates)
    let i ← share.SIZE
    let i1 ← g * i
    let (i2, _) ← Slice.index_usize noises g
    let (_, w) ← Slice.index_usize noises g
    let s1 := alloc.vec.Vec.deref w
    let s2 ← share.estimate s i1 i2 s1 held pieces
    let v := deref_mut_back s2
    ok (cont (iter1, v))

/-- [rime_wider::share::residuals]: loop 0:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.residuals_loop0
  (iter : core.ops.range.Range Std.Usize) (held : Slice Std.U64)
  (pieces : Slice Std.I32)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (estimates : wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, estimates1) => share.residuals_loop0.body held pieces noises
      iter1 estimates1)
    (iter, estimates)

/-- [rime_wider::share::residuals]: loop body 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop_body]
def _root_.rime_wider.share.residuals_loop1.body
  (weights : Slice Std.I64) (ng : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (estimates : wipe.Wiped (alloc.vec.Vec Std.I64))
  (out : wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.I64)) × (wipe.Wiped (alloc.vec.Vec Std.I64)))
    (wipe.Wiped (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i ← share.SIZE
    let i1 ← i * m
    let i2 ← m * ng
    let i3 ← m + 1#usize
    let i4 ← i3 * ng
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) weights { start := i2, «end» := i4 }
    let s2 := alloc.vec.Vec.deref estimates
    let s3 ← share.mean s i1 s1 s2
    let v := deref_mut_back s3
    ok (cont (iter1, estimates, v))

/-- [rime_wider::share::residuals]: loop 1:
    Source: 'rime-wider/src/share.rs' -/
@[rust_loop]
def _root_.rime_wider.share.residuals_loop1
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.I64)
  (ng : Std.Usize) (estimates : wipe.Wiped (alloc.vec.Vec Std.I64))
  (out : wipe.Wiped (alloc.vec.Vec Std.I64)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, estimates1, out1) => share.residuals_loop1.body weights ng
      iter1 estimates1 out1)
    (iter, estimates, out)

/-- [rime_wider::share::residuals]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.residuals
  (held : Slice Std.U64) (pieces : Slice Std.I32)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (weights : Slice Std.I64) :
  Result (wipe.Wiped (alloc.vec.Vec Std.I64))
  := do
  let np := Slice.len held
  let ng := Slice.len noises
  let i ← share.SIZE
  let i1 ← ng * i
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i1
  let estimates ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) v
  let estimates1 ←
    share.residuals_loop0 { start := 0#usize, «end» := ng } held pieces noises
      estimates
  let i2 ← share.SIZE
  let i3 ← np * i2
  let v1 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i3
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) v1
  share.residuals_loop1 { start := 0#usize, «end» := np } weights ng estimates1
    out

/-- [rime_wider::share::share_and_rest]:
    Source: 'rime-wider/src/share.rs' -/
def _root_.rime_wider.share.share_and_rest
  (row : params.Row) (i : Std.U16) (s : Std.U64) (held : Slice Std.U64)
  (pieces : Slice Std.I32)
  (noises : Slice (Std.U64 × (wipe.Wiped (alloc.vec.Vec (Array Std.I32
  256#usize))))) (residuals : Slice Std.I64) :
  Result ((wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let p ← share.classes row s1 held pieces
  let s2 := alloc.vec.Vec.deref p
  share.from_classes row i s held s2 noises residuals

end rime_wider
