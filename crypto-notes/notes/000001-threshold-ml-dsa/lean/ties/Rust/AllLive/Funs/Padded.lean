-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
import Rust.AllLive.Funs.CoreSrcSliceCmp
import Rust.AllLive.Funs.Pack
import Rust.AllLive.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::padded::add_poly]: loop body 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop_body]
def _root_.all_live.padded.add_poly_loop.body
  (sign : Std.U32) (x : Array Std.U32 256#usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize sum i
    let i2 ← Array.index_usize x i
    let i3 ← lift (core.num.U32.wrapping_mul sign i2)
    let i4 ← lift (core.num.U32.wrapping_add i1 i3)
    let i5 ← 1#u32 <<< bits
    let i6 ← i5 - 1#u32
    let i7 ← lift (i4 &&& i6)
    let a ← Array.update sum i i7
    ok (cont (iter1, a))

/-- [all_live::padded::add_poly]: loop 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop]
def _root_.all_live.padded.add_poly_loop
  (iter : core.ops.range.Range Std.Usize) (sign : Std.U32)
  (x : Array Std.U32 256#usize) (bits : Std.U32)
  (sum : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => padded.add_poly_loop.body sign x bits iter1 sum1)
    (iter, sum)

/-- [all_live::padded::add_poly]:
    Source: 'all-live/src/padded.rs' -/
@[reducible]
def _root_.all_live.padded.add_poly
  (sign : Std.U32) (x : Array Std.U32 256#usize) (bits : Std.U32)
  (sum : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  padded.add_poly_loop { start := 0#usize, «end» := 256#usize } sign x bits sum

/-- [all_live::padded::add]: loop body 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop_body]
def _root_.all_live.padded.add_loop.body
  (x : Slice (Array Std.U32 256#usize)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let a ← Slice.index_usize x l
    let (a1, index_mut_back) ← Slice.index_mut_usize sum l
    let a2 ← padded.add_poly 1#u32 a bits a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [all_live::padded::add]: loop 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop]
def _root_.all_live.padded.add_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (bits : Std.U32) (sum : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => padded.add_loop.body x bits iter1 sum1)
    (iter, sum)

/-- [all_live::padded::add]:
    Source: 'all-live/src/padded.rs' -/
def _root_.all_live.padded.add
  (x : Slice (Array Std.U32 256#usize)) (bits : Std.U32)
  (sum : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len x
  padded.add_loop { start := 0#usize, «end» := i } x bits sum

/-- [all_live::padded::unopened]: loop body 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop_body]
def _root_.all_live.padded.unopened_loop.body
  (a : Array Std.U8 64#usize) (digests : Slice Std.U8) (seeds : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (first : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some j =>
    let i ← lift (UScalar.cast .U16 j)
    let i1 ← i + 1#u16
    let i2 ← 48#usize * j
    let i3 ← 48#usize * j
    let i4 ← i3 + 48#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i2, «end» := i4 }
    let digest ← hash.commit a i1 s
    if first = 0#u16
    then
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) digest ()
      let i5 ← 64#usize * j
      let i6 ← 64#usize * j
      let i7 ← i6 + 64#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) digests
          { start := i5, «end» := i7 }
      let b ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s1 s2
      if b
      then
        let i8 ← lift (UScalar.cast .U16 j)
        let first1 ← i8 + 1#u16
        ok (cont (iter1, first1))
      else ok (cont (iter1, first))
    else ok (cont (iter1, first))

/-- [all_live::padded::unopened]: loop 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop]
def _root_.all_live.padded.unopened_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (digests : Slice Std.U8) (seeds : Slice Std.U8) (first : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, first1) => padded.unopened_loop.body a digests seeds iter1
      first1)
    (iter, first)

/-- [all_live::padded::unopened]:
    Source: 'all-live/src/padded.rs' -/
def _root_.all_live.padded.unopened
  (g : group.Group) (digests : Slice Std.U8) (seeds : Slice Std.U8) :
  Result Std.U16
  := do
  let i ← params.Row.parties g.row
  padded.unopened_loop { start := 0#usize, «end» := i } g.gid digests seeds
    0#u16

/-- [all_live::padded::middle]: loop body 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop_body]
def _root_.all_live.padded.middle_loop.body
  (bits : Std.U32) (n : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← lift (core.convert.num.FromU64U32.from i1)
    let i3 ← 2#u64 * i2
    let i4 ← i3 + n
    let i5 ← lift (core.convert.num.FromU64U32.from mldsa.ring.Q)
    let i6 ← i4 * i5
    let i7 ← bits + 1#u32
    let i8 ← i6 >>> i7
    let i9 ← lift (core.convert.num.FromU64U32.from mldsa.ring.Q)
    let i10 ← i8 % i9
    let i11 ← lift (UScalar.cast .U32 i10)
    let a ← Array.update x i i11
    ok (cont (iter1, a))

/-- [all_live::padded::middle]: loop 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop]
def _root_.all_live.padded.middle_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32) (n : Std.U64)
  (x : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, x1) => padded.middle_loop.body bits n iter1 x1)
    (iter, x)

/-- [all_live::padded::middle]:
    Source: 'all-live/src/padded.rs' -/
@[reducible]
def _root_.all_live.padded.middle
  (bits : Std.U32) (n : Std.U64) (x : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  padded.middle_loop { start := 0#usize, «end» := 256#usize } bits n x

/-- [all_live::padded::subtract]: loop body 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop_body]
def _root_.all_live.padded.subtract_loop.body
  (x : Slice (Array Std.U32 256#usize)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let a ← Slice.index_usize x l
    let (a1, index_mut_back) ← Slice.index_mut_usize sum l
    let a2 ← padded.add_poly core.num.U32.MAX a bits a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [all_live::padded::subtract]: loop 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop]
def _root_.all_live.padded.subtract_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U32 256#usize))
  (bits : Std.U32) (sum : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => padded.subtract_loop.body x bits iter1 sum1)
    (iter, sum)

/-- [all_live::padded::subtract]:
    Source: 'all-live/src/padded.rs' -/
def _root_.all_live.padded.subtract
  (x : Slice (Array Std.U32 256#usize)) (bits : Std.U32)
  (sum : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := Slice.len x
  padded.subtract_loop { start := 0#usize, «end» := i } x bits sum

/-- [all_live::padded::open]: loop body 1:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop_body]
def _root_.all_live.padded.open_loop0_loop0.body
  (g : group.Group) (a : Array Std.U8 64#usize) (seeds : Slice Std.U8)
  (first : Std.Usize) (len : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some m =>
    let i ← lift (UScalar.cast .U16 j)
    let i1 ← i + 1#u16
    let i2 ← 48#usize * j
    let i3 ← 48#usize * j
    let i4 ← i3 + 48#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i2, «end» := i4 }
    let i5 ← first + m
    let i6 ← lift (UScalar.cast .U16 i5)
    let pad ← hash.commit_pad a i1 s i6 len
    let s1 := alloc.vec.Vec.deref pad
    let v ← pack.take s1 g.row.bits params.K
    let s2 := alloc.vec.Vec.deref v
    let i7 ← params.K * m
    let i8 ← m + 1#usize
    let i9 ← params.K * i8
    let (s3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 256#usize)) w { start := i7, «end» := i9 }
    let s4 ← padded.subtract s2 g.row.bits s3
    let w1 := index_mut_back s4
    ok (cont (iter1, w1))

/-- [all_live::padded::open]: loop 1:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop]
def _root_.all_live.padded.open_loop0_loop0
  (g : group.Group) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 64#usize) (seeds : Slice Std.U8) (first : Std.Usize)
  (len : Std.Usize) (w : alloc.vec.Vec (Array Std.U32 256#usize))
  (j : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w1) => padded.open_loop0_loop0.body g a seeds first len j
      iter1 w1)
    (iter, w)

/-- [all_live::padded::open]: loop body 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop_body]
def _root_.all_live.padded.open_loop0.body
  (g : group.Group) (a : Array Std.U8 64#usize) (seeds : Slice Std.U8)
  (first : Std.Usize) (count : Std.Usize) (len : Std.Usize)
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
    let w1 ←
      padded.open_loop0_loop0 g { start := 0#usize, «end» := count } a seeds
        first len w j
    ok (cont (iter1, w1))

/-- [all_live::padded::open]: loop 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop]
def _root_.all_live.padded.open_loop0
  (g : group.Group) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 64#usize) (seeds : Slice Std.U8) (first : Std.Usize)
  (count : Std.Usize) (len : Std.Usize)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w1) => padded.open_loop0.body g a seeds first count len iter1
      w1)
    (iter, w)

/-- [all_live::padded::open]: loop body 2:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop_body]
def _root_.all_live.padded.open_loop1.body
  (g : group.Group) (i : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some l =>
    let i1 ← core.convert.IntoFrom.into core.convert.FromU64U16 i
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) w l
    let a1 ← padded.middle g.row.bits i1 a
    let w1 := index_mut_back a1
    ok (cont (iter1, w1))

/-- [all_live::padded::open]: loop 2:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop]
def _root_.all_live.padded.open_loop1
  (g : group.Group) (iter : core.ops.range.Range Std.Usize) (i : Std.U16)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w1) => padded.open_loop1.body g i iter1 w1)
    (iter, w)

/-- [all_live::padded::open]:
    Source: 'all-live/src/padded.rs' -/
def _root_.all_live.padded.open
  (g : group.Group) (sum : Slice Std.U8) (seeds : Slice Std.U8)
  (first : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let len ← params.Row.padded_len g.row
  let i ← len * first
  let i1 ← first + count
  let i2 ← len * i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) sum { start := i, «end» := i2 }
  let i3 ← params.K * count
  let w ← pack.take s g.row.bits i3
  let i4 ← params.Row.parties g.row
  let w1 ←
    padded.open_loop0 g { start := 0#usize, «end» := i4 } g.gid seeds first
      count len w
  let i5 := alloc.vec.Vec.len w1
  padded.open_loop1 g { start := 0#usize, «end» := i5 } g.row.n w1

/-- [all_live::padded::high]: loop body 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop_body]
def _root_.all_live.padded.high_loop.body
  (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (w : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let i1 ← Array.index_usize w i
    let i2 ← Array.index_usize w i
    let i3 ← i2 >>> 10#i32
    let i4 ← lift (core.num.U32.wrapping_add i1 i3)
    let i5 ← 23#u32 - bits
    let i6 ← i4 >>> i5
    let a ← Array.update w i i6
    ok (cont (iter1, a))

/-- [all_live::padded::high]: loop 0:
    Source: 'all-live/src/padded.rs' -/
@[rust_loop]
def _root_.all_live.padded.high_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (w : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, w1) => padded.high_loop.body bits iter1 w1)
    (iter, w)

/-- [all_live::padded::high]:
    Source: 'all-live/src/padded.rs' -/
@[reducible]
def _root_.all_live.padded.high
  (bits : Std.U32) (w : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  padded.high_loop { start := 0#usize, «end» := 256#usize } bits w

end all_live
