-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
import Rust.AllLive.Funs.Params
import Rust.AllLive.Funs.Wipe
import Rust.AllLive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::piece::beyond]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.beyond_loop.body
  (v : Slice (Array Std.I32 256#usize)) (bound : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (out : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize v i
    let x ← Array.index_usize a i1
    let i2 ← lift (core.num.I32.wrapping_sub bound x)
    let i3 ← lift (core.num.I32.wrapping_add bound x)
    let i4 ← lift (i2 ||| i3)
    let out1 ← lift (out ||| i4)
    ok (cont (iter1, out1))

/-- [all_live::piece::beyond]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.beyond_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (bound : Std.I32) (out : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, out1) => piece.beyond_loop.body v bound iter1 out1)
    (iter, out)

/-- [all_live::piece::beyond]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.beyond
  (v : Slice (Array Std.I32 256#usize)) (bound : Std.I32) :
  Result Std.I32
  := do
  let i := Slice.len v
  let i1 ← 256#usize * i
  piece.beyond_loop { start := 0#usize, «end» := i1 } v bound 0#i32

/-- [all_live::piece::lagged]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.lagged_loop.body
  (x : Array Std.I32 256#usize) (turned : Array Std.I32 512#usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize) (s : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some j =>
    let i ← Array.index_usize x j
    let i1 ← «at» + j
    let i2 ← Array.index_usize turned i1
    let i3 ← lift (core.num.I32.wrapping_mul i i2)
    let s1 ← lift (core.num.I32.wrapping_add s i3)
    ok (cont (iter1, s1))

/-- [all_live::piece::lagged]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.lagged_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  (turned : Array Std.I32 512#usize) («at» : Std.Usize) (s : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, s1) => piece.lagged_loop.body x turned «at» iter1 s1)
    (iter, s)

/-- [all_live::piece::lagged]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.lagged
  (x : Array Std.I32 256#usize) (turned : Array Std.I32 512#usize)
  («at» : Std.Usize) :
  Result Std.I64
  := do
  let s ←
    piece.lagged_loop { start := 0#usize, «end» := 256#usize } x turned «at»
      0#i32
  ok (IScalar.cast .I64 s)

/-- [all_live::piece::add_correlation]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.add_correlation_loop0.body
  (x : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (turned : wipe.Wiped (Array Std.I32 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.I32 512#usize))) (wipe.Wiped (Array Std.I32 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turned)
  | some j =>
    let i ← Array.index_usize x j
    let i1 ← core.num.I32.wrapping_neg i
    let a ← Array.update turned j i1
    let i2 ← Array.index_usize x j
    let i3 ← 256#usize + j
    let a1 ← Array.update a i3 i2
    ok (cont (iter1, a1))

/-- [all_live::piece::add_correlation]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.add_correlation_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  (turned : wipe.Wiped (Array Std.I32 512#usize)) :
  Result (wipe.Wiped (Array Std.I32 512#usize))
  := do
  loop
    (fun (iter1, turned1) => piece.add_correlation_loop0.body x iter1 turned1)
    (iter, turned)

/-- [all_live::piece::add_correlation]: loop body 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.add_correlation_loop1.body
  (weight : Std.I64) (x : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 128#usize)
  (turned : wipe.Wiped (Array Std.I32 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize) × (wipe.Wiped (Array Std.I32 512#usize))) (Array Std.I64
    128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some d =>
    let i ← Array.index_usize a d
    let i1 ← 256#usize - d
    let i2 ← piece.lagged x turned i1
    let i3 ← lift (core.num.I64.wrapping_mul weight i2)
    let i4 ← lift (core.num.I64.wrapping_add i i3)
    let a1 ← Array.update a d i4
    ok (cont (iter1, a1, turned))

/-- [all_live::piece::add_correlation]: loop 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.add_correlation_loop1
  (iter : core.ops.range.Range Std.Usize) (weight : Std.I64)
  (x : Array Std.I32 256#usize) (a : Array Std.I64 128#usize)
  (turned : wipe.Wiped (Array Std.I32 512#usize)) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, a1, turned1) => piece.add_correlation_loop1.body weight x
      iter1 a1 turned1)
    (iter, a, turned)

/-- [all_live::piece::add_correlation]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.add_correlation
  (weight : Std.I64) (x : Array Std.I32 256#usize)
  (a : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  let a1 := Array.repeat 512#usize 0#i32
  let turned ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 512#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) a1
  let turned1 ←
    piece.add_correlation_loop0 { start := 0#usize, «end» := 256#usize } x
      turned
  piece.add_correlation_loop1 { start := 0#usize, «end» := 128#usize } weight x
    a turned1

/-- [all_live::piece::passes]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.passes_loop0.body
  (x : piece.Pair) (iter : core.ops.range.Range Std.Usize)
  (a : wipe.Wiped (Array Std.I64 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.I64 128#usize))) (piece.Pair × (wipe.Wiped (Array Std.I64 128#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, a))
  | some l =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) x.one l
    let a2 ← piece.add_correlation 1#i64 a1 a
    ok (cont (iter1, a2))

/-- [all_live::piece::passes]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.passes_loop0
  (iter : core.ops.range.Range Std.Usize) (x : piece.Pair)
  (a : wipe.Wiped (Array Std.I64 128#usize)) :
  Result (piece.Pair × (wipe.Wiped (Array Std.I64 128#usize)))
  := do
  loop
    (fun (iter1, a1) => piece.passes_loop0.body x iter1 a1)
    (iter, a)

/-- [all_live::piece::passes]: loop body 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.passes_loop1.body
  (x : piece.Pair) (iter : core.ops.range.Range Std.Usize)
  (a : wipe.Wiped (Array Std.I64 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.I64 128#usize))) (piece.Pair × (wipe.Wiped (Array Std.I64 128#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, a))
  | some l =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) x.two l
    let a2 ← piece.add_correlation 32#i64 a1 a
    ok (cont (iter1, a2))

/-- [all_live::piece::passes]: loop 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.passes_loop1
  (iter : core.ops.range.Range Std.Usize) (x : piece.Pair)
  (a : wipe.Wiped (Array Std.I64 128#usize)) :
  Result (piece.Pair × (wipe.Wiped (Array Std.I64 128#usize)))
  := do
  loop
    (fun (iter1, a1) => piece.passes_loop1.body x iter1 a1)
    (iter, a)

/-- [all_live::piece::passes]: loop body 2:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.passes_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (a : wipe.Wiped (Array Std.I64 128#usize)) (off : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped (Array
    Std.I64 128#usize)) × Std.I64) ((wipe.Wiped (Array Std.I64 128#usize)) ×
    Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, off))
  | some d =>
    let i ← Array.index_usize a d
    let i1 ← Array.index_usize a d
    let i2 ← lift (core.num.I64.wrapping_mul i i1)
    let off1 ← lift (core.num.I64.wrapping_add off i2)
    ok (cont (iter1, a, off1))

/-- [all_live::piece::passes]: loop 2:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.passes_loop2
  (iter : core.ops.range.Range Std.Usize)
  (a : wipe.Wiped (Array Std.I64 128#usize)) (off : Std.I64) :
  Result ((wipe.Wiped (Array Std.I64 128#usize)) × Std.I64)
  := do
  loop
    (fun (iter1, a1, off1) => piece.passes_loop2.body iter1 a1 off1)
    (iter, a, off)

/-- [all_live::piece::passes]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.passes (row : params.Row) (x : piece.Pair) : Result Bool := do
  let a := Array.repeat 128#usize 0#i64
  let a1 ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let (x1, a2) ←
    piece.passes_loop0 { start := 0#usize, «end» := params.L } x a1
  let (x2, a3) ←
    piece.passes_loop1 { start := 0#usize, «end» := params.K } x1 a2
  let (a4, off) ←
    piece.passes_loop2 { start := 1#usize, «end» := 128#usize } a3 0#i64
  let i ← 32#u64 * row.bound
  let i1 ← i * row.bound
  let i2 ← row.variance - params.RESERVE
  let most ← i1 * i2
  let unit ← params.DENOMINATOR * params.DENOMINATOR
  let i3 ← lift (UScalar.hcast .I64 most)
  let i4 ← unit * params.TAU
  let i5 ← Array.index_usize a4 0#usize
  let i6 ← lift (core.num.I64.wrapping_mul i4 i5)
  let i7 ← lift (core.num.I64.wrapping_sub i3 i6)
  let room ← lift (IScalar.cast .I128 i7)
  let i8 ← lift (IScalar.cast .I128 params.FILTER)
  let i9 ← 4#i128 * i8
  let i10 ← lift (IScalar.cast .I128 unit)
  let i11 ← i9 * i10
  let i12 ← lift (IScalar.cast .I128 unit)
  let i13 ← i11 * i12
  let i14 ← lift (IScalar.cast .I128 off)
  let spread ← lift (core.num.I128.wrapping_mul i13 i14)
  let i15 ← lift (core.num.I128.wrapping_mul room room)
  let left ← lift (core.num.I128.wrapping_sub i15 spread)
  let (one, two) ← params.Row.range row
  let s := alloc.vec.Vec.deref x2.one
  let i16 ← piece.beyond s one
  let s1 := alloc.vec.Vec.deref x2.two
  let i17 ← piece.beyond s1 two
  let i18 ← lift (i16 ||| i17)
  let wide ← lift (IScalar.cast .I128 i18)
  let i19 ← lift (room ||| left)
  let i20 ← lift (i19 ||| wide)
  let i21 ← i20 >>> 127#i32
  let i22 ← core.hint.black_box i21
  ct.open core.core.marker.CopyBool (i22 = 0#i128)

/-- [all_live::piece::draws]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.draws
  (row : params.Row) (i : Std.U16) (p : Std.Usize) : Result Bool := do
  let i1 ← lift (core.convert.num.FromUsizeU16.from i)
  let i2 ← p + i1
  let i3 ← params.Row.parties row
  let i4 ← i2 % i3
  let i5 ← lift (core.convert.num.FromUsizeU16.from row.t)
  ok (i4 < i5)

/-- [all_live::piece::window]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.window_loop.body
  (row : params.Row) (i : Std.U16) (first : Std.Usize)
  («from» : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i1 ← first + p
    let b ← piece.draws row i i1
    if b
    then
      let i2 ← p / 256#usize
      let i3 ← p % 256#usize
      let a ← Slice.index_usize «from» i2
      let i4 ← Array.index_usize a i3
      let i5 ← mldsa.ring.centre i4
      let i6 ← p / 256#usize
      let i7 ← p % 256#usize
      let (a1, index_mut_back) ← Slice.index_mut_usize out i6
      let a2 ← Array.update a1 i7 i5
      let s := index_mut_back a2
      ok (cont (iter1, s))
    else ok (cont (iter1, out))

/-- [all_live::piece::window]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.window_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) (i : Std.U16)
  (first : Std.Usize) («from» : Slice (Array Std.U32 256#usize))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, out1) => piece.window_loop.body row i first «from» iter1 out1)
    (iter, out)

/-- [all_live::piece::window]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.window
  (row : params.Row) (i : Std.U16) (first : Std.Usize)
  («from» : Slice (Array Std.U32 256#usize))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i1 := Slice.len out
  let i2 ← 256#usize * i1
  piece.window_loop { start := 0#usize, «end» := i2 } row i first «from» out

/-- [all_live::piece::stock]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.stock
  (row : params.Row) (i : Std.U16) (seed : Array Std.U8 64#usize)
  (out : piece.Pair) :
  Result piece.Pair
  := do
  let a := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      params.L
  let one ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#u32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 params.K
  let two ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut one)
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut two)
  let (s2, s3) ← hash.secret seed s s1
  let v2 := deref_mut_back s2
  let s4 := alloc.vec.Vec.deref v2
  let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out.one)
  let s6 ← piece.window row i 0#usize s4 s5
  let i1 ← 256#usize * params.L
  let v3 := deref_mut_back1 s3
  let s7 := alloc.vec.Vec.deref v3
  let (s8, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut out.two)
  let s9 ← piece.window row i i1 s7 s8
  let v4 := deref_mut_back2 s6
  let v5 := deref_mut_back3 s9
  ok { one := v4, two := v5 }

/-- [all_live::piece::sparse]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.sparse (dense : Std.I32) (b : Std.U8) : Result Std.I32 := do
  let i ← lift (b &&& 127#u8)
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← lift (core.num.I32.wrapping_sub i1 dense)
  let i3 ← i2 >>> 31#i32
  let kept ← core.hint.black_box i3
  let i4 ← b >>> 7#i32
  let i5 ← lift (UScalar.hcast .I32 i4)
  let i6 ← i5 <<< 1#i32
  let i7 ← lift (core.num.I32.wrapping_sub 1#i32 i6)
  ok (kept &&& i7)

/-- [all_live::piece::ladder]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.ladder_loop.body
  (weights : Array Std.I32 5#usize) (b : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (x : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some e =>
    let i ← Array.index_usize weights e
    let i1 ← b >>> e
    let i2 ← lift (i1 &&& 1#u8)
    let i3 ← lift (UScalar.hcast .I32 i2)
    let i4 ← core.num.I32.wrapping_neg i3
    let i5 ← lift (i &&& i4)
    let x1 ← lift (core.num.I32.wrapping_add x i5)
    ok (cont (iter1, x1))

/-- [all_live::piece::ladder]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.ladder_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Array Std.I32 5#usize)
  (b : Std.U8) (x : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, x1) => piece.ladder_loop.body weights b iter1 x1)
    (iter, x)

/-- [all_live::piece::ladder]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.ladder
  (weights : Array Std.I32 5#usize) (half : Std.I32) (b : Std.U8) :
  Result Std.I32
  := do
  let x ← -. half
  piece.ladder_loop { start := 0#usize, «end» := 5#usize } weights b x

/-- [all_live::piece::narrow]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.narrow_loop0.body
  (row : params.Row) (bytes : Slice Std.U8) (half : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (out : piece.Pair) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × piece.Pair)
    (params.Row × piece.Pair))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, out))
  | some p =>
    let i ← Slice.index_usize bytes p
    let i1 ← piece.ladder row.weights half i
    let i2 ← p / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out.one i2
    let i3 ← p % 256#usize
    let a1 ← Array.update a i3 i1
    let v := index_mut_back a1
    ok (cont (iter1, { out with one := v }))

/-- [all_live::piece::narrow]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.narrow_loop0
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (bytes : Slice Std.U8) (out : piece.Pair) (half : Std.I32) :
  Result (params.Row × piece.Pair)
  := do
  loop
    (fun (iter1, out1) => piece.narrow_loop0.body row bytes half iter1 out1)
    (iter, out)

/-- [all_live::piece::narrow]: loop body 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.narrow_loop1.body
  (row : params.Row) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : piece.Pair) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × piece.Pair)
    piece.Pair)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← 256#usize * params.L
    let i1 ← i + p
    let i2 ← Slice.index_usize bytes i1
    let i3 ← piece.sparse row.dense i2
    let i4 ← p / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out.two i4
    let i5 ← p % 256#usize
    let a1 ← Array.update a i5 i3
    let v := index_mut_back a1
    ok (cont (iter1, { out with two := v }))

/-- [all_live::piece::narrow]: loop 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.narrow_loop1
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (bytes : Slice Std.U8) (out : piece.Pair) :
  Result piece.Pair
  := do
  loop
    (fun (iter1, out1) => piece.narrow_loop1.body row bytes iter1 out1)
    (iter, out)

/-- [all_live::piece::narrow]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.narrow
  (row : params.Row) (bytes : Slice Std.U8) (out : piece.Pair) :
  Result piece.Pair
  := do
  let (half, _) ← params.Row.range row
  let i ← 256#usize * params.L
  let (row1, out1) ←
    piece.narrow_loop0 { start := 0#usize, «end» := i } row bytes out half
  let i1 ← 256#usize * params.K
  piece.narrow_loop1 { start := 0#usize, «end» := i1 } row1 bytes out1

/-- [all_live::piece::{impl zeroize::Zeroize for all_live::piece::Pair}::zeroize]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.Pair.Insts.ZeroizeZeroize.zeroize
  (self : piece.Pair) : Result piece.Pair := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))
      self.one
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))
      self.two
  ok { one := v, two := v1 }

/-- Trait implementation: [all_live::piece::{impl zeroize::Zeroize for all_live::piece::Pair}]
    Source: 'all-live/src/piece.rs' -/
@[reducible]
def _root_.all_live.piece.Pair.Insts.ZeroizeZeroize : zeroize.Zeroize piece.Pair := {
  zeroize := piece.Pair.Insts.ZeroizeZeroize.zeroize
}

/-- [all_live::piece::zero]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.zero : Result (wipe.Wiped piece.Pair) := do
  let a := Array.repeat 256#usize 0#i32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      params.L
  let a1 := Array.repeat 256#usize 0#i32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 params.K
  wipe.Wiped.new piece.Pair.Insts.ZeroizeZeroize { one := v, two := v1 }

/-- [all_live::piece::draw]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.draw
  (row : params.Row) (seed : Array Std.U8 64#usize) (i : Std.U16)
  (count : Std.U16) :
  Result (wipe.Wiped piece.Pair)
  := do
  let out ← piece.zero
  let b ←
    params.Pieces.Insts.CoreCmpPartialEqPieces.eq row.kind params.Pieces.Narrow
  if b
  then
    let i1 ← params.L + params.K
    let i2 ← 256#usize * i1
    let w ← hash.deal seed 1#u8 i count i2
    let s := alloc.vec.Vec.deref w
    let p ← piece.narrow row s out
    ok p
  else
    let w ← hash.deal seed 1#u8 i count 64#usize
    let s := alloc.vec.Vec.deref w
    let w1 ← wipe.cut 64#usize s 0#usize
    let p ← piece.stock row i w1 out
    ok p

/-- [all_live::piece::put_part]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.put_part_loop.body
  (v : Slice (Array Std.I32 256#usize)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← p / 128#usize
    let i1 ← p % 128#usize
    let i2 ← 2#usize * i1
    let a ← Slice.index_usize v i
    let x ← Array.index_usize a i2
    let i3 ← p / 128#usize
    let i4 ← p % 128#usize
    let i5 ← 2#usize * i4
    let i6 ← i5 + 1#usize
    let a1 ← Slice.index_usize v i3
    let y ← Array.index_usize a1 i6
    let i7 ← lift (core.num.I32.wrapping_add x 7#i32)
    let i8 ← lift (core.num.I32.wrapping_add y 7#i32)
    let i9 ← i8 <<< 4#i32
    let i10 ← lift (i7 ||| i9)
    let i11 ← «at» + p
    let i12 ← lift (IScalar.hcast .U8 i10)
    let s ← Slice.update out i11 i12
    ok (cont (iter1, s))

/-- [all_live::piece::put_part]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.put_part_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (out : Slice Std.U8) («at» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => piece.put_part_loop.body v «at» iter1 out1)
    (iter, out)

/-- [all_live::piece::put_part]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.put_part
  (v : Slice (Array Std.I32 256#usize)) (out : Slice Std.U8) («at» : Std.Usize)
  :
  Result (Slice Std.U8)
  := do
  let i := Slice.len v
  let i1 ← 128#usize * i
  piece.put_part_loop { start := 0#usize, «end» := i1 } v out «at»

/-- [all_live::piece::put]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.put
  (x : piece.Pair) (out : Slice Std.U8) : Result (Slice Std.U8) := do
  let s := alloc.vec.Vec.deref x.one
  let out1 ← piece.put_part s out 0#usize
  let s1 := alloc.vec.Vec.deref x.two
  let i ← 128#usize * params.L
  piece.put_part s1 out1 i

/-- [all_live::piece::image]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.image_loop0.body
  (x : piece.Pair) (iter : core.ops.range.Range Std.Usize)
  (one : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (piece.Pair × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, one))
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) x.one l
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) one l
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [all_live::piece::image]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.image_loop0
  (iter : core.ops.range.Range Std.Usize) (x : piece.Pair)
  (one : wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (piece.Pair × (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  loop
    (fun (iter1, one1) => piece.image_loop0.body x iter1 one1)
    (iter, one)

/-- [all_live::piece::image]: loop body 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.image_loop1.body
  (x : piece.Pair) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) x.two l
    let a2 ← mldsa.ring.lifted a1
    let a3 ← mldsa.ring.add_assign a a2
    let v1 := index_mut_back a3
    ok (cont (iter1, v1))

/-- [all_live::piece::image]: loop 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.image_loop1
  (iter : core.ops.range.Range Std.Usize) (x : piece.Pair)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => piece.image_loop1.body x iter1 v1)
    (iter, v)

/-- [all_live::piece::image]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.image
  (a : mldsa.ring.Matrix) (x : piece.Pair) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a1 params.L
  let one ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let a2 := Array.repeat 256#usize 0#u32
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
      a2 params.K
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  let (x1, one1) ←
    piece.image_loop0 { start := 0#usize, «end» := params.L } x one
  let s := alloc.vec.Vec.deref one1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s2 ← mldsa.ring.Matrix.times a s s1
  let v2 := deref_mut_back s2
  let v3 ← piece.image_loop1 { start := 0#usize, «end» := params.K } x1 v2
  ok v3

/-- [all_live::piece::take_part]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.take_part_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let i ← «at» + p
    let i1 ← Slice.index_usize b i
    let i2 ← lift (i1 &&& 15#u8)
    let i3 ← lift (UScalar.hcast .I32 i2)
    let i4 ← lift (core.num.I32.wrapping_sub i3 7#i32)
    let i5 ← p / 128#usize
    let i6 ← p % 128#usize
    let i7 ← 2#usize * i6
    let (a, index_mut_back) ← Slice.index_mut_usize v i5
    let a1 ← Array.update a i7 i4
    let i8 ← «at» + p
    let i9 ← Slice.index_usize b i8
    let i10 ← i9 >>> 4#i32
    let i11 ← lift (UScalar.hcast .I32 i10)
    let i12 ← lift (core.num.I32.wrapping_sub i11 7#i32)
    let i13 ← p / 128#usize
    let i14 ← p % 128#usize
    let i15 ← 2#usize * i14
    let i16 ← i15 + 1#usize
    let v1 := index_mut_back a1
    let (a2, index_mut_back1) ← Slice.index_mut_usize v1 i13
    let a3 ← Array.update a2 i16 i12
    let s := index_mut_back1 a3
    ok (cont (iter1, s))

/-- [all_live::piece::take_part]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.take_part_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (v : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, v1) => piece.take_part_loop.body b «at» iter1 v1)
    (iter, v)

/-- [all_live::piece::take_part]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.take_part
  (b : Slice Std.U8) («at» : Std.Usize) (v : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len v
  let i1 ← 128#usize * i
  piece.take_part_loop { start := 0#usize, «end» := i1 } b «at» v

/-- [all_live::piece::take]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.take (b : Slice Std.U8) : Result (wipe.Wiped piece.Pair) := do
  let out ← piece.zero
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out.one)
  let s1 ← piece.take_part b 0#usize s
  let i ← 128#usize * params.L
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out.two)
  let s3 ← piece.take_part b i s2
  let v := deref_mut_back s1
  let v1 := deref_mut_back1 s3
  ok { one := v, two := v1 }

/-- [all_live::piece::shift]: loop body 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.shift_loop0.body
  (c : Array Std.U32 256#usize) (x : piece.Pair)
  (iter : core.ops.range.Range Std.Usize) (out : wipe.Wiped piece.Pair) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    piece.Pair)) (piece.Pair × (wipe.Wiped piece.Pair)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, out))
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) x.one l
    let a1 ← mldsa.ring.challenge_times c a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out.one l
    let v := index_mut_back a1
    ok (cont (iter1, { out with one := v }))

/-- [all_live::piece::shift]: loop 0:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.shift_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (x : piece.Pair) (out : wipe.Wiped piece.Pair) :
  Result (piece.Pair × (wipe.Wiped piece.Pair))
  := do
  loop
    (fun (iter1, out1) => piece.shift_loop0.body c x iter1 out1)
    (iter, out)

/-- [all_live::piece::shift]: loop body 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop_body]
def _root_.all_live.piece.shift_loop1.body
  (c : Array Std.U32 256#usize) (x : piece.Pair)
  (iter : core.ops.range.Range Std.Usize) (out : wipe.Wiped piece.Pair) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    piece.Pair)) (wipe.Wiped piece.Pair))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) x.two l
    let a1 ← mldsa.ring.challenge_times c a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out.two l
    let v := index_mut_back a1
    ok (cont (iter1, { out with two := v }))

/-- [all_live::piece::shift]: loop 1:
    Source: 'all-live/src/piece.rs' -/
@[rust_loop]
def _root_.all_live.piece.shift_loop1
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (x : piece.Pair) (out : wipe.Wiped piece.Pair) :
  Result (wipe.Wiped piece.Pair)
  := do
  loop
    (fun (iter1, out1) => piece.shift_loop1.body c x iter1 out1)
    (iter, out)

/-- [all_live::piece::shift]:
    Source: 'all-live/src/piece.rs' -/
def _root_.all_live.piece.shift
  (c : Array Std.U32 256#usize) (x : piece.Pair) :
  Result (wipe.Wiped piece.Pair)
  := do
  let out ← piece.zero
  let (x1, out1) ←
    piece.shift_loop0 { start := 0#usize, «end» := params.L } c x out
  piece.shift_loop1 { start := 0#usize, «end» := params.K } c x1 out1

end all_live
