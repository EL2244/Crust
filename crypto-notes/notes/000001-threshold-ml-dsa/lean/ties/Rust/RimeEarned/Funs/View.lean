-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedWipe
import Rust.RimeEarned.Funs.Frame
import Rust.RimeEarned.Funs.Pack
import Rust.RimeEarned.Funs.Params
import Rust.RimeEarned.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::view::score]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.score_loop.body
  (row : params.Row) (gains : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← Slice.index_usize gains p
    let i1 ← lift (core.convert.num.FromU32U8.from i)
    let x ← lift (core.num.U32.saturating_sub i1 row.d0)
    let i2 ← x * x
    let i3 ← i2 * x
    let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 i3 row.cap
    let sum1 ← sum + i4
    ok (cont (iter1, sum1))

/-- [rime_earned::view::score]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.score_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (gains : Slice Std.U8) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => view.score_loop.body row gains iter1 sum1)
    (iter, sum)

/-- [rime_earned::view::score]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.score (row : params.Row) (gains : Slice Std.U8) : Result Std.U32 := do
  let i := Slice.len gains
  view.score_loop { start := 0#usize, «end» := i } row gains 0#u32

/-- [rime_earned::view::gains]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.gains_loop.body
  (row : params.Row) (base : Slice Std.U16) (o : Slice Std.U32)
  (step : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some p =>
    let i ← Slice.index_usize base p
    let i1 ← lift (core.convert.num.FromU32U16.from i)
    let i2 ← Slice.index_usize o p
    let i3 ← step / 2#u32
    let i4 ← i2 + i3
    let i5 ← i4 / step
    let i6 ← i1 + i5
    let b ← i6 % row.l
    let i7 ← row.l - b
    let i8 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 b i7
    let i9 ← lift (UScalar.cast .U8 i8)
    let out1 ← alloc.vec.Vec.push out i9
    ok (cont (iter1, out1))

/-- [rime_earned::view::gains]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.gains_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (base : Slice Std.U16) (o : Slice Std.U32) (step : Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => view.gains_loop.body row base o step iter1 out1)
    (iter, out)

/-- [rime_earned::view::gains]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.gains
  (row : params.Row) (base : Slice Std.U16) (o : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let step ← params.Row.coarse_step row
  let i ← params.Row.places row
  let i1 ← i - 256#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 ← params.Row.places row
  view.gains_loop { start := 256#usize, «end» := i2 } row base o step out

/-- [rime_earned::view::SEED]
    Source: 'rime-earned/src/view.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.view.SEED : Std.Usize := 48#usize

/-- [rime_earned::view::PAIR]
    Source: 'rime-earned/src/view.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.view.PAIR : Std.Usize := 128#usize

/-- [rime_earned::view::head]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.head (b : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let cm := Array.repeat 64#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut cm)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := 64#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let cm1 := to_slice_mut_back s2
  ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) cm1

/-- [rime_earned::view::merged]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.merged_loop.body
  (zero : Slice Std.U8) (rest : Slice Std.U8) (scored : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8))) (capped.wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 256#usize * j
    let i1 ← j + 1#usize
    let i2 ← 256#usize * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) zero { start := i, «end» := i2 }
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let i3 ← scored * j
    let i4 ← j + 1#usize
    let i5 ← scored * i4
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) rest { start := i3, «end» := i5 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
    ok (cont (iter1, v1))

/-- [rime_earned::view::merged]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.merged_loop
  (iter : core.ops.range.Range Std.Usize) (zero : Slice Std.U8)
  (rest : Slice Std.U8) (scored : Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => view.merged_loop.body zero rest scored iter1 out1)
    (iter, out)

/-- [rime_earned::view::merged]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.merged
  (zero : Slice Std.U8) (rest : Slice Std.U8) (k : Std.Usize)
  (scored : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let i ← 256#usize + scored
  let i1 ← i * k
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  view.merged_loop { start := 0#usize, «end» := k } zero rest scored out

/-- [rime_earned::view::low]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.low
  (g : group.Group) (l : Std.U16) (sd : Slice Std.U8) :
  Result (core.result.Result view.Low Abort)
  := do
  let i ← params.Row.scored g.row
  let scored ← 256#usize * i
  let n0 ← 256#usize * g.row.k
  let n ← scored * g.row.k
  let i1 ← pack.room g.row.l0 n0
  let «at» ← 64#usize + i1
  let s ← lift (Array.to_slice (Array.make 3#usize [ 108#u8, 111#u8, 119#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 l
  let f3 ← frame.Framed.part f2 sd
  let i2 ← pack.room g.row.l n
  let i3 ← «at» + i2
  let b ← frame.Framed.stream f3 i3
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
      { start := 64#usize, «end» := «at» }
  let o ← pack.digits s2 g.row.l0 n0
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      b { start := «at» }
  let o1 ← pack.digits s3 g.row.l n
  match o with
  | none => ok (core.result.Result.Err Abort.Nobody)
  | some zero =>
    match o1 with
    | none => ok (core.result.Result.Err Abort.Nobody)
    | some rest =>
      let s4 := alloc.vec.Vec.deref b
      let a ← view.head s4
      let s5 := alloc.vec.Vec.deref zero
      let s6 := alloc.vec.Vec.deref rest
      let w ← view.merged s5 s6 g.row.k scored
      ok (core.result.Result.Ok { cm := a, pads := w })

/-- [rime_earned::view::high]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.high
  (g : group.Group) (l : Std.U16) (sd : Slice Std.U8) :
  Result (core.result.Result view.High Abort)
  := do
  let i ← params.Row.places g.row
  let i1 ← i / 2#usize
  let tops ← i1 * g.row.k
  let i2 ← params.Row.refined g.row
  let n ← i2 * g.row.k
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 104#u8, 105#u8, 103#u8, 104#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 l
  let f3 ← frame.Framed.part f2 sd
  let i3 ← 64#usize + tops
  let i4 ← pack.room g.row.fine n
  let i5 ← i3 + i4
  let b ← frame.Framed.stream f3 i5
  let v := alloc.vec.Vec.with_capacity Std.U8 tops
  let top ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i6 ← 64#usize + tops
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
      { start := 64#usize, «end» := i6 }
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 top s2
  let i7 ← 64#usize + tops
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      b { start := i7 }
  let o ← pack.digits s3 g.row.fine n
  match o with
  | none => ok (core.result.Result.Err Abort.Nobody)
  | some fine =>
    let s4 := alloc.vec.Vec.deref b
    let a ← view.head s4
    ok (core.result.Result.Ok { cm := a, top := v1, fine })

/-- [rime_earned::view::nibble]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.nibble (b : Slice Std.U8) (p : Std.Usize) : Result Std.U8 := do
  let i ← p / 2#usize
  let i1 ← Slice.index_usize b i
  let i2 ← p % 2#usize
  let i3 ← 4#usize * i2
  let i4 ← i1 >>> i3
  ok (i4 &&& 15#u8)

/-- [rime_earned::view::add_pads]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.add_pads_loop.body
  (pads : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← Slice.index_usize sum p
    let i1 ← Slice.index_usize pads p
    let i2 ← lift (core.convert.num.FromU16U8.from i1)
    let i3 ← lift (core.num.U16.wrapping_add i i2)
    let s ← Slice.update sum p i3
    ok (cont (iter1, s))

/-- [rime_earned::view::add_pads]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.add_pads_loop
  (iter : core.ops.range.Range Std.Usize) (pads : Slice Std.U8)
  (sum : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, sum1) => view.add_pads_loop.body pads iter1 sum1)
    (iter, sum)

/-- [rime_earned::view::add_pads]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.add_pads
  (pads : Slice Std.U8) (sum : Slice Std.U16) : Result (Slice Std.U16) := do
  let i := Slice.len sum
  view.add_pads_loop { start := 0#usize, «end» := i } pads sum

/-- [rime_earned::view::add_nibbles]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.add_nibbles_loop.body
  (top : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← 2#usize * p
    let i1 ← Slice.index_usize sum i
    let i2 ← Slice.index_usize top p
    let i3 ← lift (core.num.U8.wrapping_add i1 i2)
    let i4 ← 2#usize * p
    let i5 ← lift (i3 &&& 15#u8)
    let sum1 ← Slice.update sum i4 i5
    let i6 ← 2#usize * p
    let i7 ← i6 + 1#usize
    let i8 ← Slice.index_usize sum1 i7
    let i9 ← Slice.index_usize top p
    let i10 ← i9 >>> 4#i32
    let i11 ← lift (core.num.U8.wrapping_add i8 i10)
    let i12 ← 2#usize * p
    let i13 ← i12 + 1#usize
    let i14 ← lift (i11 &&& 15#u8)
    let s ← Slice.update sum1 i13 i14
    ok (cont (iter1, s))

/-- [rime_earned::view::add_nibbles]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.add_nibbles_loop
  (iter : core.ops.range.Range Std.Usize) (top : Slice Std.U8)
  (sum : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, sum1) => view.add_nibbles_loop.body top iter1 sum1)
    (iter, sum)

/-- [rime_earned::view::add_nibbles]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.add_nibbles
  (top : Slice Std.U8) (sum : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len top
  view.add_nibbles_loop { start := 0#usize, «end» := i } top sum

/-- [rime_earned::view::add_low]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.add_low
  (g : group.Group) (l : Std.U16) (cm : Slice Std.U8) (sd : Slice Std.U8)
  (sum : Slice Std.U16) :
  Result ((core.result.Result Unit Abort) × (Slice Std.U16))
  := do
  let r ← view.low g l sd
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice val.cm)
    let b ← capped.wipe.same s cm
    if b
    then
      let v := val.pads
      let s1 := alloc.vec.Vec.deref v
      let sum1 ← view.add_pads s1 sum
      ok (core.result.Result.Ok (), sum1)
    else ok (core.result.Result.Err (Abort.Party l), sum)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, sum)

/-- [rime_earned::view::unpadded]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.unpadded_loop0.body
  (g : group.Group) (signers : Slice Std.U16) (list : Slice Std.U8)
  (seeds : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (pads : alloc.vec.Vec Std.U16) (result : core.result.Result Unit Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × (core.result.Result Unit Abort)) ((alloc.vec.Vec Std.U16) ×
    (core.result.Result Unit Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, result))
  | some a =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let i ← view.PAIR * a
      let i1 ← view.PAIR * a
      let i2 ← i1 + 64#usize
      let cm ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) list
          { start := i, «end» := i2 }
      let i3 ← view.SEED * a
      let i4 ← a + 1#usize
      let i5 ← view.SEED * i4
      let sd ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds
          { start := i3, «end» := i5 }
      let i6 ← Slice.index_usize signers a
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pads)
      let (result1, s1) ← view.add_low g i6 cm sd s
      let pads1 := deref_mut_back s1
      ok (cont (iter1, pads1, result1))
    else ok (cont (iter1, pads, result))

/-- [rime_earned::view::unpadded]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.unpadded_loop0
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (signers : Slice Std.U16) (list : Slice Std.U8) (seeds : Slice Std.U8)
  (pads : alloc.vec.Vec Std.U16) (result : core.result.Result Unit Abort) :
  Result ((alloc.vec.Vec Std.U16) × (core.result.Result Unit Abort))
  := do
  loop
    (fun (iter1, pads1, result1) => view.unpadded_loop0.body g signers list
      seeds iter1 pads1 result1)
    (iter, pads, result)

/-- [rime_earned::view::unpadded]: loop body 1:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.unpadded_loop1.body
  (r : params.Row) (sums : Slice Std.U16) (places : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pads : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pads)
  | some p =>
    let i ← p % places
    let i1 ← params.Row.steps r i
    let turn ← 16#u32 * i1
    let i2 ← Slice.index_usize sums p
    let i3 ← lift (core.convert.num.FromU32U16.from i2)
    let i4 ← 2#u32 * turn
    let i5 ← i3 + i4
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) pads
        p
    let i7 ← lift (core.convert.num.FromU32U16.from i6)
    let i8 ← i5 - i7
    let i9 ← i8 % turn
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        pads p
    let i10 ← lift (UScalar.cast .U16 i9)
    let pads1 := index_mut_back i10
    ok (cont (iter1, pads1))

/-- [rime_earned::view::unpadded]: loop 1:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.unpadded_loop1
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (sums : Slice Std.U16) (pads : alloc.vec.Vec Std.U16) (places : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, pads1) => view.unpadded_loop1.body r sums places iter1 pads1)
    (iter, pads)

/-- [rime_earned::view::unpadded]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.unpadded
  (g : group.Group) (signers : Slice Std.U16) (list : Slice Std.U8)
  (seeds : Slice Std.U8) (sums : Slice Std.U16) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let i := Slice.len sums
  let pads ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i
  let i1 := Slice.len signers
  let (pads1, result) ←
    view.unpadded_loop0 { start := 0#usize, «end» := i1 } g signers list seeds
      pads (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let places ← params.Row.places g.row
    let i2 := Slice.len sums
    let pads2 ←
      view.unpadded_loop1 { start := 0#usize, «end» := i2 } g.row sums pads1
        places
    ok (core.result.Result.Ok pads2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U16) (core.convert.FromSame Abort) residual

/-- [rime_earned::view::add_high]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.add_high
  (g : group.Group) (l : Std.U16) (cm : Slice Std.U8) (sd : Slice Std.U8)
  (sum : view.Highs) :
  Result ((core.result.Result Unit Abort) × view.Highs)
  := do
  let r ← view.high g l sd
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice val.cm)
    let b ← capped.wipe.same s cm
    if b
    then
      let v := val.top
      let s1 := alloc.vec.Vec.deref v
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum.top)
      let s3 ← view.add_nibbles s1 s2
      let v1 := val.fine
      let s4 := alloc.vec.Vec.deref v1
      let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sum.fine)
      let s6 ← view.add_pads s4 s5
      let v2 := deref_mut_back s3
      let v3 := deref_mut_back1 s6
      ok (core.result.Result.Ok (), { top := v2, fine := v3 })
    else ok (core.result.Result.Err (Abort.Party l), sum)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, sum)

/-- [rime_earned::view::highs]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.highs_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (signers : Slice Std.U16) (list : Slice Std.U8)
  (seeds : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : view.Highs) (result : core.result.Result Unit Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × view.Highs ×
    (core.result.Result Unit Abort)) (view.Highs × (core.result.Result Unit
    Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, result))
  | some a4 =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let i48 ← view.PAIR * a4
      let i49 ← i48 + 64#usize
      let i50 ← a4 + 1#usize
      let i51 ← view.PAIR * i50
      let cm ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) list
          { start := i49, «end» := i51 }
      let i52 ← view.SEED * a4
      let i53 ← a4 + 1#usize
      let i54 ← view.SEED * i53
      let sd ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds
          { start := i52, «end» := i54 }
      let i55 ← Slice.index_usize signers a4
      let (result1, sum1) ←
        view.add_high
          {
            row :=
              {
                number := i,
                kind := k,
                set := s,
                t := i1,
                n := i2,
                h := i3,
                b1 := i4,
                bw := i5,
                ba := i6,
                bb := i7,
                l0 := i8,
                l := i9,
                ratio := i10,
                fine := i11,
                m := i12,
                hw := i13,
                ha := i14,
                hb := i15,
                cw := i16,
                ca := i17,
                cb := i18,
                d0 := i19,
                cap := i20,
                s0 := i21,
                ng := i22,
                nk := i23,
                listed := i24,
                peak := i25,
                squares := i26,
                k := i27,
                price := i28,
                ceiling := i29,
                lm := i30,
                x1 := i31,
                x2 := i32,
                p1 := i33,
                p2 := i34,
                gam := i35,
                nb1 := i36,
                nb2 := i37,
                chi := i38,
                a1 := i39,
                a2 := i40,
                nr := i41,
                fm := i42,
                fe := i43,
                nc := i44,
                lv := i45,
                dl := i46,
                counts := v,
                sizes := v1
              },
            did := a,
            gid := a1,
            a := m,
            a1 := v2,
            pk := v3,
            tr := a2,
            low := v4,
            images := v5,
            «public» := pk,
            wide := g,
            coarse := g1,
            fine := g2,
            first := p,
            tables := t,
            admit := a3,
            moves := v6,
            «seal» := i47
          } i55 cm sd sum
      ok (cont (iter1, sum1, result1))
    else ok (cont (iter1, sum, result))

/-- [rime_earned::view::highs]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.highs_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (signers : Slice Std.U16) (list : Slice Std.U8)
  (seeds : Slice Std.U8) (sum : view.Highs)
  (result : core.result.Result Unit Abort) :
  Result (view.Highs × (core.result.Result Unit Abort))
  := do
  loop
    (fun (iter1, sum1, result1) => view.highs_loop.body i k s i1 i2 i3 i4 i5 i6
      i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25
      i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43
      i44 i45 i46 v v1 a a1 m v2 v3 a2 v4 v5 pk g g1 g2 p t a3 v6 i47 signers
      list seeds iter1 sum1 result1)
    (iter, sum, result)

/-- [rime_earned::view::highs]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.highs
  (g : group.Group) (signers : Slice Std.U16) (list : Slice Std.U8)
  (seeds : Slice Std.U8) :
  Result (core.result.Result view.Highs Abort)
  := do
  let i ← params.Row.places g.row
  let i1 ← i * g.row.k
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 ← params.Row.refined g.row
  let i3 ← i2 * g.row.k
  let v1 ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i3
  let i4 := Slice.len signers
  let (sum, result) ←
    view.highs_loop { start := 0#usize, «end» := i4 } g.row.number g.row.kind
      g.row.set g.row.t g.row.n g.row.h g.row.b1 g.row.bw g.row.ba g.row.bb
      g.row.l0 g.row.l g.row.ratio g.row.fine g.row.m g.row.hw g.row.ha
      g.row.hb g.row.cw g.row.ca g.row.cb g.row.d0 g.row.cap g.row.s0 
      g.row.ng g.row.nk g.row.listed g.row.peak g.row.squares g.row.k
      g.row.price g.row.ceiling g.row.lm g.row.x1 g.row.x2 g.row.p1 g.row.p2
      g.row.gam g.row.nb1 g.row.nb2 g.row.chi g.row.a1 g.row.a2 g.row.nr
      g.row.fm g.row.fe g.row.nc g.row.lv g.row.dl g.row.counts g.row.sizes
      g.did g.gid g.a g.a1 g.pk g.tr g.low g.images g.public g.wide g.coarse
      g.fine g.first g.tables g.admit g.moves g.seal signers list seeds
      { top := v, fine := v1 } (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok sum)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      view.Highs (core.convert.FromSame Abort) residual

/-- [rime_earned::view::ranks]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.ranks_loop.body
  (gains : Slice Std.U8) (keys : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 4#usize * i
    let i2 ← Slice.index_usize keys i1
    let i3 ← 4#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize keys i4
    let i6 ← 4#usize * i
    let i7 ← i6 + 2#usize
    let i8 ← Slice.index_usize keys i7
    let i9 ← 4#usize * i
    let i10 ← i9 + 3#usize
    let i11 ← Slice.index_usize keys i10
    let key ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ i2, i5, i8, i11 ]))
    let i12 ← Slice.index_usize gains i
    let i13 ← lift (core.convert.num.FromU64U8.from i12)
    let i14 ← i13 + 1#u64
    let i15 ← i14 <<< 32#i32
    let i16 ← lift (core.convert.num.FromU64U32.from key)
    let i17 ← i15 - i16
    let out1 ← alloc.vec.Vec.push out i17
    ok (cont (iter1, out1))

/-- [rime_earned::view::ranks]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.ranks_loop
  (iter : core.ops.range.Range Std.Usize) (gains : Slice Std.U8)
  (keys : Slice Std.U8) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => view.ranks_loop.body gains keys iter1 out1)
    (iter, out)

/-- [rime_earned::view::ranks]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.ranks
  (gains : Slice Std.U8) (keys : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U64 256#usize
  view.ranks_loop { start := 0#usize, «end» := 256#usize } gains keys out

/-- [rime_earned::view::reach]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.reach_loop.body
  (ranks : Slice Std.U64) (x : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let i1 ← Slice.index_usize ranks i
    let i2 ← lift (core.convert.num.FromUsizeBool.from (i1 >= x))
    let count1 ← count + i2
    ok (cont (iter1, count1))

/-- [rime_earned::view::reach]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.reach_loop
  (iter : core.ops.range.Range Std.Usize) (ranks : Slice Std.U64) (x : Std.U64)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => view.reach_loop.body ranks x iter1 count1)
    (iter, count)

/-- [rime_earned::view::reach]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.reach (ranks : Slice Std.U64) (x : Std.U64) : Result Std.Usize := do
  let i := Slice.len ranks
  view.reach_loop { start := 0#usize, «end» := i } ranks x 0#usize

/-- [rime_earned::view::edge]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.edge_loop.body
  (ranks : Slice Std.U64) (m : Std.Usize) (lo : Std.U64) (hi : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64) Std.U64)
  := do
  let i ← hi - lo
  if i > 1#u64
  then
    let i1 ← lo + hi
    let mid ← i1 / 2#u64
    let i2 ← view.reach ranks mid
    if i2 >= m
    then ok (cont (mid, hi))
    else ok (cont (lo, mid))
  else ok (done lo)

/-- [rime_earned::view::edge]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.edge_loop
  (ranks : Slice Std.U64) (m : Std.Usize) (lo : Std.U64) (hi : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (lo1, hi1) => view.edge_loop.body ranks m lo1 hi1)
    (lo, hi)

/-- [rime_earned::view::edge]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.edge (ranks : Slice Std.U64) (m : Std.Usize) : Result Std.U64 := do
  let hi ← 1#u64 <<< 40#i32
  view.edge_loop ranks m 0#u64 hi

/-- [rime_earned::view::put_reached]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.put_reached_loop.body
  (ranks : Slice Std.U64) (x : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize ranks i
    if i1 >= x
    then
      let i2 ← lift (UScalar.cast .U8 i)
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::view::put_reached]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.put_reached_loop
  (iter : core.ops.range.Range Std.Usize) (ranks : Slice Std.U64) (x : Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => view.put_reached_loop.body ranks x iter1 out1)
    (iter, out)

/-- [rime_earned::view::put_reached]:
    Source: 'rime-earned/src/view.rs' -/
@[reducible]
def _root_.rime_earned.view.put_reached
  (ranks : Slice Std.U64) (x : Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  view.put_reached_loop { start := 0#usize, «end» := 256#usize } ranks x out

/-- [rime_earned::view::places]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.places_loop.body
  (i : Std.Usize) (gains : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (keys : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  («at» : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some s =>
    let i1 ← 256#usize * s
    let i2 ← s + 1#usize
    let i3 ← 256#usize * i2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        gains { start := i1, «end» := i3 }
    let i4 ← 1024#usize * s
    let i5 ← s + 1#usize
    let i6 ← 1024#usize * i5
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        keys { start := i4, «end» := i6 }
    let ranks ← view.ranks s1 s2
    let s3 := alloc.vec.Vec.deref ranks
    let s4 := alloc.vec.Vec.deref ranks
    let i7 ← view.edge s4 i
    let at1 ← view.put_reached s3 i7 «at»
    ok (cont (iter1, keys, at1))

/-- [rime_earned::view::places]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.places_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (gains : alloc.vec.Vec Std.U8)
  (keys : capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  («at» : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, keys1, at1) => view.places_loop.body i gains iter1 keys1 at1)
    (iter, keys, «at»)

/-- [rime_earned::view::places]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.places
  (row : params.Row) (vw : Array Std.U8 64#usize) (seeds : Slice Std.U8)
  (j : Std.U16) (base : Slice Std.U16) (o : Slice Std.U32) :
  Result (Option params.Places)
  := do
  let gains ← view.gains row base o
  let s := alloc.vec.Vec.deref gains
  let i ← view.score row s
  if i > row.s0
  then ok none
  else
    let s1 ←
      lift (Array.to_slice
        (Array.make 5#usize [ 111#u8, 114#u8, 100#u8, 101#u8, 114#u8 ]))
    let f ← frame.h s1
    let s2 ← lift (Array.to_slice vw)
    let f1 ← frame.Framed.part f s2
    let f2 ← frame.Framed.part f1 seeds
    let f3 ← frame.Framed.word f2 j
    let i1 ← params.Row.scored row
    let i2 ← 1024#usize * i1
    let keys ← frame.Framed.stream f3 i2
    let i3 ← params.Row.places row
    let «at» := alloc.vec.Vec.with_capacity Std.U8 i3
    let i4 ← params.Row.scored row
    let at1 ←
      view.places_loop { start := 0#usize, «end» := i4 } row.m gains keys «at»
    let i5 := alloc.vec.Vec.len at1
    let i6 ← params.Row.refined row
    if i5 = i6
    then ok (some { m := row.m, «at» := at1 })
    else ok none

/-- [rime_earned::view::first]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.first
  (g : group.Group) (fd : Array Std.U8 64#usize) (set : Std.U64)
  (list : Slice Std.U8) (sums : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 118#u8, 105#u8, 101#u8, 119#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice fd)
  let x ← frame.Framed.part f1 s2
  let b ←
    params.Kind.Insts.CoreCmpPartialEqKind.eq g.row.kind params.Kind.Fixed
  if b
  then
    let f2 ← frame.Framed.part x list
    let f3 ← frame.Framed.part f2 sums
    frame.Framed.public 64#usize f3
  else
    let a ← lift (core.num.U64.to_le_bytes set)
    let s3 ← lift (Array.to_slice a)
    let f2 ← frame.Framed.part x s3
    let f3 ← frame.Framed.part f2 list
    let f4 ← frame.Framed.part f3 sums
    frame.Framed.public 64#usize f4

/-- [rime_earned::view::second]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.second
  (row : params.Row) (vw : Array Std.U8 64#usize) (seeds : Slice Std.U8)
  (named : Slice Std.U8) (offsets : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let b ← params.Kind.Insts.CoreCmpPartialEqKind.eq row.kind params.Kind.Fixed
  if b
  then ok vw
  else
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 118#u8, 105#u8, 101#u8, 119#u8, 50#u8 ]))
    let f ← frame.h s
    let s1 ← lift (Array.to_slice vw)
    let f1 ← frame.Framed.part f s1
    let f2 ← frame.Framed.part f1 seeds
    let f3 ← frame.Framed.part f2 named
    let f4 ← frame.Framed.part f3 offsets
    frame.Framed.public 64#usize f4

/-- [rime_earned::view::third]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.third
  (row : params.Row) (vw : Array Std.U8 64#usize) (mu : Array Std.U8 64#usize)
  (live : Slice Std.U8) (sums : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let b ← params.Kind.Insts.CoreCmpPartialEqKind.eq row.kind params.Kind.Fixed
  if b
  then ok vw
  else
    let s ←
      lift (Array.to_slice
        (Array.make 5#usize [ 118#u8, 105#u8, 101#u8, 119#u8, 51#u8 ]))
    let f ← frame.h s
    let s1 ← lift (Array.to_slice vw)
    let f1 ← frame.Framed.part f s1
    let s2 ← lift (Array.to_slice mu)
    let f2 ← frame.Framed.part f1 s2
    let f3 ← frame.Framed.part f2 live
    let f4 ← frame.Framed.part f3 sums
    frame.Framed.public 64#usize f4

/-- [rime_earned::view::members]: loop body 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop_body]
def _root_.rime_earned.view.members_loop.body
  (row : params.Row) (set : Std.U64) (iter : core.ops.range.Range Std.U16)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← set >>> b
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let i2 ← params.Row.first_party row
      let i3 ← b + i2
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::view::members]: loop 0:
    Source: 'rime-earned/src/view.rs' -/
@[rust_loop]
def _root_.rime_earned.view.members_loop
  (iter : core.ops.range.Range Std.U16) (row : params.Row) (set : Std.U64)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => view.members_loop.body row set iter1 out1)
    (iter, out)

/-- [rime_earned::view::members]:
    Source: 'rime-earned/src/view.rs' -/
@[reducible]
def _root_.rime_earned.view.members
  (row : params.Row) (set : Std.U64) : Result (alloc.vec.Vec Std.U16) := do
  view.members_loop { start := 0#u16, «end» := 64#u16 } row set
    (alloc.vec.Vec.new Std.U16)

/-- [rime_earned::view::quorum]:
    Source: 'rime-earned/src/view.rs' -/
def _root_.rime_earned.view.quorum (row : params.Row) (set : Std.U64) : Result Bool := do
  let i ← set >>> row.n
  if i = 0#u64
  then
    let v ← view.members row set
    let i1 := alloc.vec.Vec.len v
    ok (i1 = row.t)
  else ok false

end rime_earned
