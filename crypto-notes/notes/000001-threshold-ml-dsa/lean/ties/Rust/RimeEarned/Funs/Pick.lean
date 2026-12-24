-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedSpectrum
import Rust.RimeEarned.Funs.Frame
import Rust.RimeEarned.Funs.Params
import Rust.Std.Extra.IsqrtWords
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pick::centred]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.centred (a : Std.U32) : Result Std.I32 := do
  let i ← params.CELL / 2#u32
  let i1 ← a + i
  let i2 ← i1 - 1#u32
  let i3 ← i2 % params.CELL
  let i4 ← lift (UScalar.hcast .I32 i3)
  let i5 ← params.CELL / 2#u32
  let i6 ← i5 - 1#u32
  let i7 ← lift (UScalar.hcast .I32 i6)
  i4 - i7

/-- [rime_earned::pick::{rime_earned::pick::Width}::tri]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.Width.tri (self : pick.Width) (v : Std.I32) : Result Std.U32 := do
  let i ← params.CELL / 2#u32
  let i1 ← I64.Insts.CoreConvertFromU32.from i
  let i2 ← core.num.I32.unsigned_abs v
  let i3 ← I64.Insts.CoreConvertFromU32.from i2
  let d ← i1 - i3
  let i4 ← self.w - d
  let i5 ← core.cmp.Ord.max.trait_default core.cmp.OrdI64 i4 0#i64
  let i6 ← 2#i64 * self.w
  let i7 ← core.cmp.Ord.min.trait_default core.cmp.OrdI64 i5 i6
  let i8 ← lift (IScalar.hcast .U64 i7)
  let i9 ← i8 * self.inverse
  let i10 ← i9 >>> 32#i32
  let s ← lift (UScalar.cast .U32 i10)
  if s <= 256#u32
  then s * s
  else
    let i11 ← 1#u32 <<< 17#i32
    let i12 ← 512#u32 - s
    let i13 ← 512#u32 - s
    let i14 ← i12 * i13
    i11 - i14

/-- [rime_earned::pick::{rime_earned::pick::Width}::new]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.Width.new (square : Std.U64) : Result pick.Width := do
  let w ← core.num.U64.isqrt square
  let i ← lift (UScalar.hcast .I64 w)
  let i1 ← 1#u64 <<< 40#i32
  let i2 ← i1 / w
  ok { w := i, inverse := i2 }

/-- [rime_earned::pick::put_cost]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.put_cost_loop.body
  (all : Slice (Std.U16 × Std.U32)) (cost : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let (_, i) ← Slice.index_usize all a
    if i = cost
    then
      let (i1, _) ← Slice.index_usize all a
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::pick::put_cost]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.put_cost_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice (Std.U16 × Std.U32))
  (cost : Std.U32) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => pick.put_cost_loop.body all cost iter1 out1)
    (iter, out)

/-- [rime_earned::pick::put_cost]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.put_cost
  (all : Slice (Std.U16 × Std.U32)) (cost : Std.U32)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := Slice.len all
  pick.put_cost_loop { start := 0#usize, «end» := i } all cost out

/-- [rime_earned::pick::MOVE]
    Source: 'rime-earned/src/pick.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.pick.MOVE : Std.U32 := 3#u32

/-- [rime_earned::pick::NEAR]
    Source: 'rime-earned/src/pick.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.pick.NEAR : Std.Usize := 16#usize

/-- [rime_earned::pick::ranks_of]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.ranks_of_loop.body
  (x : Std.U32) (iter : core.ops.range.Range Std.U32) (set : Std.U16)
  (size : Std.U32) (cost : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U16 × Std.U32 ×
    Std.U32) (Std.U16 × Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (set, size, cost))
  | some r =>
    let i ← 15#u32 - r
    let i1 ← x >>> i
    let bit ← lift (i1 &&& 1#u32)
    let i2 ← lift (UScalar.cast .U16 bit)
    let i3 ← i2 <<< r
    let set1 ← lift (set ||| i3)
    let size1 ← size + bit
    let i4 ← r + pick.MOVE
    let i5 ← bit * i4
    let cost1 ← cost + i5
    ok (cont (iter1, set1, size1, cost1))

/-- [rime_earned::pick::ranks_of]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.ranks_of_loop
  (iter : core.ops.range.Range Std.U32) (x : Std.U32) (set : Std.U16)
  (size : Std.U32) (cost : Std.U32) :
  Result (Std.U16 × Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, set1, size1, cost1) => pick.ranks_of_loop.body x iter1 set1
      size1 cost1)
    (iter, set, size, cost)

/-- [rime_earned::pick::ranks_of]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.ranks_of (x : Std.U32) : Result (Std.U16 × Std.U32 × Std.U32) := do
  let i ← lift (UScalar.cast .U32 pick.NEAR)
  pick.ranks_of_loop { start := 0#u32, «end» := i } x 0#u16 0#u32 0#u32

/-- [rime_earned::pick::MOVES]
    Source: 'rime-earned/src/pick.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.pick.MOVES : Std.U32 := 5#u32

/-- [rime_earned::pick::small_sets]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.small_sets_loop.body
  (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec (Std.U16 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec (Std.U16
    × Std.U32))) (alloc.vec.Vec (Std.U16 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some back =>
    let i ← 1#u32 <<< pick.NEAR
    let i1 ← i - 1#u32
    let i2 ← i1 - back
    let (set, size, cost) ← pick.ranks_of i2
    if size <= pick.MOVES
    then let out1 ← alloc.vec.Vec.push out (set, cost)
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::pick::small_sets]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.small_sets_loop
  (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec (Std.U16 × Std.U32)) :
  Result (alloc.vec.Vec (Std.U16 × Std.U32))
  := do
  loop
    (fun (iter1, out1) => pick.small_sets_loop.body iter1 out1)
    (iter, out)

/-- [rime_earned::pick::small_sets]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.small_sets : Result (alloc.vec.Vec (Std.U16 × Std.U32)) := do
  let i ← 1#u32 <<< pick.NEAR
  pick.small_sets_loop { start := 0#u32, «end» := i } (alloc.vec.Vec.new
    (Std.U16 × Std.U32))

/-- [rime_earned::pick::moves]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.moves_loop.body
  (count : Std.Usize) (all : alloc.vec.Vec (Std.U16 × Std.U32))
  (out : alloc.vec.Vec Std.U16) (cost : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U16) × Std.U32) (alloc.vec.Vec
    Std.U16))
  := do
  let i := alloc.vec.Vec.len out
  if i < count
  then
    let s := alloc.vec.Vec.deref all
    let out1 ← pick.put_cost s cost out
    let cost1 ← cost + 1#u32
    ok (cont (out1, cost1))
  else ok (done out)

/-- [rime_earned::pick::moves]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.moves_loop
  (count : Std.Usize) (all : alloc.vec.Vec (Std.U16 × Std.U32))
  (out : alloc.vec.Vec Std.U16) (cost : Std.U32) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (out1, cost1) => pick.moves_loop.body count all out1 cost1)
    (out, cost)

/-- [rime_earned::pick::moves]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.moves (count : Std.Usize) : Result (alloc.vec.Vec Std.U16) := do
  let all ← pick.small_sets
  let out ← pick.moves_loop count all (alloc.vec.Vec.new Std.U16) 0#u32
  alloc.vec.Vec.truncate Global out count

/-- [rime_earned::pick::ball]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.ball_loop.body
  (tau : Std.Usize) (b : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × Std.Usize) ((Array Std.U32 256#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, n))
  | some t =>
    let i ← Array.index_usize b t
    let j ← lift (core.convert.num.FromUsizeU8.from i)
    if n < tau
    then
      let i1 ← 256#usize - tau
      let i2 ← i1 + n
      if j <= i2
      then
        let i3 ← Array.index_usize c j
        let i4 ← 256#usize - tau
        let i5 ← i4 + n
        let c1 ← Array.update c i5 i3
        let i6 ← n / 8#usize
        let i7 ← Array.index_usize b i6
        let i8 ← n % 8#usize
        let i9 ← i7 >>> i8
        let i10 ← lift (i9 &&& 1#u8)
        let i11 ← if i10 = 1#u8
                  then mldsa.ring.Q - 1#u32
                  else ok 1#u32
        let a ← Array.update c1 j i11
        let n1 ← n + 1#usize
        ok (cont (iter1, a, n1))
      else ok (cont (iter1, c, n))
    else ok (cont (iter1, c, n))

/-- [rime_earned::pick::ball]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.ball_loop
  (iter : core.ops.range.Range Std.Usize) (tau : Std.Usize)
  (b : Array Std.U8 256#usize) (c : Array Std.U32 256#usize) (n : Std.Usize) :
  Result ((Array Std.U32 256#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, c1, n1) => pick.ball_loop.body tau b iter1 c1 n1)
    (iter, c, n)

/-- [rime_earned::pick::ball]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.ball
  (ctilde : Slice Std.U8) (tau : Std.Usize) :
  Result (Option (Array Std.U32 256#usize))
  := do
  let b := Array.repeat 256#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let s1 ← capped.hash.shake256 ctilde s
  let c := Array.repeat 256#usize 0#u32
  let b1 := to_slice_mut_back s1
  let (c1, n) ←
    pick.ball_loop { start := 8#usize, «end» := 256#usize } tau b1 c 0#usize
  if n = tau
  then ok (some c1)
  else ok none

/-- [rime_earned::pick::short]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.short
  (ctilde : Slice Std.U8) (tau : Std.Usize) :
  Result (Option (Array Std.U32 256#usize))
  := do
  let o ← pick.ball ctilde tau
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Array.index_usize val 0#usize
    if i != 1#u32
    then ok none
    else let val1 ← Array.update val 0#usize 0#u32
         ok (some val1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.U32 256#usize) residual

/-- [rime_earned::pick::{impl core::clone::Clone for rime_earned::pick::Fit}::clone]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.Fit.Insts.CoreCloneClone.clone
  (self : pick.Fit) : Result pick.Fit := do
  let a ← core.array.CloneArray.clone core.clone.CloneU32 self.c
  let a1 ← core.array.CloneArray.clone core.clone.CloneU32 self.spec
  ok { c := a, spec := a1 }

/-- Trait implementation: [rime_earned::pick::{impl core::clone::Clone for rime_earned::pick::Fit}]
    Source: 'rime-earned/src/pick.rs' -/
@[reducible]
def _root_.rime_earned.pick.Fit.Insts.CoreCloneClone : core.clone.Clone pick.Fit := {
  clone := pick.Fit.Insts.CoreCloneClone.clone
}

/-- [rime_earned::pick::flat]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.flat_loop.body
  (auto : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (squares : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares)
  | some j =>
    let i ← Array.index_usize auto j
    let i1 ← Array.index_usize auto j
    let i2 ← lift (core.num.I32.wrapping_mul i i1)
    let squares1 ← lift (core.num.I32.wrapping_add squares i2)
    ok (cont (iter1, squares1))

/-- [rime_earned::pick::flat]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.flat_loop
  (iter : core.ops.range.Range Std.Usize) (auto : Array Std.I32 128#usize)
  (squares : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, squares1) => pick.flat_loop.body auto iter1 squares1)
    (iter, squares)

/-- [rime_earned::pick::flat]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.flat
  (row : params.Row) (auto : Array Std.I32 128#usize) : Result Bool := do
  let squares ←
    pick.flat_loop { start := 1#usize, «end» := capped.spectrum.ROOTS } auto
      0#i32
  let i ← lift (IScalar.hcast .U32 squares)
  ok (i <= row.squares)

/-- [rime_earned::pick::low]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.low_loop.body
  (row : params.Row) (spec : Array Std.U32 128#usize)
  (iter : core.ops.range.Range Std.Usize) («over» : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some t =>
    let i ← Array.index_usize spec t
    ok (cont (iter1, «over» || (i > row.peak)))

/-- [rime_earned::pick::low]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.low_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (spec : Array Std.U32 128#usize) («over» : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, over1) => pick.low_loop.body row spec iter1 over1)
    (iter, «over»)

/-- [rime_earned::pick::low]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.low
  (row : params.Row) (spec : Array Std.U32 128#usize) : Result Bool := do
  let «over» ←
    pick.low_loop { start := 0#usize, «end» := capped.spectrum.ROOTS } row spec
      false
  ok (¬ «over»)

/-- [rime_earned::pick::fit]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.fit
  (row : params.Row) (tables : capped.spectrum.Tables) (ctilde : Slice Std.U8)
  :
  Result (Option pick.Fit)
  := do
  let i ← params.Row.terms row
  let i1 ← i + 1#usize
  let o ← pick.short ctilde i1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let sparse ← capped.spectrum.Sparse.of val
    let a ← capped.spectrum.Sparse.auto sparse
    let b ← pick.flat row a
    if b
    then
      let spec ← capped.spectrum.Sparse.spectrum sparse tables
      let b1 ← pick.low row spec
      if b1
      then ok (some { c := val, spec })
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      pick.Fit residual

/-- [rime_earned::pick::{impl core::clone::Clone for rime_earned::pick::Width}::clone]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.Width.Insts.CoreCloneClone.clone
  (self : pick.Width) : Result pick.Width := do
  ok self

/-- Trait implementation: [rime_earned::pick::{impl core::clone::Clone for rime_earned::pick::Width}]
    Source: 'rime-earned/src/pick.rs' -/
@[reducible]
def _root_.rime_earned.pick.Width.Insts.CoreCloneClone : core.clone.Clone pick.Width := {
  clone := pick.Width.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::pick::{impl core::marker::Copy for rime_earned::pick::Width}]
    Source: 'rime-earned/src/pick.rs' -/
@[reducible]
def _root_.rime_earned.pick.Width.Insts.CoreMarkerCopy : core.marker.Copy pick.Width := {
  cloneInst := pick.Width.Insts.CoreCloneClone
}

/-- [rime_earned::pick::{rime_earned::pick::Width}::of]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.Width.of (row : params.Row) (b : Std.U64) : Result pick.Width := do
  let i ← lift (UScalar.cast .U64 row.t)
  let i1 ← 6#u64 * i
  let i2 ← i1 <<< 40#i32
  let i3 ← i2 / b
  pick.Width.new i3

/-- [rime_earned::pick::{impl core::clone::Clone for rime_earned::pick::Pick}::clone]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.Pick.Insts.CoreCloneClone.clone
  (self : pick.Pick) : Result pick.Pick := do
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneU32) self.w1
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.ctilde
  let f ← pick.Fit.Insts.CoreCloneClone.clone self.fit
  ok { w1 := v, ctilde := v1, fit := f }

/-- Trait implementation: [rime_earned::pick::{impl core::clone::Clone for rime_earned::pick::Pick}]
    Source: 'rime-earned/src/pick.rs' -/
@[reducible]
def _root_.rime_earned.pick.Pick.Insts.CoreCloneClone : core.clone.Clone pick.Pick := {
  clone := pick.Pick.Insts.CoreCloneClone.clone
}

/-- [rime_earned::pick::point]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.point_loop0.body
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
  (base : Slice Std.U16) (top : Slice Std.U8) (o : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done a)
  | some p =>
    let l ←
      params.Row.steps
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
        } p
    let i47 ← Slice.index_usize base p
    let i48 ← lift (core.convert.num.FromU32U16.from i47)
    let i49 ← 16#u32 * l
    let i50 ← i48 + i49
    let i51 ← Slice.index_usize top p
    let i52 ← lift (core.convert.num.FromU32U8.from i51)
    let i53 ← l * i52
    let i54 ← i50 - i53
    let i55 ← 16#u32 * l
    let k1 ← i54 % i55
    let i56 ← params.CELL / l
    let i57 ← i56 * k1
    let i58 ← Slice.index_usize o p
    let i59 ← i57 + i58
    let a1 ← alloc.vec.Vec.push a i59
    ok (cont (iter1, a1))

/-- [rime_earned::pick::point]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.point_loop0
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
  (v1 : alloc.vec.Vec params.Size) (base : Slice Std.U16) (top : Slice Std.U8)
  (o : Slice Std.U32) (a : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, a1) => pick.point_loop0.body i k s i1 i2 i3 i4 i5 i6 i7 i8 i9
      i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 i27
      i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44 i45
      i46 v v1 base top o iter1 a1)
    (iter, a)

/-- [rime_earned::pick::point]: loop body 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.point_loop1.body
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
  (sum : Slice Std.U16) (fine : Slice Std.U16) (i47 : Std.Usize)
  (v2 : alloc.vec.Vec Std.U8) (half : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i48 =>
    let i49 ← Slice.index_usize sum i48
    let i50 ← lift (core.convert.num.FromU32U16.from i49)
    let i51 ← 32#u32 * i11
    let i52 ← i50 + i51
    let i53 ← Slice.index_usize fine i48
    let i54 ← lift (core.convert.num.FromU32U16.from i53)
    let i55 ← i52 - i54
    let i56 ← i55 + half
    let r ← i56 % i11
    let i57 ← mldsa.ring.Q - 1#u32
    let i58 ←
      params.Row.fine_step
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
        }
    let i59 ← i58 * r
    let i60 ← i57 + i59
    let i61 ←
      params.Row.fine_step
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
        }
    let i62 ← i61 * half
    let i63 ← i60 - i62
    let i64 ← params.Places.place { m := i47, «at» := v2 } i48
    let (i65, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) a
        i64
    let i66 ← i65 + i63
    let a1 := index_mut_back i66
    ok (cont (iter1, a1))

/-- [rime_earned::pick::point]: loop 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.point_loop1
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
  (v1 : alloc.vec.Vec params.Size) (sum : Slice Std.U16) (fine : Slice Std.U16)
  (i47 : Std.Usize) (v2 : alloc.vec.Vec Std.U8) (half : Std.U32)
  (a : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, a1) => pick.point_loop1.body i k s i1 i2 i3 i4 i5 i6 i7 i8 i9
      i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 i27
      i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44 i45
      i46 v v1 sum fine i47 v2 half iter1 a1)
    (iter, a)

/-- [rime_earned::pick::point]: loop body 2:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.point_loop2.body
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some p =>
    let i ← mldsa.ring.Q - 1#u32
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) a
        p
    let i2 ← i1 % i
    let a1 := index_mut_back i2
    ok (cont (iter1, a1))

/-- [rime_earned::pick::point]: loop 2:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.point_loop2
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, a1) => pick.point_loop2.body iter1 a1)
    (iter, a)

/-- [rime_earned::pick::point]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.point
  (row : params.Row) (base : Slice Std.U16) (top : Slice Std.U8)
  (sum : Slice Std.U16) (fine : Slice Std.U16) (places : params.Places)
  (o : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let half ← row.fine / 2#u32
  let i ← params.Row.places row
  let a := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← params.Row.places row
  let a1 ←
    pick.point_loop0 { start := 0#usize, «end» := i1 } row.number row.kind
      row.set row.t row.n row.h row.b1 row.bw row.ba row.bb row.l0 row.l
      row.ratio row.fine row.m row.hw row.ha row.hb row.cw row.ca row.cb 
      row.d0 row.cap row.s0 row.ng row.nk row.listed row.peak row.squares 
      row.k row.price row.ceiling row.lm row.x1 row.x2 row.p1 row.p2 
      row.gam row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr row.fm row.fe 
      row.nc row.lv row.dl row.counts row.sizes base top o a
  let i2 := alloc.vec.Vec.len places.at
  let a2 ←
    pick.point_loop1 { start := 0#usize, «end» := i2 } row.number row.kind
      row.set row.t row.n row.h row.b1 row.bw row.ba row.bb row.l0 row.l
      row.ratio row.fine row.m row.hw row.ha row.hb row.cw row.ca row.cb 
      row.d0 row.cap row.s0 row.ng row.nk row.listed row.peak row.squares 
      row.k row.price row.ceiling row.lm row.x1 row.x2 row.p1 row.p2 
      row.gam row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr row.fm row.fe 
      row.nc row.lv row.dl row.counts row.sizes sum fine places.m places.at
      half a1
  let i3 := alloc.vec.Vec.len a2
  pick.point_loop2 { start := 0#usize, «end» := i3 } a2

/-- [rime_earned::pick::largest]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.largest_loop.body
  (keys : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (best : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done best)
  | some i =>
    let i1 ← Slice.index_usize keys i
    let i2 ← Slice.index_usize keys best
    if i1 > i2
    then ok (cont (iter1, i))
    else ok (cont (iter1, best))

/-- [rime_earned::pick::largest]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.largest_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice Std.U32)
  (best : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, best1) => pick.largest_loop.body keys iter1 best1)
    (iter, best)

/-- [rime_earned::pick::largest]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.largest (keys : Slice Std.U32) : Result Std.Usize := do
  let i := Slice.len keys
  pick.largest_loop { start := 1#usize, «end» := i } keys 0#usize

/-- [rime_earned::pick::near]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.near_loop0.body
  (x : Slice Std.I32) (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (keys : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some i1 =>
    let i2 ← params.Places.place { m := i, «at» := v } i1
    let i3 ← Slice.index_usize x i2
    let i4 ← 2#i32 * i3
    let i5 ← i4 - 1#i32
    let i6 ← core.num.I32.unsigned_abs i5
    let keys1 ← alloc.vec.Vec.push keys i6
    ok (cont (iter1, keys1))

/-- [rime_earned::pick::near]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.near_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, keys1) => pick.near_loop0.body x i v iter1 keys1)
    (iter, keys)

/-- [rime_earned::pick::near]: loop body 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.near_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (keys : alloc.vec.Vec Std.U32)
  (out : Array Std.Usize 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (Array Std.Usize 16#usize)) (Array Std.Usize 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let s := alloc.vec.Vec.deref keys
    let i1 ← pick.largest s
    let i2 ← params.Places.place { m := i, «at» := v } i1
    let a1 ← Array.update out a i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        keys i1
    let keys1 := index_mut_back 0#u32
    ok (cont (iter1, keys1, a1))

/-- [rime_earned::pick::near]: loop 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.near_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (keys : alloc.vec.Vec Std.U32)
  (out : Array Std.Usize 16#usize) :
  Result (Array Std.Usize 16#usize)
  := do
  loop
    (fun (iter1, keys1, out1) => pick.near_loop1.body i v iter1 keys1 out1)
    (iter, keys, out)

/-- [rime_earned::pick::near]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.near
  (x : Slice Std.I32) (places : params.Places) :
  Result (Array Std.Usize 16#usize)
  := do
  let i := alloc.vec.Vec.len places.at
  let keys := alloc.vec.Vec.with_capacity Std.U32 i
  let out := Array.repeat 16#usize 0#usize
  let i1 := alloc.vec.Vec.len places.at
  let keys1 ←
    pick.near_loop0 { start := 0#usize, «end» := i1 } x places.m places.at keys
  pick.near_loop1 { start := 0#usize, «end» := pick.NEAR } places.m places.at
    keys1 out

/-- [rime_earned::pick::moved]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.moved_loop.body
  (x : Slice Std.I32) (near : Array Std.Usize 16#usize) (n : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← n >>> a
    let i1 ← lift (i &&& 1#u16)
    if i1 = 1#u16
    then
      let i2 ← Array.index_usize near a
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) out
          i2
      let i4 ← Array.index_usize near a
      let i5 ← Slice.index_usize x i4
      let i6 ← if i5 > 0#i32
               then ok 1#u8
               else ok 15#u8
      let i7 ← i3 + i6
      let i8 ← Array.index_usize near a
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          out i8
      let i9 ← lift (i7 &&& 15#u8)
      let out1 := index_mut_back i9
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::pick::moved]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.moved_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32)
  (near : Array Std.Usize 16#usize) (n : Std.U16) (out : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pick.moved_loop.body x near n iter1 out1)
    (iter, out)

/-- [rime_earned::pick::moved]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.moved
  (w1 : Slice Std.U8) (x : Slice Std.I32) (near : Array Std.Usize 16#usize)
  (n : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 w1
  pick.moved_loop { start := 0#usize, «end» := pick.NEAR } x near n out

/-- [rime_earned::pick::value]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.value_loop.body
  (w1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (input : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some p =>
    let i ← 2#usize * p
    let i1 ← Slice.index_usize w1 i
    let i2 ← 2#usize * p
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize w1 i3
    let i5 ← 16#u8 * i4
    let i6 ← i1 + i5
    let input1 ← alloc.vec.Vec.push input i6
    ok (cont (iter1, input1))

/-- [rime_earned::pick::value]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.value_loop
  (iter : core.ops.range.Range Std.Usize) (w1 : Slice Std.U8)
  (input : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, input1) => pick.value_loop.body w1 iter1 input1)
    (iter, input)

/-- [rime_earned::pick::value]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.value
  (mu : Array Std.U8 64#usize) (w1 : Slice Std.U8) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len w1
  let i1 ← i / 2#usize
  let i2 ← 64#usize + i1
  let input := alloc.vec.Vec.with_capacity Std.U8 i2
  let ctilde ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let s ← lift (Array.to_slice mu)
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
  let i3 := Slice.len w1
  let i4 ← i3 / 2#usize
  let input2 ← pick.value_loop { start := 0#usize, «end» := i4 } w1 input1
  let s1 := alloc.vec.Vec.deref input2
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut ctilde)
  let s3 ← capped.hash.shake256 s1 s2
  ok (deref_mut_back s3)

/-- [rime_earned::pick::candidates]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.candidates_loop.body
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
  (t : capped.spectrum.Tables) (v2 : alloc.vec.Vec Std.U16)
  (mu : Array Std.U8 64#usize) (w1 : Slice Std.U8) (x : Slice Std.I32)
  (near : Array Std.Usize 16#usize) (out : alloc.vec.Vec pick.Candidate)
  (a : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec pick.Candidate) × Std.Usize)
    (alloc.vec.Vec pick.Candidate))
  := do
  let i47 := alloc.vec.Vec.len v2
  if a < i47
  then
    let i48 := alloc.vec.Vec.len out
    if i48 < i22
    then
      let i49 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v2
          a
      let v3 ← pick.moved w1 x near i49
      let s1 := alloc.vec.Vec.deref v3
      let i50 ←
        params.Row.tilde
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
          }
      let ctilde ← pick.value mu s1 i50
      let s2 := alloc.vec.Vec.deref ctilde
      let o ←
        pick.fit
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
          } t s2
      let out1 ←
        match o with
        | none => ok out
        | some fit =>
          do
          let i51 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
              v2 a
          alloc.vec.Vec.push out ({ n := i51, ctilde, fit } : pick.Candidate)
      let a1 ← a + 1#usize
      ok (cont (out1, a1))
    else ok (done out)
  else ok (done out)

/-- [rime_earned::pick::candidates]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.candidates_loop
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
  (t : capped.spectrum.Tables) (v2 : alloc.vec.Vec Std.U16)
  (mu : Array Std.U8 64#usize) (w1 : Slice Std.U8) (x : Slice Std.I32)
  (near : Array Std.Usize 16#usize) (out : alloc.vec.Vec pick.Candidate)
  (a : Std.Usize) :
  Result (alloc.vec.Vec pick.Candidate)
  := do
  loop
    (fun (out1, a1) => pick.candidates_loop.body i k s i1 i2 i3 i4 i5 i6 i7 i8
      i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26
      i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44
      i45 i46 v v1 t v2 mu w1 x near out1 a1)
    (out, a)

/-- [rime_earned::pick::candidates]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.candidates
  (g : group.Group) (mu : Array Std.U8 64#usize) (w1 : Slice Std.U8)
  (x : Slice Std.I32) (near : Array Std.Usize 16#usize) :
  Result (alloc.vec.Vec pick.Candidate)
  := do
  let out := alloc.vec.Vec.with_capacity pick.Candidate g.row.ng
  pick.candidates_loop g.row.number g.row.kind g.row.set g.row.t g.row.n
    g.row.h g.row.b1 g.row.bw g.row.ba g.row.bb g.row.l0 g.row.l g.row.ratio
    g.row.fine g.row.m g.row.hw g.row.ha g.row.hb g.row.cw g.row.ca g.row.cb
    g.row.d0 g.row.cap g.row.s0 g.row.ng g.row.nk g.row.listed g.row.peak
    g.row.squares g.row.k g.row.price g.row.ceiling g.row.lm g.row.x1 
    g.row.x2 g.row.p1 g.row.p2 g.row.gam g.row.nb1 g.row.nb2 g.row.chi 
    g.row.a1 g.row.a2 g.row.nr g.row.fm g.row.fe g.row.nc g.row.lv g.row.dl
    g.row.counts g.row.sizes g.tables g.moves mu w1 x near out 0#usize

/-- [rime_earned::pick::widths]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.widths_loop0.body
  (wide : pick.Width) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec pick.Width) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pick.Width)) (alloc.vec.Vec pick.Width))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pick.Width) out p
    let out1 := index_mut_back wide
    ok (cont (iter1, out1))

/-- [rime_earned::pick::widths]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.widths_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pick.Width)
  (wide : pick.Width) :
  Result (alloc.vec.Vec pick.Width)
  := do
  loop
    (fun (iter1, out1) => pick.widths_loop0.body wide iter1 out1)
    (iter, out)

/-- [rime_earned::pick::widths]: loop body 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.widths_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U8) (fine : pick.Width)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pick.Width) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pick.Width)) (alloc.vec.Vec pick.Width))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← params.Places.place { m := i, «at» := v } i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pick.Width) out i2
    let out1 := index_mut_back fine
    ok (cont (iter1, out1))

/-- [rime_earned::pick::widths]: loop 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.widths_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec pick.Width)
  (fine : pick.Width) :
  Result (alloc.vec.Vec pick.Width)
  := do
  loop
    (fun (iter1, out1) => pick.widths_loop1.body i v fine iter1 out1)
    (iter, out)

/-- [rime_earned::pick::widths]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.widths
  (row : params.Row) (places : params.Places) :
  Result (alloc.vec.Vec pick.Width)
  := do
  let w ← pick.Width.of row row.ba
  let i ← params.Row.places row
  let out ← alloc.vec.from_elem pick.Width.Insts.CoreCloneClone w i
  let wide ← pick.Width.of row row.bw
  let fine ← pick.Width.of row row.bb
  let out1 ←
    pick.widths_loop0 { start := 0#usize, «end» := 256#usize } out wide
  let i1 := alloc.vec.Vec.len places.at
  pick.widths_loop1 { start := 0#usize, «end» := i1 } places.m places.at out1
    fine

/-- [rime_earned::pick::score]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.score_loop0.body
  (x : Slice Std.I32) (near : Array Std.Usize 16#usize) (c : pick.Candidate)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (pick.Candidate × (alloc.vec.Vec Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, v))
  | some a =>
    let i ← c.n >>> a
    let i1 ← lift (i &&& 1#u16)
    if i1 = 1#u16
    then
      let i2 ← Array.index_usize near a
      let i3 ← Slice.index_usize x i2
      let i4 ←
        if i3 > 0#i32
        then ok (UScalar.hcast .I32 params.CELL)
        else do
             let i5 ← lift (UScalar.hcast .I32 params.CELL)
             -. i5
      let i5 ← Array.index_usize near a
      let (i6, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
          v i5
      let i7 ← i6 - i4
      let v1 := index_mut_back i7
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [rime_earned::pick::score]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.score_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I32)
  (near : Array Std.Usize 16#usize) (c : pick.Candidate)
  (v : alloc.vec.Vec Std.I32) :
  Result (pick.Candidate × (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, v1) => pick.score_loop0.body x near c iter1 v1)
    (iter, v)

/-- [rime_earned::pick::score]: loop body 2:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.score_loop1_loop0.body
  (widths : Slice pick.Width) (v : alloc.vec.Vec Std.I32) (r : Std.Usize)
  (shift : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← 256#usize * r
    let i2 ← i1 + i
    let w ← Slice.index_usize widths i2
    let i3 ← 256#usize * r
    let i4 ← i3 + i
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v i4
    let i6 ← Array.index_usize shift i
    let i7 ← i5 + i6
    let i8 ← pick.Width.tri w i7
    let sum1 ← sum + i8
    ok (cont (iter1, sum1))

/-- [rime_earned::pick::score]: loop 2:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.score_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (widths : Slice pick.Width)
  (v : alloc.vec.Vec Std.I32) (sum : Std.U32) (r : Std.Usize)
  (shift : Array Std.I32 256#usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => pick.score_loop1_loop0.body widths v r shift iter1
      sum1)
    (iter, sum)

/-- [rime_earned::pick::score]: loop body 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.score_loop1.body
  (low : Slice (Array Std.I32 256#usize)) (widths : Slice pick.Width)
  (c : pick.Candidate) (v : alloc.vec.Vec Std.I32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let a ← Slice.index_usize low r
    let shift ← mldsa.ring.challenge_times c.fit.c a
    let sum1 ←
      pick.score_loop1_loop0 { start := 0#usize, «end» := 256#usize } widths v
        sum r shift
    ok (cont (iter1, sum1))

/-- [rime_earned::pick::score]: loop 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.score_loop1
  (iter : core.ops.range.Range Std.Usize)
  (low : Slice (Array Std.I32 256#usize)) (widths : Slice pick.Width)
  (c : pick.Candidate) (v : alloc.vec.Vec Std.I32) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => pick.score_loop1.body low widths c v iter1 sum1)
    (iter, sum)

/-- [rime_earned::pick::score]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.score
  (low : Slice (Array Std.I32 256#usize)) (widths : Slice pick.Width)
  (x : Slice Std.I32) (near : Array Std.Usize 16#usize) (c : pick.Candidate) :
  Result Std.U32
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneI32 x
  let (c1, v1) ←
    pick.score_loop0 { start := 0#usize, «end» := pick.NEAR } x near c v
  let i := Slice.len low
  pick.score_loop1 { start := 0#usize, «end» := i } low widths c1 v1 0#u32

/-- [rime_earned::pick::residue]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.residue_loop.body
  (b : Array Std.U8 64#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some back =>
    let i ← 256#usize * out
    let i1 ← 63#usize - back
    let i2 ← Array.index_usize b i1
    let i3 ← lift (core.convert.num.FromUsizeU8.from i2)
    let i4 ← i + i3
    let out1 ← i4 % k
    ok (cont (iter1, out1))

/-- [rime_earned::pick::residue]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.residue_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 64#usize)
  (k : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => pick.residue_loop.body b k iter1 out1)
    (iter, out)

/-- [rime_earned::pick::residue]:
    Source: 'rime-earned/src/pick.rs' -/
@[reducible]
def _root_.rime_earned.pick.residue
  (b : Array Std.U8 64#usize) (k : Std.Usize) : Result Std.Usize := do
  pick.residue_loop { start := 0#usize, «end» := 64#usize } b k 0#usize

/-- [rime_earned::pick::rank]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.rank_loop.body
  (scores : Slice Std.U32) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some b =>
    let i ← Slice.index_usize scores b
    let i1 ← Slice.index_usize scores a
    let (iter2, b1) ←
      if i < i1
      then ok (iter1, true)
      else
        do
        let i2 ← Slice.index_usize scores b
        let i3 ← Slice.index_usize scores a
        let b2 ← if i2 = i3
                 then ok (b < a)
                 else ok false
        ok (iter1, b2)
    let i2 ← lift (core.convert.num.FromUsizeBool.from b1)
    let count1 ← count + i2
    ok (cont (iter2, count1))

/-- [rime_earned::pick::rank]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.rank_loop
  (iter : core.ops.range.Range Std.Usize) (scores : Slice Std.U32)
  (a : Std.Usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => pick.rank_loop.body scores a iter1 count1)
    (iter, count)

/-- [rime_earned::pick::rank]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.rank (scores : Slice Std.U32) (a : Std.Usize) : Result Std.Usize := do
  let i := Slice.len scores
  pick.rank_loop { start := 0#usize, «end» := i } scores a 0#usize

/-- [rime_earned::pick::ranked]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.ranked_loop.body
  (scores : Slice Std.U32) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← pick.rank scores a
    if i = u
    then ok (cont (iter1, a))
    else ok (cont (iter1, out))

/-- [rime_earned::pick::ranked]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.ranked_loop
  (iter : core.ops.range.Range Std.Usize) (scores : Slice Std.U32)
  (u : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => pick.ranked_loop.body scores u iter1 out1)
    (iter, out)

/-- [rime_earned::pick::ranked]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.ranked
  (scores : Slice Std.U32) (u : Std.Usize) : Result Std.Usize := do
  let i := Slice.len scores
  pick.ranked_loop { start := 0#usize, «end» := i } scores u 0#usize

/-- [rime_earned::pick::rows]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.rows_loop.body
  (w1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← Slice.index_usize w1 p
    let i1 ← lift (core.convert.num.FromU32U8.from i)
    let i2 ← p / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out i2
    let i3 ← p % 256#usize
    let a1 ← Array.update a i3 i1
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_earned::pick::rows]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.rows_loop
  (iter : core.ops.range.Range Std.Usize) (w1 : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => pick.rows_loop.body w1 iter1 out1)
    (iter, out)

/-- [rime_earned::pick::rows]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.rows
  (w1 : Slice Std.U8) : Result (alloc.vec.Vec (Array Std.U32 256#usize)) := do
  let a := Array.repeat 256#usize 0#u32
  let i := Slice.len w1
  let i1 ← i / 256#usize
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i1
  let i2 := Slice.len w1
  pick.rows_loop { start := 0#usize, «end» := i2 } w1 out

/-- [rime_earned::pick::label]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.label
  (vw : Array Std.U8 64#usize) (seeds : Slice Std.U8) (j : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 112#u8, 105#u8, 99#u8, 107#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice vw)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.part f1 seeds
  let i ← lift (UScalar.cast .U16 j)
  let f3 ← frame.Framed.word f2 i
  frame.Framed.public 64#usize f3

/-- [rime_earned::pick::pick]: loop body 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.pick_loop0.body
  (a : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec Std.U8) (x : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.I32)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w1, x))
  | some p =>
    let i ← Slice.index_usize a p
    let i1 ← params.CELL / 2#u32
    let i2 ← i + i1
    let i3 ← i2 - 1#u32
    let i4 ← i3 / params.CELL
    let i5 ← i4 % 16#u32
    let i6 ← lift (UScalar.cast .U8 i5)
    let w11 ← alloc.vec.Vec.push w1 i6
    let i7 ← Slice.index_usize a p
    let i8 ← pick.centred i7
    let x1 ← alloc.vec.Vec.push x i8
    ok (cont (iter1, w11, x1))

/-- [rime_earned::pick::pick]: loop 0:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.pick_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (w1 : alloc.vec.Vec Std.U8) (x : alloc.vec.Vec Std.I32) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.I32))
  := do
  loop
    (fun (iter1, w11, x1) => pick.pick_loop0.body a iter1 w11 x1)
    (iter, w1, x)

/-- [rime_earned::pick::pick]: loop body 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pick.pick_loop1.body
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (x : alloc.vec.Vec Std.I32)
  (near : Array Std.Usize 16#usize) (found : alloc.vec.Vec pick.Candidate)
  (widths : alloc.vec.Vec pick.Width) (iter : core.ops.range.Range Std.Usize)
  (scores : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scores)
  | some b =>
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref widths
    let s2 := alloc.vec.Vec.deref x
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pick.Candidate) found b
    let i ← pick.score s s1 s2 near c
    let scores1 ← alloc.vec.Vec.push scores i
    ok (cont (iter1, scores1))

/-- [rime_earned::pick::pick]: loop 1:
    Source: 'rime-earned/src/pick.rs' -/
@[rust_loop]
def _root_.rime_earned.pick.pick_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) (x : alloc.vec.Vec Std.I32)
  (near : Array Std.Usize 16#usize) (found : alloc.vec.Vec pick.Candidate)
  (widths : alloc.vec.Vec pick.Width) (scores : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, scores1) => pick.pick_loop1.body v x near found widths iter1
      scores1)
    (iter, scores)

/-- [rime_earned::pick::pick]:
    Source: 'rime-earned/src/pick.rs' -/
def _root_.rime_earned.pick.pick
  (g : group.Group) (mu : Array Std.U8 64#usize)
  (label : Array Std.U8 64#usize) (a : Slice Std.U32) (places : params.Places)
  :
  Result (Option pick.Pick)
  := do
  let i := Slice.len a
  let w1 := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := Slice.len a
  let x := alloc.vec.Vec.with_capacity Std.I32 i1
  let i2 := Slice.len a
  let (w11, x1) ← pick.pick_loop0 { start := 0#usize, «end» := i2 } a w1 x
  let s := alloc.vec.Vec.deref x1
  let near ← pick.near s places
  let s1 := alloc.vec.Vec.deref w11
  let s2 := alloc.vec.Vec.deref x1
  let found ← pick.candidates g mu s1 s2 near
  let i3 := alloc.vec.Vec.len found
  if i3 < g.row.ng
  then ok none
  else
    let widths ← pick.widths g.row places
    let i4 := alloc.vec.Vec.len found
    let scores := alloc.vec.Vec.with_capacity Std.U32 i4
    let i5 := alloc.vec.Vec.len found
    let scores1 ←
      pick.pick_loop1 { start := 0#usize, «end» := i5 } g.low x1 near found
        widths scores
    let s3 := alloc.vec.Vec.deref scores1
    let i6 ← pick.residue label g.row.nk
    let i7 ← pick.ranked s3 i6
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pick.Candidate) found i7
    let s4 := alloc.vec.Vec.deref w11
    let s5 := alloc.vec.Vec.deref x1
    let v ← pick.moved s4 s5 near c.n
    let s6 := alloc.vec.Vec.deref v
    let v1 ← pick.rows s6
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 c.ctilde
    let f ← pick.Fit.Insts.CoreCloneClone.clone c.fit
    ok (some { w1 := v1, ctilde := v2, fit := f })

end rime_earned
