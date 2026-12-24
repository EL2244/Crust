-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::capped::wipe::{impl core::ops::drop::Drop for rime_earned::capped::wipe::Wiped<T>}::drop]:
    Source: 'rime-earned/src/capped/wipe.rs' -/
def _root_.rime_earned.capped.wipe.Wiped.Insts.CoreOpsDropDrop.drop
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T)
  (self : capped.wipe.Wiped T) :
  Result (capped.wipe.Wiped T)
  := do
  let t ← zeroizeZeroizeInst.zeroize self
  ok t

/-- [rime_earned::capped::wipe::{rime_earned::capped::wipe::Wiped<T>}::new]:
    Source: 'rime-earned/src/capped/wipe.rs' -/
def _root_.rime_earned.capped.wipe.Wiped.new
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (zero : T) :
  Result (capped.wipe.Wiped T)
  := do
  ok zero

/-- Trait implementation: [rime_earned::capped::wipe::{impl core::ops::drop::Drop for rime_earned::capped::wipe::Wiped<T>}]
    Source: 'rime-earned/src/capped/wipe.rs' -/
@[reducible]
def _root_.rime_earned.capped.wipe.Wiped.Insts.CoreOpsDropDrop {T : Type} (zeroizeZeroizeInst :
  zeroize.Zeroize T) : core.ops.drop.Drop (capped.wipe.Wiped T) := {
  drop := capped.wipe.Wiped.Insts.CoreOpsDropDrop.drop zeroizeZeroizeInst
}

/-- [rime_earned::capped::wipe::cut]:
    Source: 'rime-earned/src/capped/wipe.rs' -/
def _root_.rime_earned.capped.wipe.cut
  (N : Std.Usize) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (capped.wipe.Wiped (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize N
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + N
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let a1 := to_slice_mut_back s2
  ok a1

/-- [rime_earned::capped::wipe::same]: loop body 0:
    Source: 'rime-earned/src/capped/wipe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.wipe.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (d : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let d1 ← lift (d ||| i3)
    ok (cont (iter1, d1))

/-- [rime_earned::capped::wipe::same]: loop 0:
    Source: 'rime-earned/src/capped/wipe.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.wipe.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (d : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, d1) => capped.wipe.same_loop.body a b iter1 d1)
    (iter, d)

/-- [rime_earned::capped::wipe::same]:
    Source: 'rime-earned/src/capped/wipe.rs' -/
def _root_.rime_earned.capped.wipe.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let d ← capped.wipe.same_loop { start := 0#usize, «end» := i2 } a b 0#u8
    let i3 ← core.hint.black_box d
    ct.open core.core.marker.CopyBool (i3 = 0#u8)

/-- [rime_earned::capped::wipe::xor]: loop body 0:
    Source: 'rime-earned/src/capped/wipe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.wipe.xor_loop.body
  (x : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize out i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [rime_earned::capped::wipe::xor]: loop 0:
    Source: 'rime-earned/src/capped/wipe.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.wipe.xor_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  (x : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => capped.wipe.xor_loop.body x iter1 out1)
    (iter, out)

/-- [rime_earned::capped::wipe::xor]:
    Source: 'rime-earned/src/capped/wipe.rs' -/
def _root_.rime_earned.capped.wipe.xor
  (out : Slice Std.U8) (x : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len out
  capped.wipe.xor_loop { start := 0#usize, «end» := i } out x

/-- [rime_earned::capped::wipe::STEP]
    Source: 'rime-earned/src/capped/wipe.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.capped.wipe.STEP : Result Std.Usize := 256#usize * 1024#usize

/-- [rime_earned::capped::wipe::DEEP]
    Source: 'rime-earned/src/capped/wipe.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.capped.wipe.DEEP : Result Std.Usize := 640#usize * 1024#usize

end rime_earned
