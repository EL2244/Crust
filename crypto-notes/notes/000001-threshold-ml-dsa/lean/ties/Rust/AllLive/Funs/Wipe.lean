-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
import Rust.AllLive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::wipe::{all_live::wipe::Wiped<T>}::new]:
    Source: 'all-live/src/wipe.rs' -/
def _root_.all_live.wipe.Wiped.new
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (zero : T) :
  Result (wipe.Wiped T)
  := do
  ok zero

/-- [all_live::wipe::{impl core::ops::drop::Drop for all_live::wipe::Wiped<T>}::drop]:
    Source: 'all-live/src/wipe.rs' -/
def _root_.all_live.wipe.Wiped.Insts.CoreOpsDropDrop.drop
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (self : wipe.Wiped T) :
  Result (wipe.Wiped T)
  := do
  let t ← zeroizeZeroizeInst.zeroize self
  ok t

/-- [all_live::wipe::cut]:
    Source: 'all-live/src/wipe.rs' -/
def _root_.all_live.wipe.cut
  (N : Std.Usize) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (wipe.Wiped (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + N
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let a1 := to_slice_mut_back s2
  ok a1

/-- [all_live::wipe::xor]: loop body 0:
    Source: 'all-live/src/wipe.rs' -/
@[rust_loop_body]
def _root_.all_live.wipe.xor_loop.body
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

/-- [all_live::wipe::xor]: loop 0:
    Source: 'all-live/src/wipe.rs' -/
@[rust_loop]
def _root_.all_live.wipe.xor_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U8)
  (x : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, out1) => wipe.xor_loop.body x iter1 out1)
    (iter, out)

/-- [all_live::wipe::xor]:
    Source: 'all-live/src/wipe.rs' -/
def _root_.all_live.wipe.xor
  (out : Slice Std.U8) (x : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len out
  wipe.xor_loop { start := 0#usize, «end» := i } out x

/-- [all_live::wipe::same]: loop body 0:
    Source: 'all-live/src/wipe.rs' -/
@[rust_loop_body]
def _root_.all_live.wipe.same_loop.body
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

/-- [all_live::wipe::same]: loop 0:
    Source: 'all-live/src/wipe.rs' -/
@[rust_loop]
def _root_.all_live.wipe.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (d : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, d1) => wipe.same_loop.body a b iter1 d1)
    (iter, d)

/-- [all_live::wipe::same]:
    Source: 'all-live/src/wipe.rs' -/
def _root_.all_live.wipe.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let d ← wipe.same_loop { start := 0#usize, «end» := i } a b 0#u8
  let i1 ← core.hint.black_box d
  ct.open core.core.marker.CopyBool (i1 = 0#u8)

/-- Trait implementation: [all_live::wipe::{impl core::ops::drop::Drop for all_live::wipe::Wiped<T>}]
    Source: 'all-live/src/wipe.rs' -/
@[reducible]
def _root_.all_live.wipe.Wiped.Insts.CoreOpsDropDrop {T : Type} (zeroizeZeroizeInst :
  zeroize.Zeroize T) : core.ops.drop.Drop (wipe.Wiped T) := {
  drop := wipe.Wiped.Insts.CoreOpsDropDrop.drop zeroizeZeroizeInst
}

end all_live
