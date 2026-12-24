-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.Hash
import Rust.MoulinCore.Funs.Labels
import Rust.MoulinCore.Funs.Secret
import Rust.MoulinCore.Funs.ZeroizeSrcLib
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::gauss::key::{moulin_core::gauss::key::DrawKey}::fresh]:
    Source: 'moulin/core/src/gauss/key.rs' -/
def _root_.moulin_core.gauss.key.DrawKey.fresh
  (fresh : hash.Stream) : Result gauss.key.DrawKey := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
  let key ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) key
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s1) ← hash.Stream.fill fresh s
  let v2 := deref_mut_back1 s1
  let key1 := deref_mut_back v2
  ok key1

/-- [moulin_core::gauss::key::{moulin_core::gauss::key::DrawKey}::empty]: loop body 0:
    Source: 'moulin/core/src/gauss/key.rs' -/
@[rust_loop_body]
def _root_.moulin_core.gauss.key.DrawKey.empty_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : gauss.key.DrawKey)
  (low : Std.U8) (high : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gauss.key.DrawKey ×
    Std.U8 × Std.U8) (Std.U8 × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let low1 ← lift (low ||| i1)
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self
    let i2 ← 32#usize + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i2
    let high1 ← lift (high ||| i3)
    ok (cont (iter1, self, low1, high1))

/-- [moulin_core::gauss::key::{moulin_core::gauss::key::DrawKey}::empty]: loop 0:
    Source: 'moulin/core/src/gauss/key.rs' -/
@[rust_loop]
def _root_.moulin_core.gauss.key.DrawKey.empty_loop
  (iter : core.ops.range.Range Std.Usize) (self : gauss.key.DrawKey)
  (low : Std.U8) (high : Std.U8) :
  Result (Std.U8 × Std.U8)
  := do
  loop
    (fun (iter1, self1, low1, high1) => gauss.key.DrawKey.empty_loop.body iter1
      self1 low1 high1)
    (iter, self, low, high)

/-- [moulin_core::gauss::key::{moulin_core::gauss::key::DrawKey}::empty]:
    Source: 'moulin/core/src/gauss/key.rs' -/
def _root_.moulin_core.gauss.key.DrawKey.empty (self : gauss.key.DrawKey) : Result Bool := do
  let (low, high) ←
    gauss.key.DrawKey.empty_loop { start := 0#usize, «end» := 32#usize } self
      0#u8 0#u8
  core.hint.black_box ((low = 0#u8) || (high = 0#u8))

/-- [moulin_core::gauss::key::{moulin_core::gauss::key::DrawKey}::stream]:
    Source: 'moulin/core/src/gauss/key.rs' -/
def _root_.moulin_core.gauss.key.DrawKey.stream
  (self : gauss.key.DrawKey) («name» : Str) (index : Std.U16) :
  Result hash.Stream
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self
  let s := alloc.vec.Vec.deref v
  let s1 ← core.str.Str.as_bytes «name»
  let a ← lift (core.num.U16.to_le_bytes index)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  hash.g_under s labels.DRAW s3

end moulin_core
