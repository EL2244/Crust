-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.EngineExt
import Rust.Pingo.Funs.EngineSmall
import Rust.Pingo.Funs.ZeroizeSrcLib
import Rust.Std.Extra.TryReserve
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::engine::check::plan]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.plan_loop.body
  (n : Std.Usize) (levels : Std.Usize) (below : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (Std.Usize × Std.Usize))
  := do
  let i ← 8#usize * below
  if i < n
  then
    let levels1 ← levels + 1#usize
    let below1 ← below * 8#usize
    ok (cont (levels1, below1))
  else ok (done (levels, below))

/-- [pingo::engine::check::plan]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.plan_loop
  (n : Std.Usize) (levels : Std.Usize) (below : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (levels1, below1) => engine.check.plan_loop.body n levels1 below1)
    (levels, below)

/-- [pingo::engine::check::plan]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.plan (n : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let (levels, below) ← engine.check.plan_loop n 1#usize 1#usize
  let out ← alloc.vec.from_elem core.clone.CloneUsize 8#usize levels
  let i ← core.num.Usize.div_ceil n below
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      out 0#usize
  ok (index_mut_back i)

/-- [pingo::engine::check::SIDE]
    Source: 'glaze/shared/src/engine/check.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.check.SIDE : Std.Usize := 32#usize

/-- [pingo::engine::check::{impl core::ops::drop::Drop for pingo::engine::check::Vector}::drop]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Vector.Insts.CoreOpsDropDrop.drop
  (self : engine.check.Vector) : Result engine.check.Vector := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) self.planes
  ok { planes := a }

/-- [pingo::engine::check::room]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.room
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst
  : core.default.Default T) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec T) Abort)
  := do
  let (r, out) ←
    alloc.vec.Vec.try_reserve_exact Global (alloc.vec.Vec.new T) count
  let b ← core.result.Result.is_err r
  if b
  then ok (core.result.Result.Err Abort.Own)
  else
    let t ← coredefaultDefaultInst.default
    let out1 ← alloc.vec.Vec.resize coremarkerCopyInst.cloneInst out count t
    ok (core.result.Result.Ok out1)

/-- [pingo::engine::check::{pingo::engine::check::Vector}::zero]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Vector.zero
  (n : Std.Usize) : Result (core.result.Result engine.check.Vector Abort) := do
  let r ← engine.check.room core.marker.CopyU32 core.default.DefaultU32 n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← engine.check.room core.marker.CopyU32 core.default.DefaultU32 n
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← engine.check.room core.marker.CopyU32 core.default.DefaultU32 n
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ←
          engine.check.room core.marker.CopyU32 core.default.DefaultU32 n
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r4 ←
            engine.check.room core.marker.CopyU32 core.default.DefaultU32 n
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let r5 ←
              engine.check.room core.marker.CopyU32 core.default.DefaultU32 n
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let r6 ←
                engine.check.room core.marker.CopyU32 core.default.DefaultU32 n
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let r7 ←
                  engine.check.room core.marker.CopyU32 core.default.DefaultU32
                    n
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  ok (core.result.Result.Ok
                    {
                      planes :=
                        (Array.make 8#usize [
                          val, val1, val2, val3, val4, val5, val6, val7
                          ])
                    })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    engine.check.Vector (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  engine.check.Vector (core.convert.FromSame Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                engine.check.Vector (core.convert.FromSame Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              engine.check.Vector (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            engine.check.Vector (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          engine.check.Vector (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        engine.check.Vector (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      engine.check.Vector (core.convert.FromSame Abort) residual

/-- [pingo::engine::check::{pingo::engine::check::Vector}::runs]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Vector.runs_loop.body
  (a : Array (alloc.vec.Vec Std.U32) 8#usize) («at» : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    if count > 0#usize
    then
      let (a1, index_mut_back) ← Array.index_mut_usize out c
      let (s, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a1
          { «end» := count }
      let v ← Array.index_usize a c
      let i ← «at» + count
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v { start := «at», «end» := i }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
      let a2 := index_mut_back1 s2
      let a3 := index_mut_back a2
      ok (cont (iter1, a3))
    else ok (cont (iter1, out))

/-- [pingo::engine::check::{pingo::engine::check::Vector}::runs]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Vector.runs_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 8#usize) («at» : Std.Usize)
  (out : Array (Array Std.U32 32#usize) 8#usize) (count : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.Vector.runs_loop.body a «at» count iter1
      out1)
    (iter, out)

/-- [pingo::engine::check::{pingo::engine::check::Vector}::runs]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Vector.runs
  (self : engine.check.Vector) («at» : Std.Usize) (count : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  let a := Array.repeat 32#usize 0#u32
  let out := Array.repeat 8#usize a
  let v ← Array.index_usize self.planes 0#usize
  let n := alloc.vec.Vec.len v
  let count1 ←
    if «at» >= n
    then ok 0#usize
    else do
         let i ← n - «at»
         if i < count
         then n - «at»
         else ok count
  engine.check.Vector.runs_loop { start := 0#usize, «end» := 8#usize }
    self.planes «at» out count1

/-- [pingo::engine::check::{pingo::engine::check::Vector}::put]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Vector.put_loop.body
  («at» : Std.Usize) (x : Array (Array Std.U32 32#usize) 8#usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : engine.check.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.check.Vector)
    engine.check.Vector)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let (v, index_mut_back) ← Array.index_mut_usize self.planes c
    let i ← «at» + count
    let (s, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := «at», «end» := i }
    let a ← Array.index_usize x c
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) a
        { «end» := count }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let v1 := index_mut_back1 s2
    let a1 := index_mut_back v1
    ok (cont (iter1, { planes := a1 }))

/-- [pingo::engine::check::{pingo::engine::check::Vector}::put]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Vector.put_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.check.Vector)
  («at» : Std.Usize) (x : Array (Array Std.U32 32#usize) 8#usize)
  (count : Std.Usize) :
  Result engine.check.Vector
  := do
  loop
    (fun (iter1, self1) => engine.check.Vector.put_loop.body «at» x count iter1
      self1)
    (iter, self)

/-- [pingo::engine::check::{pingo::engine::check::Vector}::put]:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[reducible]
def _root_.pingo.engine.check.Vector.put
  (self : engine.check.Vector) («at» : Std.Usize)
  (x : Array (Array Std.U32 32#usize) 8#usize) (count : Std.Usize) :
  Result engine.check.Vector
  := do
  engine.check.Vector.put_loop { start := 0#usize, «end» := 8#usize } self «at»
    x count

/-- [pingo::engine::check::{pingo::engine::check::Vector}::set]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Vector.set_loop.body
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : engine.check.Vector) (x : engine.ext.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.check.Vector ×
    engine.ext.Ext) engine.check.Vector)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let i ← Array.index_usize x c
    let (v, index_mut_back) ← Array.index_mut_usize self.planes c
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        «at»
    let v1 := index_mut_back1 i
    let a := index_mut_back v1
    ok (cont (iter1, { planes := a }, x))

/-- [pingo::engine::check::{pingo::engine::check::Vector}::set]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Vector.set_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.check.Vector)
  («at» : Std.Usize) (x : engine.ext.Ext) :
  Result engine.check.Vector
  := do
  loop
    (fun (iter1, self1, x1) => engine.check.Vector.set_loop.body «at» iter1
      self1 x1)
    (iter, self, x)

/-- [pingo::engine::check::{pingo::engine::check::Vector}::set]:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[reducible]
def _root_.pingo.engine.check.Vector.set
  (self : engine.check.Vector) («at» : Std.Usize) (x : engine.ext.Ext) :
  Result engine.check.Vector
  := do
  engine.check.Vector.set_loop { start := 0#usize, «end» := 8#usize } self «at»
    x

/-- [pingo::engine::check::{pingo::engine::check::Vector}::first]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Vector.first_loop.body
  (self : engine.check.Vector) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let v ← Array.index_usize self.planes c
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        0#usize
    let a ← Array.update out c i
    ok (cont (iter1, a))

/-- [pingo::engine::check::{pingo::engine::check::Vector}::first]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Vector.first_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.check.Vector)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.Vector.first_loop.body self iter1 out1)
    (iter, out)

/-- [pingo::engine::check::{pingo::engine::check::Vector}::first]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Vector.first
  (self : engine.check.Vector) : Result engine.ext.Ext := do
  let out := Array.repeat 8#usize 0#u32
  let out1 ←
    engine.check.Vector.first_loop { start := 0#usize, «end» := 8#usize } self
      out
  ok out1

/-- [pingo::engine::check::xor]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.xor_loop.body
  (x : Array Std.U32 32#usize) (iter : core.ops.range.Range Std.Usize)
  (into : Array Std.U32 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    32#usize)) (Array Std.U32 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some k =>
    let i ← Array.index_usize x k
    let i1 ← Array.index_usize into k
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update into k i2
    ok (cont (iter1, a))

/-- [pingo::engine::check::xor]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.xor_loop
  (iter : core.ops.range.Range Std.Usize) (into : Array Std.U32 32#usize)
  (x : Array Std.U32 32#usize) :
  Result (Array Std.U32 32#usize)
  := do
  loop
    (fun (iter1, into1) => engine.check.xor_loop.body x iter1 into1)
    (iter, into)

/-- [pingo::engine::check::xor]:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[reducible]
def _root_.pingo.engine.check.xor
  (into : Array Std.U32 32#usize) (x : Array Std.U32 32#usize) :
  Result (Array Std.U32 32#usize)
  := do
  engine.check.xor_loop { start := 0#usize, «end» := engine.check.SIDE } into x

/-- [pingo::engine::check::double]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.double
  (x : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  let a ← Array.index_usize x 7#usize
  let a1 ← Array.index_usize x 0#usize
  let a2 ← Array.index_usize x 1#usize
  let a3 ← Array.index_usize x 2#usize
  let a4 ← Array.index_usize x 3#usize
  let a5 ← Array.index_usize x 4#usize
  let a6 ← Array.index_usize x 5#usize
  let a7 ← Array.index_usize x 6#usize
  let (a8, index_mut_back) ←
    Array.index_mut_usize
      (Array.make 8#usize [ a, a1, a2, a3, a4, a5, a6, a7 ]) 1#usize
  let a9 ← Array.index_usize x 7#usize
  let a10 ← engine.check.xor a8 a9
  let out := index_mut_back a10
  let (a11, index_mut_back1) ← Array.index_mut_usize out 3#usize
  let a12 ← Array.index_usize x 7#usize
  let a13 ← engine.check.xor a11 a12
  let out1 := index_mut_back1 a13
  let (a14, index_mut_back2) ← Array.index_mut_usize out1 4#usize
  let a15 ← Array.index_usize x 7#usize
  let a16 ← engine.check.xor a14 a15
  ok (index_mut_back2 a16)

/-- [pingo::engine::check::add_scaled]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_scaled_loop0_loop0.body
  (x : Array (Array Std.U32 32#usize) 8#usize) (column : Std.U8)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some d =>
    let i ← column >>> d
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let (a, index_mut_back) ← Array.index_mut_usize into d
      let a1 ← Array.index_usize x c
      let a2 ← engine.check.xor a a1
      let a3 := index_mut_back a2
      ok (cont (iter1, a3))
    else ok (cont (iter1, into))

/-- [pingo::engine::check::add_scaled]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_scaled_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize)
  (x : Array (Array Std.U32 32#usize) 8#usize) (column : Std.U8)
  (c : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, into1) => engine.check.add_scaled_loop0_loop0.body x column c
      iter1 into1)
    (iter, into)

/-- [pingo::engine::check::add_scaled]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_scaled_loop0.body
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize) (column : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize) × Std.U8) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some c =>
    let into1 ←
      engine.check.add_scaled_loop0_loop0
        { start := 0#usize, «end» := 8#usize } into x column c
    let column1 ← engine.small.double column
    ok (cont (iter1, into1, column1))

/-- [pingo::engine::check::add_scaled]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_scaled_loop0
  (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize)
  (x : Array (Array Std.U32 32#usize) 8#usize) (column : Std.U8) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, into1, column1) => engine.check.add_scaled_loop0.body x iter1
      into1 column1)
    (iter, into, column)

/-- [pingo::engine::check::add_scaled]:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[reducible]
def _root_.pingo.engine.check.add_scaled
  (into : Array (Array Std.U32 32#usize) 8#usize)
  (x : Array (Array Std.U32 32#usize) 8#usize) (a : Std.U8) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  engine.check.add_scaled_loop0 { start := 0#usize, «end» := 8#usize } into x a

/-- [pingo::engine::check::last_halving]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.last_halving_loop.body
  (two : Array (Array Std.U32 32#usize) 6#usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 32#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 27#usize)) (Array (Array Std.U32 32#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some h =>
    let i ← 2#usize * h
    let a ← Array.index_usize two i
    let i1 ← 3#usize * h
    let i2 ← «at» + i1
    let out1 ← Array.update out i2 a
    let i3 ← 2#usize * h
    let i4 ← i3 + 1#usize
    let a1 ← Array.index_usize two i4
    let i5 ← 3#usize * h
    let i6 ← «at» + i5
    let i7 ← i6 + 1#usize
    let out2 ← Array.update out1 i7 a1
    let i8 ← 2#usize * h
    let a2 ← Array.index_usize two i8
    let i9 ← 3#usize * h
    let i10 ← «at» + i9
    let i11 ← i10 + 2#usize
    let out3 ← Array.update out2 i11 a2
    let i12 ← 3#usize * h
    let i13 ← «at» + i12
    let i14 ← i13 + 2#usize
    let (a3, index_mut_back) ← Array.index_mut_usize out3 i14
    let i15 ← 2#usize * h
    let i16 ← i15 + 1#usize
    let a4 ← Array.index_usize two i16
    let a5 ← engine.check.xor a3 a4
    let a6 := index_mut_back a5
    ok (cont (iter1, a6))

/-- [pingo::engine::check::last_halving]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.last_halving_loop
  (iter : core.ops.range.Range Std.Usize)
  (two : Array (Array Std.U32 32#usize) 6#usize)
  (out : Array (Array Std.U32 32#usize) 27#usize) («at» : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 27#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.last_halving_loop.body two «at» iter1
      out1)
    (iter, out)

/-- [pingo::engine::check::last_halving]:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[reducible]
def _root_.pingo.engine.check.last_halving
  (two : Array (Array Std.U32 32#usize) 6#usize)
  (out : Array (Array Std.U32 32#usize) 27#usize) («at» : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 27#usize)
  := do
  engine.check.last_halving_loop { start := 0#usize, «end» := 3#usize } two out
    «at»

/-- [pingo::engine::check::expand]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.expand_loop0.body
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (four : Array (Array Std.U32 32#usize) 12#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 12#usize)) (Array (Array Std.U32 32#usize) 12#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done four)
  | some i =>
    let a ← Array.index_usize x i
    let i1 ← 8#usize + i
    let four1 ← Array.update four i1 a
    let i2 ← 8#usize + i
    let (a1, index_mut_back) ← Array.index_mut_usize four1 i2
    let i3 ← 4#usize + i
    let a2 ← Array.index_usize x i3
    let a3 ← engine.check.xor a1 a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [pingo::engine::check::expand]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.expand_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (four : Array (Array Std.U32 32#usize) 12#usize) :
  Result (Array (Array Std.U32 32#usize) 12#usize)
  := do
  loop
    (fun (iter1, four1) => engine.check.expand_loop0.body x iter1 four1)
    (iter, four)

/-- [pingo::engine::check::expand]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.expand_loop1.body
  (four : Array (Array Std.U32 32#usize) 12#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 32#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 27#usize)) (Array (Array Std.U32 32#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← 4#usize * g
    let a ← Array.index_usize four i
    let i1 ← 4#usize * g
    let i2 ← i1 + 1#usize
    let a1 ← Array.index_usize four i2
    let i3 ← 4#usize * g
    let i4 ← i3 + 2#usize
    let a2 ← Array.index_usize four i4
    let i5 ← 4#usize * g
    let i6 ← i5 + 3#usize
    let a3 ← Array.index_usize four i6
    let i7 ← 4#usize * g
    let a4 ← Array.index_usize four i7
    let i8 ← 4#usize * g
    let i9 ← i8 + 1#usize
    let a5 ← Array.index_usize four i9
    let (a6, index_mut_back) ←
      Array.index_mut_usize (Array.make 6#usize [ a, a1, a2, a3, a4, a5 ])
        4#usize
    let i10 ← 4#usize * g
    let i11 ← i10 + 2#usize
    let a7 ← Array.index_usize four i11
    let a8 ← engine.check.xor a6 a7
    let two := index_mut_back a8
    let (a9, index_mut_back1) ← Array.index_mut_usize two 5#usize
    let i12 ← 4#usize * g
    let i13 ← i12 + 3#usize
    let a10 ← Array.index_usize four i13
    let a11 ← engine.check.xor a9 a10
    let two1 := index_mut_back1 a11
    let i14 ← 9#usize * g
    let out1 ← engine.check.last_halving two1 out i14
    ok (cont (iter1, out1))

/-- [pingo::engine::check::expand]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.expand_loop1
  (iter : core.ops.range.Range Std.Usize)
  (four : Array (Array Std.U32 32#usize) 12#usize)
  (out : Array (Array Std.U32 32#usize) 27#usize) :
  Result (Array (Array Std.U32 32#usize) 27#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.expand_loop1.body four iter1 out1)
    (iter, out)

/-- [pingo::engine::check::expand]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.expand
  (x : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array (Array Std.U32 32#usize) 27#usize)
  := do
  let a := Array.repeat 32#usize 0#u32
  let four := Array.repeat 12#usize a
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U32 32#usize)))
      four { «end» := 8#usize }
  let s1 ← lift (Array.to_slice x)
  let s2 ←
    core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 32#usize
      core.marker.CopyU32) s s1
  let four1 := index_mut_back s2
  let four2 ←
    engine.check.expand_loop0 { start := 0#usize, «end» := 4#usize } x four1
  let a1 := Array.repeat 32#usize 0#u32
  let out := Array.repeat 27#usize a1
  engine.check.expand_loop1 { start := 0#usize, «end» := 3#usize } four2 out

/-- [pingo::engine::check::add_parts]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_parts_loop0_loop0.body
  (x : Slice Std.U32) (y : Slice Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 4#usize) × (Array (Array Std.U64 4#usize) 4#usize)) ((Array (Array
    Std.U64 4#usize) 4#usize) × (Array (Array Std.U64 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some k =>
    let i1 ← Slice.index_usize x k
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← engine.ext.HOLES >>> 32#i32
    let i4 ← i3 <<< i
    let (a1, index_mut_back) ← Array.index_mut_usize a i
    let i5 ← lift (i2 &&& i4)
    let a2 ← Array.update a1 k i5
    let i6 ← Slice.index_usize y k
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← engine.ext.HOLES >>> 32#i32
    let i9 ← i8 <<< i
    let (a3, index_mut_back1) ← Array.index_mut_usize b i
    let i10 ← lift (i7 &&& i9)
    let a4 ← Array.update a3 k i10
    let a5 := index_mut_back1 a4
    let a6 := index_mut_back a2
    ok (cont (iter1, a6, a5))

/-- [pingo::engine::check::add_parts]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_parts_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (y : Slice Std.U32) (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize) (i : Std.Usize) :
  Result ((Array (Array Std.U64 4#usize) 4#usize) × (Array (Array Std.U64
    4#usize) 4#usize))
  := do
  loop
    (fun (iter1, a1, b1) => engine.check.add_parts_loop0_loop0.body x y i iter1
      a1 b1)
    (iter, a, b)

/-- [pingo::engine::check::add_parts]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_parts_loop0.body
  (x : Slice Std.U32) (y : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 4#usize) × (Array (Array Std.U64 4#usize) 4#usize)) ((Array (Array
    Std.U64 4#usize) 4#usize) × (Array (Array Std.U64 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some i =>
    let (a1, b1) ←
      engine.check.add_parts_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        x y a b i
    ok (cont (iter1, a1, b1))

/-- [pingo::engine::check::add_parts]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_parts_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (y : Slice Std.U32) (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize) :
  Result ((Array (Array Std.U64 4#usize) 4#usize) × (Array (Array Std.U64
    4#usize) 4#usize))
  := do
  loop
    (fun (iter1, a1, b1) => engine.check.add_parts_loop0.body x y iter1 a1 b1)
    (iter, a, b)

/-- [pingo::engine::check::add_parts]: loop body 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_parts_loop1_loop0_loop0.body
  (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize) (r : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 4#usize)) (Array (Array Std.U64 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let a1 ← Array.index_usize a i
    let i1 ← Array.index_usize a1 k
    let i2 ← r + 4#usize
    let i3 ← i2 - i
    let i4 ← i3 % 4#usize
    let a2 ← Array.index_usize b i4
    let i5 ← Array.index_usize a2 k
    let i6 ← lift (core.num.U64.wrapping_mul i1 i5)
    let a3 ← Array.index_usize sums r
    let i7 ← Array.index_usize a3 k
    let i8 ← lift (i7 ^^^ i6)
    let (a4, index_mut_back) ← Array.index_mut_usize sums r
    let a5 ← Array.update a4 k i8
    let a6 := index_mut_back a5
    ok (cont (iter1, a6))

/-- [pingo::engine::check::add_parts]: loop 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_parts_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize)
  (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize) (r : Std.Usize) (i : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.check.add_parts_loop1_loop0_loop0.body a b r
      i iter1 sums1)
    (iter, sums)

/-- [pingo::engine::check::add_parts]: loop body 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_parts_loop1_loop0.body
  (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 4#usize)) (Array (Array Std.U64 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let sums1 ←
      engine.check.add_parts_loop1_loop0_loop0
        { start := 0#usize, «end» := 4#usize } sums a b r i
    ok (cont (iter1, sums1))

/-- [pingo::engine::check::add_parts]: loop 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_parts_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize)
  (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize) (r : Std.Usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.check.add_parts_loop1_loop0.body a b r iter1
      sums1)
    (iter, sums)

/-- [pingo::engine::check::add_parts]: loop body 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_parts_loop1.body
  (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 4#usize)) (Array (Array Std.U64 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some r =>
    let sums1 ←
      engine.check.add_parts_loop1_loop0 { start := 0#usize, «end» := 4#usize }
        sums a b r
    ok (cont (iter1, sums1))

/-- [pingo::engine::check::add_parts]: loop 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_parts_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize)
  (a : Array (Array Std.U64 4#usize) 4#usize)
  (b : Array (Array Std.U64 4#usize) 4#usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.check.add_parts_loop1.body a b iter1 sums1)
    (iter, sums)

/-- [pingo::engine::check::add_parts]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.add_parts
  (sums : Array (Array Std.U64 4#usize) 4#usize) (x : Slice Std.U32)
  (y : Slice Std.U32) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  let a := Array.repeat 4#usize 0#u64
  let a1 := Array.repeat 4#usize a
  let a2 := Array.repeat 4#usize 0#u64
  let b := Array.repeat 4#usize a2
  let (a3, b1) ←
    engine.check.add_parts_loop0 { start := 0#usize, «end» := 4#usize } x y a1
      b
  engine.check.add_parts_loop1 { start := 0#usize, «end» := 4#usize } sums a3
    b1

/-- [pingo::engine::check::add_inner]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_inner_loop0_loop0.body
  (x : Array (Array Std.U32 32#usize) 27#usize)
  (y : Array (Array Std.U32 32#usize) 27#usize) (l : Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (Array (Array Std.U64 4#usize) 4#usize)) (Array (Array
    Std.U64 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done sums)
  | some k =>
    let a ← Array.index_usize x l
    let i ← k + 4#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) a
        { start := k, «end» := i }
    let a1 ← Array.index_usize y l
    let i1 ← k + 4#usize
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) a1
        { start := k, «end» := i1 }
    let sums1 ← engine.check.add_parts sums s s1
    ok (cont (iter1, sums1))

/-- [pingo::engine::check::add_inner]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_inner_loop0_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (x : Array (Array Std.U32 32#usize) 27#usize)
  (y : Array (Array Std.U32 32#usize) 27#usize) (l : Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.check.add_inner_loop0_loop0.body x y l iter1
      sums1)
    (iter, sums)

/-- [pingo::engine::check::add_inner]: loop body 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_inner_loop0_loop1.body
  (l : Std.Usize) (sums : Array (Array Std.U64 4#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Array (Array Std.U64 1#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    1#usize) 27#usize)) (Array (Array Std.U64 1#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some r =>
    let a ← Array.index_usize sums r
    let i ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize sums r
    let i1 ← Array.index_usize a1 1#usize
    let i2 ← lift (i ^^^ i1)
    let a2 ← Array.index_usize sums r
    let i3 ← Array.index_usize a2 2#usize
    let i4 ← lift (i2 ^^^ i3)
    let a3 ← Array.index_usize sums r
    let i5 ← Array.index_usize a3 3#usize
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← engine.ext.HOLES <<< r
    let i8 ← lift (i6 &&& i7)
    let a4 ← Array.index_usize leaves l
    let i9 ← Array.index_usize a4 0#usize
    let i10 ← lift (i9 ^^^ i8)
    let (a5, index_mut_back) ← Array.index_mut_usize leaves l
    let a6 ← Array.update a5 0#usize i10
    let a7 := index_mut_back a6
    ok (cont (iter1, a7))

/-- [pingo::engine::check::add_inner]: loop 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_inner_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Array (Array Std.U64 1#usize) 27#usize) (l : Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (Array (Array Std.U64 1#usize) 27#usize)
  := do
  loop
    (fun (iter1, leaves1) => engine.check.add_inner_loop0_loop1.body l sums
      iter1 leaves1)
    (iter, leaves)

/-- [pingo::engine::check::add_inner]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_inner_loop0.body
  (x : Array (Array Std.U32 32#usize) 27#usize)
  (y : Array (Array Std.U32 32#usize) 27#usize)
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Array (Array Std.U64 1#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    1#usize) 27#usize)) (Array (Array Std.U64 1#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some l =>
    let a := Array.repeat 4#usize 0#u64
    let sums := Array.repeat 4#usize a
    let iter2 ←
      core.iter.traits.iterator.Iterator.step_by.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { start := 0#usize, «end» := engine.check.SIDE } 4#usize
    let sums1 ← engine.check.add_inner_loop0_loop0 iter2 x y l sums
    let leaves1 ←
      engine.check.add_inner_loop0_loop1 { start := 0#usize, «end» := 4#usize }
        leaves l sums1
    ok (cont (iter1, leaves1))

/-- [pingo::engine::check::add_inner]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_inner_loop0
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Array (Array Std.U64 1#usize) 27#usize)
  (x : Array (Array Std.U32 32#usize) 27#usize)
  (y : Array (Array Std.U32 32#usize) 27#usize) :
  Result (Array (Array Std.U64 1#usize) 27#usize)
  := do
  loop
    (fun (iter1, leaves1) => engine.check.add_inner_loop0.body x y iter1
      leaves1)
    (iter, leaves)

/-- [pingo::engine::check::add_inner]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.add_inner
  (leaves : Array (Array Std.U64 1#usize) 27#usize)
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (y : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array (Array Std.U64 1#usize) 27#usize)
  := do
  let x1 ← engine.check.expand x
  let y1 ← engine.check.expand y
  engine.check.add_inner_loop0 { start := 0#usize, «end» := engine.ext.LEAVES }
    leaves x1 y1

/-- [pingo::engine::check::masks]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.masks_loop0_loop0.body
  (c : Std.Usize) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← bits >>> i
    let i2 ← lift (i1 &&& 1#u32)
    let i3 ← core.num.U32.wrapping_neg i2
    let (a, index_mut_back) ← Array.index_mut_usize out c
    let a1 ← Array.update a i i3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [pingo::engine::check::masks]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.masks_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize)
  (bits : Std.U32) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.masks_loop0_loop0.body c bits iter1
      out1)
    (iter, out)

/-- [pingo::engine::check::masks]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.masks_loop0.body
  (k : Std.Usize) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : engine.small.Wire) (out : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire ×
    (Array (Array Std.U32 32#usize) 8#usize)) (Array (Array Std.U32 32#usize)
    8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * w
    let i1 ← k / 64#usize
    let i2 ← i + i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x i2
    let i4 ← k % 64#usize
    let i5 ← i3 >>> i4
    let bits ← lift (UScalar.cast .U32 i5)
    let out1 ←
      engine.check.masks_loop0_loop0
        { start := 0#usize, «end» := engine.check.SIDE } out c bits
    ok (cont (iter1, x, out1))

/-- [pingo::engine::check::masks]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.masks_loop0
  (iter : core.ops.range.Range Std.Usize) (x : engine.small.Wire)
  (k : Std.Usize) (out : Array (Array Std.U32 32#usize) 8#usize)
  (w : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, x1, out1) => engine.check.masks_loop0.body k w iter1 x1 out1)
    (iter, x, out)

/-- [pingo::engine::check::masks]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.masks
  (x : engine.small.Wire) (k : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  let a := Array.repeat 32#usize 0#u32
  let out := Array.repeat 8#usize a
  let w ← engine.small.Wire.words x
  let out1 ←
    engine.check.masks_loop0 { start := 0#usize, «end» := 8#usize } x k out w
  let (a1, black_box_back) ← core.hint.black_box out1
  ok (black_box_back a1)

/-- [pingo::engine::check::add_weighed]: loop body 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_weighed_loop0_loop0_loop0.body
  (multiples : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize)
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some k =>
    let a ← Array.index_usize multiples c
    let _ ← Array.index_usize a d
    let a1 ← Array.index_usize multiples c
    let a2 ← Array.index_usize a1 d
    let i ← Array.index_usize a2 k
    let a3 ← Array.index_usize masks c
    let i1 ← Array.index_usize a3 k
    let i2 ← lift (i &&& i1)
    let a4 ← Array.index_usize into d
    let i3 ← Array.index_usize a4 k
    let i4 ← lift (i3 ^^^ i2)
    let (a5, index_mut_back) ← Array.index_mut_usize into d
    let a6 ← Array.update a5 k i4
    let a7 := index_mut_back a6
    ok (cont (iter1, a7))

/-- [pingo::engine::check::add_weighed]: loop 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_weighed_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize)
  (multiples : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize)
  (d : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, into1) => engine.check.add_weighed_loop0_loop0_loop0.body
      multiples masks c d iter1 into1)
    (iter, into)

/-- [pingo::engine::check::add_weighed]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_weighed_loop0_loop0.body
  (multiples : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some d =>
    let into1 ←
      engine.check.add_weighed_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.check.SIDE } into multiples masks c
        d
    ok (cont (iter1, into1))

/-- [pingo::engine::check::add_weighed]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_weighed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize)
  (multiples : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, into1) => engine.check.add_weighed_loop0_loop0.body multiples
      masks c iter1 into1)
    (iter, into)

/-- [pingo::engine::check::add_weighed]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_weighed_loop0.body
  (multiples : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some c =>
    let into1 ←
      engine.check.add_weighed_loop0_loop0
        { start := 0#usize, «end» := 8#usize } into multiples masks c
    ok (cont (iter1, into1))

/-- [pingo::engine::check::add_weighed]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_weighed_loop0
  (iter : core.ops.range.Range Std.Usize)
  (into : Array (Array Std.U32 32#usize) 8#usize)
  (multiples : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, into1) => engine.check.add_weighed_loop0.body multiples masks
      iter1 into1)
    (iter, into)

/-- [pingo::engine::check::add_weighed]:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[reducible]
def _root_.pingo.engine.check.add_weighed
  (into : Array (Array Std.U32 32#usize) 8#usize)
  (multiples : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  engine.check.add_weighed_loop0 { start := 0#usize, «end» := 8#usize } into
    multiples masks

/-- [pingo::engine::check::multiples]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.multiples_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (w : engine.ext.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U32 32#usize) 8#usize) 8#usize) × engine.ext.Ext) (Array (Array (Array
    Std.U32 32#usize) 8#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i1 ← Array.index_usize w c
    let a ← Array.index_usize out 0#usize
    let _ ← Array.index_usize a c
    let (a1, index_mut_back) ← Array.index_mut_usize out 0#usize
    let (a2, index_mut_back1) ← Array.index_mut_usize a1 c
    let a3 ← Array.update a2 i i1
    let a4 := index_mut_back1 a3
    let a5 := index_mut_back a4
    ok (cont (iter1, a5, w))

/-- [pingo::engine::check::multiples]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.multiples_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (i : Std.Usize) (w : engine.ext.Ext) :
  Result (Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1, w1) => engine.check.multiples_loop0_loop0.body i iter1
      out1 w1)
    (iter, out, w)

/-- [pingo::engine::check::multiples]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.multiples_loop0.body
  (bytes : Array Std.U8 1024#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U32 32#usize) 8#usize) 8#usize)) (Array (Array (Array Std.U32 32#usize)
    8#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← 32#usize * i
    let i3 ← i2 + 32#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) bytes
        { start := i1, «end» := i3 }
    let w ← engine.ext.Ext.decode s
    let out1 ←
      engine.check.multiples_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        out i w
    ok (cont (iter1, out1))

/-- [pingo::engine::check::multiples]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.multiples_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 1024#usize)
  (out : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize) :
  Result (Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.multiples_loop0.body bytes iter1 out1)
    (iter, out)

/-- [pingo::engine::check::multiples]: loop body 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.multiples_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U32 32#usize) 8#usize) 8#usize)) (Array (Array (Array Std.U32 32#usize)
    8#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c - 1#usize
    let a ← Array.index_usize out i
    let a1 ← engine.check.double a
    let a2 ← Array.update out c a1
    ok (cont (iter1, a2))

/-- [pingo::engine::check::multiples]: loop 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.multiples_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize) :
  Result (Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.multiples_loop1.body iter1 out1)
    (iter, out)

/-- [pingo::engine::check::multiples]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.multiples
  (weights : mldsa.keccak.Stream) (count : Std.Usize) :
  Result ((Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize) ×
    mldsa.keccak.Stream)
  := do
  let bytes := Array.repeat 1024#usize 0#u8
  let a := Array.repeat 32#usize 0#u32
  let a1 := Array.repeat 8#usize a
  let out := Array.repeat 8#usize a1
  let i ← 32#usize * count
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := i }
  let (weights1, s1) ← mldsa.keccak.Stream.squeeze weights s
  let bytes1 := index_mut_back s1
  let out1 ←
    engine.check.multiples_loop0
      { start := 0#usize, «end» := engine.check.SIDE } bytes1 out
  let out2 ←
    engine.check.multiples_loop1 { start := 1#usize, «end» := 8#usize } out1
  ok (out2, weights1)

/-- [pingo::engine::check::small_of]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.small_of_loop0_loop0.body
  (masks : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize masks c
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← 1#u8 <<< c
    let i4 ← lift (i2 &&& i3)
    let i5 ← Array.index_usize out i
    let i6 ← lift (i5 ||| i4)
    let a1 ← Array.update out i i6
    ok (cont (iter1, a1))

/-- [pingo::engine::check::small_of]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.small_of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (out : Array Std.U8 32#usize) (c : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.small_of_loop0_loop0.body masks c iter1
      out1)
    (iter, out)

/-- [pingo::engine::check::small_of]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.small_of_loop0.body
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      engine.check.small_of_loop0_loop0
        { start := 0#usize, «end» := engine.check.SIDE } masks out c
    ok (cont (iter1, out1))

/-- [pingo::engine::check::small_of]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.small_of_loop0
  (iter : core.ops.range.Range Std.Usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.small_of_loop0.body masks iter1 out1)
    (iter, out)

/-- [pingo::engine::check::small_of]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.small_of
  (masks : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  engine.check.small_of_loop0 { start := 0#usize, «end» := 8#usize } masks out

/-- [pingo::engine::check::add_inner_small]: loop body 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_inner_small_loop0_loop0_loop0_loop0.body
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (k : Std.Usize)
  (c : Std.Usize) (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U32 8#usize) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    8#usize) 15#usize)) (Array (Array Std.U32 8#usize) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← k + i
    let a ← Array.index_usize x d
    let i2 ← Array.index_usize a i1
    let i3 ← k + i
    let a1 ← Array.index_usize masks c
    let i4 ← Array.index_usize a1 i3
    let i5 ← lift (i2 &&& i4)
    let i6 ← c + d
    let a2 ← Array.index_usize sums i6
    let i7 ← Array.index_usize a2 i
    let i8 ← lift (i7 ^^^ i5)
    let (a3, index_mut_back) ← Array.index_mut_usize sums i6
    let a4 ← Array.update a3 i i8
    let a5 := index_mut_back a4
    ok (cont (iter1, a5))

/-- [pingo::engine::check::add_inner_small]: loop 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_inner_small_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (sums : Array (Array Std.U32 8#usize) 15#usize) (k : Std.Usize)
  (c : Std.Usize) (d : Std.Usize) :
  Result (Array (Array Std.U32 8#usize) 15#usize)
  := do
  loop
    (fun (iter1, sums1) =>
      engine.check.add_inner_small_loop0_loop0_loop0_loop0.body x masks k c d
      iter1 sums1)
    (iter, sums)

/-- [pingo::engine::check::add_inner_small]: loop body 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_inner_small_loop0_loop0_loop0.body
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (k : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U32 8#usize) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    8#usize) 15#usize)) (Array (Array Std.U32 8#usize) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some d =>
    let sums1 ←
      engine.check.add_inner_small_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := 8#usize } x masks sums k c d
    ok (cont (iter1, sums1))

/-- [pingo::engine::check::add_inner_small]: loop 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_inner_small_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (sums : Array (Array Std.U32 8#usize) 15#usize) (k : Std.Usize)
  (c : Std.Usize) :
  Result (Array (Array Std.U32 8#usize) 15#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.check.add_inner_small_loop0_loop0_loop0.body
      x masks k c iter1 sums1)
    (iter, sums)

/-- [pingo::engine::check::add_inner_small]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_inner_small_loop0_loop0.body
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U32 8#usize) 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    8#usize) 15#usize)) (Array (Array Std.U32 8#usize) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let sums1 ←
      engine.check.add_inner_small_loop0_loop0_loop0
        { start := 0#usize, «end» := 8#usize } x masks sums k c
    ok (cont (iter1, sums1))

/-- [pingo::engine::check::add_inner_small]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_inner_small_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (sums : Array (Array Std.U32 8#usize) 15#usize) (k : Std.Usize) :
  Result (Array (Array Std.U32 8#usize) 15#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.check.add_inner_small_loop0_loop0.body x
      masks k iter1 sums1)
    (iter, sums)

/-- [pingo::engine::check::add_inner_small]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_inner_small_loop0.body
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (sums : Array (Array Std.U32 8#usize) 15#usize) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (Array (Array Std.U32 8#usize) 15#usize)) (Array (Array
    Std.U32 8#usize) 15#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done sums)
  | some k =>
    let sums1 ←
      engine.check.add_inner_small_loop0_loop0
        { start := 0#usize, «end» := 8#usize } x masks sums k
    ok (cont (iter1, sums1))

/-- [pingo::engine::check::add_inner_small]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_inner_small_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (sums : Array (Array Std.U32 8#usize) 15#usize) :
  Result (Array (Array Std.U32 8#usize) 15#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.check.add_inner_small_loop0.body x masks
      iter1 sums1)
    (iter, sums)

/-- [pingo::engine::check::add_inner_small]: loop body 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_inner_small_loop1_loop0.body
  (sums : Array (Array Std.U32 8#usize) 15#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array (Array Std.U64 1#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    1#usize) 27#usize)) (Array (Array Std.U64 1#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some i =>
    let a ← Array.index_usize sums c
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let a1 ← Array.index_usize planes c
    let i3 ← Array.index_usize a1 0#usize
    let i4 ← lift (i3 ^^^ i2)
    let (a2, index_mut_back) ← Array.index_mut_usize planes c
    let a3 ← Array.update a2 0#usize i4
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [pingo::engine::check::add_inner_small]: loop 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_inner_small_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array (Array Std.U64 1#usize) 27#usize)
  (sums : Array (Array Std.U32 8#usize) 15#usize) (c : Std.Usize) :
  Result (Array (Array Std.U64 1#usize) 27#usize)
  := do
  loop
    (fun (iter1, planes1) => engine.check.add_inner_small_loop1_loop0.body sums
      c iter1 planes1)
    (iter, planes)

/-- [pingo::engine::check::add_inner_small]: loop body 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.add_inner_small_loop1.body
  (sums : Array (Array Std.U32 8#usize) 15#usize)
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array (Array Std.U64 1#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    1#usize) 27#usize)) (Array (Array Std.U64 1#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let planes1 ←
      engine.check.add_inner_small_loop1_loop0
        { start := 0#usize, «end» := 8#usize } planes sums c
    ok (cont (iter1, planes1))

/-- [pingo::engine::check::add_inner_small]: loop 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.add_inner_small_loop1
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array (Array Std.U64 1#usize) 27#usize)
  (sums : Array (Array Std.U32 8#usize) 15#usize) :
  Result (Array (Array Std.U64 1#usize) 27#usize)
  := do
  loop
    (fun (iter1, planes1) => engine.check.add_inner_small_loop1.body sums iter1
      planes1)
    (iter, planes)

/-- [pingo::engine::check::add_inner_small]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.add_inner_small
  (planes : Array (Array Std.U64 1#usize) 27#usize)
  (x : Array (Array Std.U32 32#usize) 8#usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array (Array Std.U64 1#usize) 27#usize)
  := do
  let a := Array.repeat 8#usize 0#u32
  let sums := Array.repeat 15#usize a
  let iter ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := 0#usize, «end» := engine.check.SIDE } 8#usize
  let sums1 ← engine.check.add_inner_small_loop0 iter x masks sums
  engine.check.add_inner_small_loop1 { start := 0#usize, «end» := 15#usize }
    planes sums1

/-- [pingo::engine::check::{impl core::ops::drop::Drop for pingo::engine::check::Right}::drop]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Right.Insts.CoreOpsDropDrop.drop
  (self : engine.check.Right) : Result engine.check.Right := do
  match self with
  | engine.check.Right.Small y =>
    let y1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) y
    ok (engine.check.Right.Small y1)
  | engine.check.Right.Wide _ => ok self

/-- [pingo::engine::check::{pingo::engine::check::Right}::runs]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Right.runs_loop0_loop0.body
  (bytes : Array Std.U8 32#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize bytes i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← i2 >>> c
    let i4 ← lift (i3 &&& 1#u32)
    let i5 ← core.num.U32.wrapping_neg i4
    let (a, index_mut_back) ← Array.index_mut_usize out c
    let a1 ← Array.update a i i5
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [pingo::engine::check::{pingo::engine::check::Right}::runs]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Right.runs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 32#usize)
  (out : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.Right.runs_loop0_loop0.body bytes c
      iter1 out1)
    (iter, out)

/-- [pingo::engine::check::{pingo::engine::check::Right}::runs]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Right.runs_loop0.body
  (bytes : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      engine.check.Right.runs_loop0_loop0
        { start := 0#usize, «end» := engine.check.SIDE } bytes out c
    ok (cont (iter1, out1))

/-- [pingo::engine::check::{pingo::engine::check::Right}::runs]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Right.runs_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 32#usize)
  (out : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => engine.check.Right.runs_loop0.body bytes iter1 out1)
    (iter, out)

/-- [pingo::engine::check::{pingo::engine::check::Right}::runs]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Right.runs
  (self : engine.check.Right) («at» : Std.Usize) (count : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  match self with
  | engine.check.Right.Small y =>
    let bytes := Array.repeat 32#usize 0#u8
    let a := Array.repeat 32#usize 0#u32
    let out := Array.repeat 8#usize a
    let i := alloc.vec.Vec.len y
    let i1 ← i - «at»
    let count1 ←
      if i1 < count
      then let i2 := alloc.vec.Vec.len y
           i2 - «at»
      else ok count
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
        { «end» := count1 }
    let i2 ← «at» + count1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) y
        { start := «at», «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let bytes1 := index_mut_back s2
    let out1 ←
      engine.check.Right.runs_loop0 { start := 0#usize, «end» := 8#usize }
        bytes1 out
    let (a1, black_box_back) ← core.hint.black_box out1
    ok (black_box_back a1)
  | engine.check.Right.Wide y => engine.check.Vector.runs y «at» count

/-- [pingo::engine::check::at_coin]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.at_coin_loop0.body
  (weights : Slice engine.ext.Ext) (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (Array Std.U32 27#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 27#usize))) (alloc.vec.Vec (Array Std.U32 27#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some i =>
    let e ← Slice.index_usize weights i
    let a ← engine.ext.expand e
    let factors1 ← alloc.vec.Vec.push factors a
    ok (cont (iter1, factors1))

/-- [pingo::engine::check::at_coin]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.at_coin_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice engine.ext.Ext)
  (factors : alloc.vec.Vec (Array Std.U32 27#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 27#usize))
  := do
  loop
    (fun (iter1, factors1) => engine.check.at_coin_loop0.body weights iter1
      factors1)
    (iter, factors)

/-- [pingo::engine::check::at_coin]: loop body 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.at_coin_loop1_loop0.body
  (a : Array (alloc.vec.Vec Std.U32) 8#usize) (size : Std.Usize)
  (n : Std.Usize) (k : Std.Usize) (here : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 32#usize) 27#usize))) (alloc.vec.Vec (Array (Array Std.U32
    32#usize) 27#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some i =>
    let i1 ← i * size
    let i2 ← i1 + k
    if i2 < n
    then
      let i3 ← i * size
      let i4 ← i3 + k
      let a1 ← engine.check.Vector.runs { planes := a } i4 here
      let a2 ← engine.check.expand a1
      let blocks1 ← alloc.vec.Vec.push blocks a2
      ok (cont (iter1, blocks1))
    else ok (cont (iter1, blocks))

/-- [pingo::engine::check::at_coin]: loop 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.at_coin_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 8#usize) (size : Std.Usize)
  (n : Std.Usize)
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize))
  (k : Std.Usize) (here : Std.Usize) :
  Result (alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize))
  := do
  loop
    (fun (iter1, blocks1) => engine.check.at_coin_loop1_loop0.body a size n k
      here iter1 blocks1)
    (iter, blocks)

/-- [pingo::engine::check::at_coin]: loop body 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.at_coin_loop1_loop1_loop0_loop0.body
  (factors : alloc.vec.Vec (Array Std.U32 27#usize))
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize))
  (l : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 4#usize)) (Array (Array Std.U64 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 32#usize) 27#usize)) blocks i
    let a1 ← Array.index_usize a l
    let i1 ← j + 4#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) a1
        { start := j, «end» := i1 }
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        27#usize)) factors i
    let i2 ← Array.index_usize a2 l
    let a3 := Array.repeat 4#usize i2
    let s1 ← lift (Array.to_slice a3)
    let sums1 ← engine.check.add_parts sums s s1
    ok (cont (iter1, sums1))

/-- [pingo::engine::check::at_coin]: loop 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.at_coin_loop1_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (Array Std.U32 27#usize))
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize))
  (l : Std.Usize) (j : Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (Array (Array Std.U64 4#usize) 4#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.check.at_coin_loop1_loop1_loop0_loop0.body
      factors blocks l j iter1 sums1)
    (iter, sums)

/-- [pingo::engine::check::at_coin]: loop body 6:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.at_coin_loop1_loop1_loop0_loop1.body
  (l : Std.Usize) (j : Std.Usize)
  (sums : Array (Array Std.U64 4#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Array (Array Std.U64 32#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    32#usize) 27#usize)) (Array (Array Std.U64 32#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some e =>
    let a ← Array.index_usize sums 0#usize
    let i ← Array.index_usize a e
    let i1 ← lift (i &&& engine.ext.HOLES)
    let a1 ← Array.index_usize sums 1#usize
    let i2 ← Array.index_usize a1 e
    let i3 ← engine.ext.HOLES <<< 1#i32
    let i4 ← lift (i2 &&& i3)
    let low ← lift (i1 ||| i4)
    let a2 ← Array.index_usize sums 2#usize
    let i5 ← Array.index_usize a2 e
    let i6 ← engine.ext.HOLES <<< 2#i32
    let high ← lift (i5 &&& i6)
    let i7 ← lift (low ||| high)
    let a3 ← Array.index_usize sums 3#usize
    let i8 ← Array.index_usize a3 e
    let i9 ← engine.ext.HOLES <<< 3#i32
    let i10 ← lift (i8 &&& i9)
    let i11 ← j + e
    let (a4, index_mut_back) ← Array.index_mut_usize leaves l
    let i12 ← lift (i7 ||| i10)
    let a5 ← Array.update a4 i11 i12
    let a6 := index_mut_back a5
    ok (cont (iter1, a6))

/-- [pingo::engine::check::at_coin]: loop 6:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.at_coin_loop1_loop1_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Array (Array Std.U64 32#usize) 27#usize) (l : Std.Usize)
  (j : Std.Usize) (sums : Array (Array Std.U64 4#usize) 4#usize) :
  Result (Array (Array Std.U64 32#usize) 27#usize)
  := do
  loop
    (fun (iter1, leaves1) => engine.check.at_coin_loop1_loop1_loop0_loop1.body
      l j sums iter1 leaves1)
    (iter, leaves)

/-- [pingo::engine::check::at_coin]: loop body 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.at_coin_loop1_loop1_loop0.body
  (factors : alloc.vec.Vec (Array Std.U32 27#usize))
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize))
  (l : Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (leaves : Array (Array Std.U64 32#usize) 27#usize) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (Array (Array Std.U64 32#usize) 27#usize)) (Array (Array
    Std.U64 32#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done leaves)
  | some j =>
    let a := Array.repeat 4#usize 0#u64
    let sums := Array.repeat 4#usize a
    let i := alloc.vec.Vec.len blocks
    let sums1 ←
      engine.check.at_coin_loop1_loop1_loop0_loop0
        { start := 0#usize, «end» := i } factors blocks l j sums
    let leaves1 ←
      engine.check.at_coin_loop1_loop1_loop0_loop1
        { start := 0#usize, «end» := 4#usize } leaves l j sums1
    ok (cont (iter1, leaves1))

/-- [pingo::engine::check::at_coin]: loop 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.at_coin_loop1_loop1_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (factors : alloc.vec.Vec (Array Std.U32 27#usize))
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize))
  (leaves : Array (Array Std.U64 32#usize) 27#usize) (l : Std.Usize) :
  Result (Array (Array Std.U64 32#usize) 27#usize)
  := do
  loop
    (fun (iter1, leaves1) => engine.check.at_coin_loop1_loop1_loop0.body
      factors blocks l iter1 leaves1)
    (iter, leaves)

/-- [pingo::engine::check::at_coin]: loop body 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.at_coin_loop1_loop1.body
  (factors : alloc.vec.Vec (Array Std.U32 27#usize))
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize))
  (iter : core.ops.range.Range Std.Usize)
  (leaves : Array (Array Std.U64 32#usize) 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    32#usize) 27#usize)) (Array (Array Std.U64 32#usize) 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done leaves)
  | some l =>
    let iter2 ←
      core.iter.traits.iterator.Iterator.step_by.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { start := 0#usize, «end» := engine.check.SIDE } 4#usize
    let leaves1 ←
      engine.check.at_coin_loop1_loop1_loop0 iter2 factors blocks leaves l
    ok (cont (iter1, leaves1))

/-- [pingo::engine::check::at_coin]: loop 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.at_coin_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (Array Std.U32 27#usize))
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize))
  (leaves : Array (Array Std.U64 32#usize) 27#usize) :
  Result (Array (Array Std.U64 32#usize) 27#usize)
  := do
  loop
    (fun (iter1, leaves1) => engine.check.at_coin_loop1_loop1.body factors
      blocks iter1 leaves1)
    (iter, leaves)

/-- [pingo::engine::check::at_coin]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.at_coin_loop1.body
  (a : Array (alloc.vec.Vec Std.U32) 8#usize) (weights : Slice engine.ext.Ext)
  (size : Std.Usize) (n : Std.Usize)
  (factors : alloc.vec.Vec (Array Std.U32 27#usize))
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (out : engine.check.Vector)
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize)) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × engine.check.Vector × (alloc.vec.Vec (Array (Array Std.U32
    32#usize) 27#usize))) (engine.check.Vector × (alloc.vec.Vec (Array (Array
    Std.U32 32#usize) 27#usize))))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (out, blocks))
  | some k =>
    let v ← Array.index_usize out.planes 0#usize
    let i := alloc.vec.Vec.len v
    let i1 ← i - k
    let here ←
      if i1 < engine.check.SIDE
      then
        do
        let v1 ← Array.index_usize out.planes 0#usize
        let i2 := alloc.vec.Vec.len v1
        i2 - k
      else ok engine.check.SIDE
    let blocks1 ← alloc.vec.Vec.clear Global blocks
    let i2 := Slice.len weights
    let blocks2 ←
      engine.check.at_coin_loop1_loop0 { start := 0#usize, «end» := i2 } a size
        n blocks1 k here
    let a1 := Array.repeat 32#usize 0#u64
    let leaves := Array.repeat 27#usize a1
    let leaves1 ←
      engine.check.at_coin_loop1_loop1
        { start := 0#usize, «end» := engine.ext.LEAVES } factors blocks2 leaves
    let a2 ← engine.ext.gather leaves1
    let out1 ← engine.check.Vector.put out k a2 here
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) leaves1
    ok (cont (iter1, out1, blocks2))

/-- [pingo::engine::check::at_coin]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.at_coin_loop1
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (a : Array (alloc.vec.Vec Std.U32) 8#usize) (weights : Slice engine.ext.Ext)
  (size : Std.Usize) (n : Std.Usize) (out : engine.check.Vector)
  (factors : alloc.vec.Vec (Array Std.U32 27#usize))
  (blocks : alloc.vec.Vec (Array (Array Std.U32 32#usize) 27#usize)) :
  Result (engine.check.Vector × (alloc.vec.Vec (Array (Array Std.U32 32#usize)
    27#usize)))
  := do
  loop
    (fun (iter1, out1, blocks1) => engine.check.at_coin_loop1.body a weights
      size n factors iter1 out1 blocks1)
    (iter, out, blocks)

/-- [pingo::engine::check::at_coin]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.at_coin
  (v : engine.check.Vector) (weights : Slice engine.ext.Ext) (size : Std.Usize)
  :
  Result (core.result.Result engine.check.Vector Abort)
  := do
  let v1 ← Array.index_usize v.planes 0#usize
  let n := alloc.vec.Vec.len v1
  let n1 ← if n < size
           then ok n
           else ok size
  let r ← engine.check.Vector.zero n1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len weights
    let factors ←
      engine.check.at_coin_loop0 { start := 0#usize, «end» := i } weights
        (alloc.vec.Vec.new (Array Std.U32 27#usize))
    let i1 := Slice.len weights
    let blocks :=
      alloc.vec.Vec.with_capacity (Array (Array Std.U32 32#usize) 27#usize) i1
    let v2 ← Array.index_usize val.planes 0#usize
    let i2 := alloc.vec.Vec.len v2
    let iter ←
      core.iter.traits.iterator.Iterator.step_by.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { start := 0#usize, «end» := i2 } engine.check.SIDE
    let (out, blocks1) ←
      engine.check.at_coin_loop1 iter v.planes weights size n val factors
        blocks
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        27#usize (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) blocks1
    ok (core.result.Result.Ok out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      engine.check.Vector (core.convert.FromSame Abort) residual

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Right.at_coin_loop0_loop0.body
  (weights : Slice engine.ext.Ext) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    engine.ext.Ext 8#usize))) (alloc.vec.Vec (Array engine.ext.Ext 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done multiples)
  | some c =>
    let e ← Slice.index_usize weights i
    let i1 ← 1#u8 <<< c
    let e1 ← engine.ext.Ext.scale e i1
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        engine.ext.Ext 8#usize)) multiples i
    let a1 ← Array.update a c e1
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Right.at_coin_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice engine.ext.Ext)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) (i : Std.Usize) :
  Result (alloc.vec.Vec (Array engine.ext.Ext 8#usize))
  := do
  loop
    (fun (iter1, multiples1) => engine.check.Right.at_coin_loop0_loop0.body
      weights i iter1 multiples1)
    (iter, multiples)

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Right.at_coin_loop0.body
  (weights : Slice engine.ext.Ext) (iter : core.ops.range.Range Std.Usize)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    engine.ext.Ext 8#usize))) (alloc.vec.Vec (Array engine.ext.Ext 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done multiples)
  | some i =>
    let multiples1 ←
      engine.check.Right.at_coin_loop0_loop0
        { start := 0#usize, «end» := 8#usize } weights multiples i
    ok (cont (iter1, multiples1))

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Right.at_coin_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice engine.ext.Ext)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) :
  Result (alloc.vec.Vec (Array engine.ext.Ext 8#usize))
  := do
  loop
    (fun (iter1, multiples1) => engine.check.Right.at_coin_loop0.body weights
      iter1 multiples1)
    (iter, multiples)

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop body 6:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Right.at_coin_loop1_loop0_loop0_loop0_loop0.body
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) (i : Std.Usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize)
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some e =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        engine.ext.Ext 8#usize)) multiples i
    let e1 ← Array.index_usize a c
    let i1 ← Array.index_usize e1 d
    let a1 ← Array.index_usize masks c
    let i2 ← Array.index_usize a1 e
    let i3 ← lift (i1 &&& i2)
    let a2 ← Array.index_usize sum d
    let i4 ← Array.index_usize a2 e
    let i5 ← lift (i4 ^^^ i3)
    let (a3, index_mut_back) ← Array.index_mut_usize sum d
    let a4 ← Array.update a3 e i5
    let a5 := index_mut_back a4
    ok (cont (iter1, a5))

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop 6:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Right.at_coin_loop1_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize))
  (sum : Array (Array Std.U32 32#usize) 8#usize) (i : Std.Usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize)
  (d : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, sum1) =>
      engine.check.Right.at_coin_loop1_loop0_loop0_loop0_loop0.body multiples i
      masks c d iter1 sum1)
    (iter, sum)

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop body 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Right.at_coin_loop1_loop0_loop0_loop0.body
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) (i : Std.Usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some d =>
    let sum1 ←
      engine.check.Right.at_coin_loop1_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.check.SIDE } multiples sum i masks
        c d
    ok (cont (iter1, sum1))

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Right.at_coin_loop1_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize))
  (sum : Array (Array Std.U32 32#usize) 8#usize) (i : Std.Usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, sum1) =>
      engine.check.Right.at_coin_loop1_loop0_loop0_loop0.body multiples i masks
      c iter1 sum1)
    (iter, sum)

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop body 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Right.at_coin_loop1_loop0_loop0.body
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) (i : Std.Usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let sum1 ←
      engine.check.Right.at_coin_loop1_loop0_loop0_loop0
        { start := 0#usize, «end» := 8#usize } multiples sum i masks c
    ok (cont (iter1, sum1))

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Right.at_coin_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize))
  (sum : Array (Array Std.U32 32#usize) 8#usize) (i : Std.Usize)
  (masks : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, sum1) => engine.check.Right.at_coin_loop1_loop0_loop0.body
      multiples i masks iter1 sum1)
    (iter, sum)

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop body 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Right.at_coin_loop1_loop0.body
  (v : alloc.vec.Vec Std.U8) (size : Std.Usize) (n : Std.Usize)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize)) (Array (Array Std.U32 32#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← i * size
    let i2 ← i1 + k
    if i2 < n
    then
      let i3 ← i * size
      let i4 ← i3 + k
      let masks ←
        engine.check.Right.runs (engine.check.Right.Small v) i4
          engine.check.SIDE
      let sum1 ←
        engine.check.Right.at_coin_loop1_loop0_loop0
          { start := 0#usize, «end» := 8#usize } multiples sum i masks
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Right.at_coin_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (size : Std.Usize) (n : Std.Usize)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) (k : Std.Usize)
  (sum : Array (Array Std.U32 32#usize) 8#usize) :
  Result (Array (Array Std.U32 32#usize) 8#usize)
  := do
  loop
    (fun (iter1, sum1) => engine.check.Right.at_coin_loop1_loop0.body v size n
      multiples k iter1 sum1)
    (iter, sum)

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop body 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Right.at_coin_loop1.body
  (v : alloc.vec.Vec Std.U8) (weights : Slice engine.ext.Ext)
  (size : Std.Usize) (n : Std.Usize)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize))
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (out : engine.check.Vector) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × engine.check.Vector) engine.check.Vector)
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some k =>
    let a := Array.repeat 32#usize 0#u32
    let sum := Array.repeat 8#usize a
    let i := Slice.len weights
    let sum1 ←
      engine.check.Right.at_coin_loop1_loop0 { start := 0#usize, «end» := i } v
        size n multiples k sum
    let out1 ← engine.check.Vector.put out k sum1 engine.check.SIDE
    ok (cont (iter1, out1))

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]: loop 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Right.at_coin_loop1
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (v : alloc.vec.Vec Std.U8) (weights : Slice engine.ext.Ext)
  (size : Std.Usize) (n : Std.Usize) (out : engine.check.Vector)
  (multiples : alloc.vec.Vec (Array engine.ext.Ext 8#usize)) :
  Result engine.check.Vector
  := do
  loop
    (fun (iter1, out1) => engine.check.Right.at_coin_loop1.body v weights size
      n multiples iter1 out1)
    (iter, out)

/-- [pingo::engine::check::{pingo::engine::check::Right}::at_coin]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Right.at_coin
  (self : engine.check.Right) (weights : Slice engine.ext.Ext)
  (size : Std.Usize) :
  Result (core.result.Result engine.check.Vector Abort)
  := do
  match self with
  | engine.check.Right.Small y =>
    let n := alloc.vec.Vec.len y
    let r ← engine.check.Vector.zero size
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a := Array.repeat 8#usize engine.ext.Ext.ZERO
      let i := Slice.len weights
      let multiples ←
        alloc.vec.from_elem (core.clone.CloneArray 8#usize
          engine.ext.Ext.Insts.CoreCloneClone) a i
      let i1 := Slice.len weights
      let multiples1 ←
        engine.check.Right.at_coin_loop0 { start := 0#usize, «end» := i1 }
          weights multiples
      let iter ←
        core.iter.traits.iterator.Iterator.step_by.trait_default
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
          { start := 0#usize, «end» := size } engine.check.SIDE
      let out ←
        engine.check.Right.at_coin_loop1 iter y weights size n val multiples1
      ok (core.result.Result.Ok out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        engine.check.Vector (core.convert.FromSame Abort) residual
  | engine.check.Right.Wide y => engine.check.at_coin y weights size

/-- [pingo::engine::check::{impl core::ops::drop::Drop for pingo::engine::check::Claim}::drop]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Claim.Insts.CoreOpsDropDrop.drop
  (self : engine.check.Claim) : Result engine.check.Claim := do
  let e ← engine.ext.Ext.Insts.ZeroizeZeroize.zeroize self.z
  ok { self with z := e }

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.batch_loop0.body
  (lines : Slice engine.check.Line) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some p =>
    let l ← Slice.index_usize lines p
    let i := alloc.vec.Vec.len l.products
    let i1 ← count * i
    let n1 ← n + i1
    ok (cont (iter1, n1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.batch_loop0
  (iter : core.ops.range.Range Std.Usize) (lines : Slice engine.check.Line)
  (count : Std.Usize) (n : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, n1) => engine.check.Claim.batch_loop0.body lines count iter1
      n1)
    (iter, n)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop body 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.batch_loop1_loop0_loop0.body
  (lines : Slice engine.check.Line) (count : Std.Usize) («at» : Std.Usize)
  (p : Std.Usize) (k : Std.Usize) (here : Std.Usize)
  (multiples : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (x : engine.check.Vector)
  (y : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.check.Vector ×
    (alloc.vec.Vec Std.U8)) (engine.check.Vector × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some t =>
    let a := Array.repeat 32#usize 0#u32
    let left := Array.repeat 8#usize a
    let l ← Slice.index_usize lines p
    let (_, w) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (engine.small.Wire × engine.small.Wire)) l.products t
    let right ← engine.check.masks w k
    let l1 ← Slice.index_usize lines p
    let (w1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (engine.small.Wire × engine.small.Wire)) l1.products t
    let a1 ← engine.check.masks w1 k
    let left1 ← engine.check.add_weighed left multiples a1
    let i ← t * count
    let i1 ← «at» + i
    let «to» ← i1 + k
    let x1 ← engine.check.Vector.put x «to» left1 here
    let i2 ← «to» + here
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) y { start := «to», «end» := i2 }
    let a2 ← engine.check.small_of right
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a2
        { «end» := here }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let y1 := index_mut_back s2
    ok (cont (iter1, x1, y1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.batch_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (lines : Slice engine.check.Line)
  (count : Std.Usize) (x : engine.check.Vector) (y : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) (p : Std.Usize) (k : Std.Usize) (here : Std.Usize)
  (multiples : Array (Array (Array Std.U32 32#usize) 8#usize) 8#usize) :
  Result (engine.check.Vector × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, x1, y1) => engine.check.Claim.batch_loop1_loop0_loop0.body
      lines count «at» p k here multiples iter1 x1 y1)
    (iter, x, y)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop body 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.batch_loop1_loop0.body
  (lines : Slice engine.check.Line) (count : Std.Usize) («at» : Std.Usize)
  (p : Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (weights : mldsa.keccak.Stream) (x : engine.check.Vector)
  (y : alloc.vec.Vec Std.U8) (z : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × mldsa.keccak.Stream × engine.check.Vector × (alloc.vec.Vec
    Std.U8) × (Array (Array Std.U32 32#usize) 8#usize)) (mldsa.keccak.Stream ×
    engine.check.Vector × (alloc.vec.Vec Std.U8) × (Array (Array Std.U32
    32#usize) 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (weights, x, y, z))
  | some k =>
    let i ← count - k
    let here ←
      if i < engine.check.SIDE
      then count - k
      else ok engine.check.SIDE
    let (multiples, weights1) ← engine.check.multiples weights here
    let l ← Slice.index_usize lines p
    let a ← engine.check.masks l.rest k
    let z1 ← engine.check.add_weighed z multiples a
    let l1 ← Slice.index_usize lines p
    let i1 := alloc.vec.Vec.len l1.products
    let (x1, y1) ←
      engine.check.Claim.batch_loop1_loop0_loop0
        { start := 0#usize, «end» := i1 } lines count x y «at» p k here
        multiples
    ok (cont (iter1, weights1, x1, y1, z1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.batch_loop1_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (lines : Slice engine.check.Line) (count : Std.Usize)
  (weights : mldsa.keccak.Stream) (x : engine.check.Vector)
  (y : alloc.vec.Vec Std.U8) (z : Array (Array Std.U32 32#usize) 8#usize)
  («at» : Std.Usize) (p : Std.Usize) :
  Result (mldsa.keccak.Stream × engine.check.Vector × (alloc.vec.Vec Std.U8) ×
    (Array (Array Std.U32 32#usize) 8#usize))
  := do
  loop
    (fun (iter1, weights1, x1, y1, z1) =>
      engine.check.Claim.batch_loop1_loop0.body lines count «at» p iter1
      weights1 x1 y1 z1)
    (iter, weights, x, y, z)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.batch_loop1.body
  (lines : Slice engine.check.Line) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weights : mldsa.keccak.Stream)
  (x : engine.check.Vector) (y : alloc.vec.Vec Std.U8)
  (z : Array (Array Std.U32 32#usize) 8#usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    engine.check.Vector × (alloc.vec.Vec Std.U8) × (Array (Array Std.U32
    32#usize) 8#usize) × Std.Usize) (mldsa.keccak.Stream × engine.check.Vector
    × (alloc.vec.Vec Std.U8) × (Array (Array Std.U32 32#usize) 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, x, y, z))
  | some p =>
    let iter2 ←
      core.iter.traits.iterator.Iterator.step_by.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { start := 0#usize, «end» := count } engine.check.SIDE
    let (weights1, x1, y1, z1) ←
      engine.check.Claim.batch_loop1_loop0 iter2 lines count weights x y z «at»
        p
    let l ← Slice.index_usize lines p
    let i := alloc.vec.Vec.len l.products
    let i1 ← count * i
    let at1 ← «at» + i1
    ok (cont (iter1, weights1, x1, y1, z1, at1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.batch_loop1
  (iter : core.ops.range.Range Std.Usize) (lines : Slice engine.check.Line)
  (count : Std.Usize) (weights : mldsa.keccak.Stream) (x : engine.check.Vector)
  (y : alloc.vec.Vec Std.U8) (z : Array (Array Std.U32 32#usize) 8#usize)
  («at» : Std.Usize) :
  Result (mldsa.keccak.Stream × engine.check.Vector × (alloc.vec.Vec Std.U8) ×
    (Array (Array Std.U32 32#usize) 8#usize))
  := do
  loop
    (fun (iter1, weights1, x1, y1, z1, at1) =>
      engine.check.Claim.batch_loop1.body lines count iter1 weights1 x1 y1 z1
      at1)
    (iter, weights, x, y, z, «at»)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop body 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.batch_loop2_loop0.body
  (z : Array (Array Std.U32 32#usize) 8#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let a ← Array.index_usize z c
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize sum c
    let i3 ← lift (i2 ^^^ i1)
    let a1 ← Array.update sum c i3
    ok (cont (iter1, a1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.batch_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 32#usize) 8#usize) (sum : Array Std.U32 8#usize)
  (c : Std.Usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, sum1) => engine.check.Claim.batch_loop2_loop0.body z c iter1
      sum1)
    (iter, sum)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop body 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.batch_loop2.body
  (z : Array (Array Std.U32 32#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let sum1 ←
      engine.check.Claim.batch_loop2_loop0
        { start := 0#usize, «end» := engine.check.SIDE } z sum c
    ok (cont (iter1, sum1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]: loop 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.batch_loop2
  (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 32#usize) 8#usize) (sum : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, sum1) => engine.check.Claim.batch_loop2.body z iter1 sum1)
    (iter, sum)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::batch]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Claim.batch
  (lines : Slice engine.check.Line) (count : Std.Usize)
  (weights : mldsa.keccak.Stream) (last : engine.ext.Ext) :
  Result ((core.result.Result engine.check.Claim Abort) × mldsa.keccak.Stream)
  := do
  let i := Slice.len lines
  let n ←
    engine.check.Claim.batch_loop0 { start := 0#usize, «end» := i } lines count
      1#usize
  let r ← engine.check.Vector.zero n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← engine.check.room core.marker.CopyU8 core.default.DefaultU8 n
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a := Array.repeat 32#usize 0#u32
      let z := Array.repeat 8#usize a
      let i1 := Slice.len lines
      let (weights1, x, y, z1) ←
        engine.check.Claim.batch_loop1 { start := 0#usize, «end» := i1 } lines
          count weights val val1 z 0#usize
      let i2 ← n - 1#usize
      let x1 ← engine.check.Vector.set x i2 last
      let sum := Array.repeat 8#usize 0#u32
      let sum1 ←
        engine.check.Claim.batch_loop2 { start := 0#usize, «end» := 8#usize }
          z1 sum
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) z1
      ok (core.result.Result.Ok
        { x := x1, y := (engine.check.Right.Small y), z := sum1 }, weights1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          engine.check.Claim (core.convert.FromSame Abort) residual
      ok (r2, weights)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        engine.check.Claim (core.convert.FromSame Abort) residual
    ok (r1, weights)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop body 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.values_loop0_loop0.body
  (b : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (scale : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scale)
  | some i =>
    let i1 ← b + m
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← engine.small.weight i b i2
    let i4 ← m * b
    let i5 ← i4 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        scale i5
    let scale1 := index_mut_back i3
    ok (cont (iter1, scale1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop 1:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (scale : alloc.vec.Vec Std.U8) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, scale1) => engine.check.Claim.values_loop0_loop0.body b m
      iter1 scale1)
    (iter, scale)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.values_loop0.body
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (scale : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scale)
  | some m =>
    let scale1 ←
      engine.check.Claim.values_loop0_loop0 { start := 0#usize, «end» := b } b
        scale m
    ok (cont (iter1, scale1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.values_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (scale : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, scale1) => engine.check.Claim.values_loop0.body b iter1
      scale1)
    (iter, scale)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop body 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.values_loop1_loop0.body
  (v : engine.check.Vector) (r : engine.check.Right) (size : Std.Usize)
  (k : Std.Usize) (here : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (y : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U32 32#usize) 8#usize)) × (alloc.vec.Vec (Array (Array Std.U32
    32#usize) 8#usize))) (engine.check.Vector × (alloc.vec.Vec (Array (Array
    Std.U32 32#usize) 8#usize)) × (alloc.vec.Vec (Array (Array Std.U32
    32#usize) 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, x, y))
  | some i =>
    let i1 ← i * size
    let i2 ← i1 + k
    let v1 ← Array.index_usize v.planes 0#usize
    let i3 := alloc.vec.Vec.len v1
    if i2 < i3
    then
      let i4 ← i * size
      let i5 ← i4 + k
      let a ← engine.check.Vector.runs v i5 here
      let x1 ← alloc.vec.Vec.push x a
      let i6 ← i * size
      let i7 ← i6 + k
      let a1 ← engine.check.Right.runs r i7 here
      let y1 ← alloc.vec.Vec.push y a1
      ok (cont (iter1, x1, y1))
    else ok (cont (iter1, x, y))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop 3:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.values_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : engine.check.Vector)
  (r : engine.check.Right) (size : Std.Usize) (k : Std.Usize)
  (here : Std.Usize)
  (x : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (y : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize)) :
  Result (engine.check.Vector × (alloc.vec.Vec (Array (Array Std.U32 32#usize)
    8#usize)) × (alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize)))
  := do
  loop
    (fun (iter1, x1, y1) => engine.check.Claim.values_loop1_loop0.body v r size
      k here iter1 x1 y1)
    (iter, x, y)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop body 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.values_loop1_loop1.body
  (x : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (y : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize))
  (wide1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U64 1#usize) 27#usize)) × Bool) ((alloc.vec.Vec (Array (Array
    Std.U64 1#usize) 27#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (leaves, wide1))
  | some i =>
    if wide1
    then
      let i1 ← i - 1#usize
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U64 1#usize) 27#usize)) leaves i1
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U32 32#usize) 8#usize)) x i
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U32 32#usize) 8#usize)) y i
      let a3 ← engine.check.add_inner a a1 a2
      let leaves1 := index_mut_back a3
      ok (cont (iter1, leaves1, true))
    else
      let i1 ← i - 1#usize
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U64 1#usize) 27#usize)) leaves i1
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U32 32#usize) 8#usize)) x i
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U32 32#usize) 8#usize)) y i
      let a3 ← engine.check.add_inner_small a a1 a2
      let leaves1 := index_mut_back a3
      ok (cont (iter1, leaves1, false))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop 4:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.values_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize))
  (wide1 : Bool) (x : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (y : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize)) :
  Result ((alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize)) × Bool)
  := do
  loop
    (fun (iter1, leaves1, wide2) => engine.check.Claim.values_loop1_loop1.body
      x y iter1 leaves1 wide2)
    (iter, leaves, wide1)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop body 6:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.values_loop1_loop2_loop0.body
  (b : Std.Usize) (scale : alloc.vec.Vec Std.U8)
  (x : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (y : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize)) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (left : Array (Array Std.U32 32#usize) 8#usize)
  (right : Array (Array Std.U32 32#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    32#usize) 8#usize) × (Array (Array Std.U32 32#usize) 8#usize)) ((Array
    (Array Std.U32 32#usize) 8#usize) × (Array (Array Std.U32 32#usize)
    8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 32#usize) 8#usize)) x i
    let i1 ← m * b
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) scale
        i2
    let left1 ← engine.check.add_scaled left a i3
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array
        Std.U32 32#usize) 8#usize)) y i
    let i4 ← m * b
    let i5 ← i4 + i
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) scale
        i5
    let right1 ← engine.check.add_scaled right a1 i6
    ok (cont (iter1, left1, right1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop 6:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.values_loop1_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (scale : alloc.vec.Vec Std.U8)
  (x : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (y : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize)) (m : Std.Usize)
  (left : Array (Array Std.U32 32#usize) 8#usize)
  (right : Array (Array Std.U32 32#usize) 8#usize) :
  Result ((Array (Array Std.U32 32#usize) 8#usize) × (Array (Array Std.U32
    32#usize) 8#usize))
  := do
  loop
    (fun (iter1, left1, right1) =>
      engine.check.Claim.values_loop1_loop2_loop0.body b scale x y m iter1
      left1 right1)
    (iter, left, right)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop body 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.values_loop1_loop2.body
  (b : Std.Usize) (scale : alloc.vec.Vec Std.U8)
  (x : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (y : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize))
  (wide1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.U64 1#usize) 27#usize)) × Bool) ((alloc.vec.Vec (Array (Array
    Std.U64 1#usize) 27#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (leaves, wide1))
  | some m =>
    let a := Array.repeat 32#usize 0#u32
    let left := Array.repeat 8#usize a
    let a1 := Array.repeat 32#usize 0#u32
    let right := Array.repeat 8#usize a1
    let i := alloc.vec.Vec.len x
    let (left1, right1) ←
      engine.check.Claim.values_loop1_loop2_loop0
        { start := 0#usize, «end» := i } b scale x y m left right
    if wide1
    then
      let i1 ← b - 1#usize
      let i2 ← i1 + m
      let (a2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U64 1#usize) 27#usize)) leaves i2
      let a3 ← engine.check.add_inner a2 left1 right1
      let leaves1 := index_mut_back a3
      ok (cont (iter1, leaves1, true))
    else
      let i1 ← b - 1#usize
      let i2 ← i1 + m
      let (a2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U64 1#usize) 27#usize)) leaves i2
      let a3 ← engine.check.add_inner_small a2 left1 right1
      let leaves1 := index_mut_back a3
      ok (cont (iter1, leaves1, false))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop 5:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.values_loop1_loop2
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (scale : alloc.vec.Vec Std.U8)
  (leaves : alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize))
  (wide1 : Bool) (x : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize))
  (y : alloc.vec.Vec (Array (Array Std.U32 32#usize) 8#usize)) :
  Result ((alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize)) × Bool)
  := do
  loop
    (fun (iter1, leaves1, wide2) => engine.check.Claim.values_loop1_loop2.body
      b scale x y iter1 leaves1 wide2)
    (iter, leaves, wide1)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop body 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.values_loop1.body
  (r : engine.check.Right) (b : Std.Usize) (size : Std.Usize)
  (scale : alloc.vec.Vec Std.U8)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (v : engine.check.Vector)
  (leaves : alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize))
  (wide1 : Bool) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × engine.check.Vector × (alloc.vec.Vec (Array (Array Std.U64
    1#usize) 27#usize)) × Bool) ((alloc.vec.Vec (Array (Array Std.U64 1#usize)
    27#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (leaves, wide1))
  | some k =>
    let i ← size - k
    let here ← if i < engine.check.SIDE
               then size - k
               else ok engine.check.SIDE
    let x :=
      alloc.vec.Vec.with_capacity (Array (Array Std.U32 32#usize) 8#usize) b
    let y :=
      alloc.vec.Vec.with_capacity (Array (Array Std.U32 32#usize) 8#usize) b
    let (v1, x1, y1) ←
      engine.check.Claim.values_loop1_loop0 { start := 0#usize, «end» := b } v
        r size k here x y
    let i1 := alloc.vec.Vec.len x1
    let (leaves1, wide2) ←
      engine.check.Claim.values_loop1_loop1 { start := 1#usize, «end» := i1 }
        leaves wide1 x1 y1
    let i2 ← b - 1#usize
    let (leaves2, wide3) ←
      engine.check.Claim.values_loop1_loop2 { start := 0#usize, «end» := i2 } b
        scale leaves1 wide2 x1 y1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        8#usize (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) x1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        8#usize (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) y1
    ok (cont (iter1, v1, leaves2, wide3))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop 2:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.values_loop1
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (v : engine.check.Vector) (r : engine.check.Right) (b : Std.Usize)
  (size : Std.Usize) (scale : alloc.vec.Vec Std.U8)
  (leaves : alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize))
  (wide1 : Bool) :
  Result ((alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize)) × Bool)
  := do
  loop
    (fun (iter1, v1, leaves1, wide2) => engine.check.Claim.values_loop1.body r
      b size scale iter1 v1 leaves1 wide2)
    (iter, v, leaves, wide1)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop body 8:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.values_loop2_loop0.body
  (planes : Array (Array Std.U64 1#usize) 15#usize)
  (iter : core.ops.range.Range Std.Usize) (value : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some c =>
    let a ← Array.index_usize planes c
    let i ← Array.index_usize a 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let a1 ← Array.update value c i1
    ok (cont (iter1, a1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop 8:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.values_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (planes : Array (Array Std.U64 1#usize) 15#usize)
  (value : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, value1) => engine.check.Claim.values_loop2_loop0.body planes
      iter1 value1)
    (iter, value)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop body 7:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.values_loop2.body
  (leaves : alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize))
  (iter : core.ops.range.Range Std.Usize) (wide1 : Bool)
  (out : alloc.vec.Vec engine.ext.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    engine.ext.Ext)) (alloc.vec.Vec engine.ext.Ext))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    if wide1
    then
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U64 1#usize) 27#usize)) leaves m
      let a1 ← engine.ext.gather a
      let e ← engine.ext.Ext.of_planes a1
      let out1 ← alloc.vec.Vec.push out e
      ok (cont (iter1, true, out1))
    else
      let a := Array.repeat 1#usize 0#u64
      let planes := Array.repeat 15#usize a
      let value := Array.repeat 8#usize 0#u32
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut planes)
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          (Array Std.U64 1#usize) 27#usize)) leaves m
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64
          1#usize))) a1 { «end» := 15#usize }
      let s2 ←
        core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 1#usize
          core.marker.CopyU64) s s1
      let planes1 := to_slice_mut_back s2
      let planes2 ← engine.ext.lower planes1
      let value1 ←
        engine.check.Claim.values_loop2_loop0
          { start := 0#usize, «end» := 8#usize } planes2 value
      let out1 ← alloc.vec.Vec.push out value1
      ok (cont (iter1, false, out1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]: loop 7:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.values_loop2
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array (Array Std.U64 1#usize) 27#usize))
  (wide1 : Bool) (out : alloc.vec.Vec engine.ext.Ext) :
  Result (alloc.vec.Vec engine.ext.Ext)
  := do
  loop
    (fun (iter1, wide2, out1) => engine.check.Claim.values_loop2.body leaves
      iter1 wide2 out1)
    (iter, wide1, out)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::values]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Claim.values
  (self : engine.check.Claim) (b : Std.Usize) (size : Std.Usize) :
  Result (alloc.vec.Vec engine.ext.Ext)
  := do
  let i ← b - 1#usize
  let i1 ← i * b
  let scale ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 ← b - 1#usize
  let scale1 ←
    engine.check.Claim.values_loop0 { start := 0#usize, «end» := i2 } b scale
  let a := Array.repeat 1#usize 0#u64
  let a1 := Array.repeat 27#usize a
  let i3 ← 2#usize * b
  let i4 ← i3 - 2#usize
  let leaves ←
    alloc.vec.from_elem (core.clone.CloneArray 27#usize (core.clone.CloneArray
      1#usize core.clone.CloneU64)) a1 i4
  let (r, wide1) ←
    match self.y with
    | engine.check.Right.Small _ => ok (self.y, false)
    | engine.check.Right.Wide _ => ok (self.y, true)
  let iter ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := 0#usize, «end» := size } engine.check.SIDE
  let (leaves1, wide2) ←
    engine.check.Claim.values_loop1 iter self.x r b size scale1 leaves wide1
  let i5 ← 2#usize * b
  let i6 ← i5 - 2#usize
  let out := alloc.vec.Vec.with_capacity engine.ext.Ext i6
  let i7 ← 2#usize * b
  let i8 ← i7 - 2#usize
  let out1 ←
    engine.check.Claim.values_loop2 { start := 0#usize, «end» := i8 } leaves1
      wide2 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      27#usize (Array.Insts.ZeroizeZeroize 1#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) leaves1
  ok out1

/-- [pingo::engine::check::{pingo::engine::check::Claim}::fold]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.fold_loop.body
  (b : Std.Usize) (shown : Slice engine.ext.Ext)
  (far : alloc.vec.Vec engine.ext.Ext) (iter : core.ops.range.Range Std.Usize)
  (first : engine.ext.Ext) (z : engine.ext.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.ext.Ext ×
    engine.ext.Ext) (engine.ext.Ext × engine.ext.Ext))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, z))
  | some m =>
    let first1 ←
      if m < b
      then
        do
        let i ← m - 1#usize
        let e ← Slice.index_usize shown i
        engine.ext.Ext.plus first e
      else ok first
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.ext.Ext) far m
    let i ← m - 1#usize
    let e1 ← Slice.index_usize shown i
    let e2 ← engine.ext.Ext.times e e1
    let z1 ← engine.ext.Ext.plus z e2
    ok (cont (iter1, first1, z1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::fold]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.fold_loop
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (shown : Slice engine.ext.Ext) (far : alloc.vec.Vec engine.ext.Ext)
  (first : engine.ext.Ext) (z : engine.ext.Ext) :
  Result (engine.ext.Ext × engine.ext.Ext)
  := do
  loop
    (fun (iter1, first1, z1) => engine.check.Claim.fold_loop.body b shown far
      iter1 first1 z1)
    (iter, first, z)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::fold]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Claim.fold
  (self : engine.check.Claim) (b : Std.Usize) (size : Std.Usize)
  (shown : Slice engine.ext.Ext) (coin1 : engine.ext.Ext) :
  Result (core.result.Result engine.check.Claim Abort)
  := do
  let near ← engine.ext.basis b coin1
  let i ← 2#usize * b
  let i1 ← i - 1#usize
  let far ← engine.ext.basis i1 coin1
  let i2 ← 2#usize * b
  let i3 ← i2 - 1#usize
  let (first, z) ←
    engine.check.Claim.fold_loop { start := 1#usize, «end» := i3 } b shown far
      self.z engine.ext.Ext.ZERO
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice engine.ext.Ext)
      far 0#usize
  let e1 ← engine.ext.Ext.times e first
  let z1 ← engine.ext.Ext.plus z e1
  let _ ← engine.ext.Ext.Insts.ZeroizeZeroize.zeroize first
  let s := alloc.vec.Vec.deref near
  let r ← engine.check.at_coin self.x s size
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref near
    let r1 ← engine.check.Right.at_coin self.y s1 size
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok
        { x := val, y := (engine.check.Right.Wide val1), z := z1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        engine.check.Claim (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      engine.check.Claim (core.convert.FromSame Abort) residual

/-- [pingo::engine::check::{pingo::engine::check::Claim}::left]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Claim.left
  (self : engine.check.Claim) : Result engine.ext.Ext := do
  engine.check.Vector.first self.x

/-- [pingo::engine::check::{pingo::engine::check::Claim}::error]: loop body 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.check.Claim.error_loop.body
  (y : Array (Array Std.U32 32#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (right : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done right)
  | some c =>
    let a ← Array.index_usize y c
    let i ← Array.index_usize a 0#usize
    let a1 ← Array.update right c i
    ok (cont (iter1, a1))

/-- [pingo::engine::check::{pingo::engine::check::Claim}::error]: loop 0:
    Source: 'glaze/shared/src/engine/check.rs' -/
@[rust_loop]
def _root_.pingo.engine.check.Claim.error_loop
  (iter : core.ops.range.Range Std.Usize)
  (y : Array (Array Std.U32 32#usize) 8#usize) (right : Array Std.U32 8#usize)
  :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, right1) => engine.check.Claim.error_loop.body y iter1 right1)
    (iter, right)

/-- [pingo::engine::check::{pingo::engine::check::Claim}::error]:
    Source: 'glaze/shared/src/engine/check.rs' -/
def _root_.pingo.engine.check.Claim.error
  (self : engine.check.Claim) (x : engine.ext.Ext) (gamma : engine.ext.Ext) :
  Result engine.ext.Ext
  := do
  let y ← engine.check.Right.runs self.y 0#usize 1#usize
  let right := Array.repeat 8#usize 0#u32
  let right1 ←
    engine.check.Claim.error_loop { start := 0#usize, «end» := 8#usize } y
      right
  let e ← engine.check.Vector.first self.x
  let e1 ← engine.ext.Ext.plus e x
  let e2 ← engine.ext.Ext.times gamma e1
  let e3 ← engine.ext.Ext.times x right1
  let e4 ← engine.ext.Ext.plus e2 e3
  engine.ext.Ext.plus e4 self.z

end pingo
