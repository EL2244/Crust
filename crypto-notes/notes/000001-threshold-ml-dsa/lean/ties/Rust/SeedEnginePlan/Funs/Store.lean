-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.Program
import Rust.Std.Extra.SliceDefault
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::store::{seed_engine::store::Data}::words]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.words (self : store.Data) : Result (Slice Std.U64) := do
  match self with
  | store.Data.None => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.Words x => ok (alloc.vec.Vec.deref x)
  | store.Data.Residues _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.K _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.F _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.Wide _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.L _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.Six _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.P _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.Large _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64

/-- [seed_engine::store::{impl core::ops::drop::Drop for seed_engine::store::Data}::drop]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.Insts.CoreOpsDropDrop.drop
  (self : store.Data) : Result store.Data := do
  match self with
  | store.Data.None => ok store.Data.None
  | store.Data.Words x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) x
    ok (store.Data.Words x1)
  | store.Data.Residues x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) x
    ok (store.Data.Residues x1)
  | store.Data.K x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        k.K.Insts.ZeroizeDefaultIsZeroes) x
    ok (store.Data.K x1)
  | store.Data.F x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fq.F.Insts.ZeroizeDefaultIsZeroes) x
    ok (store.Data.F x1)
  | store.Data.Wide x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) x
    ok (store.Data.Wide x1)
  | store.Data.L x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        lam.Lam.Insts.ZeroizeDefaultIsZeroes) x
    ok (store.Data.L x1)
  | store.Data.Six x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        prime.Six.Insts.ZeroizeDefaultIsZeroes) x
    ok (store.Data.Six x1)
  | store.Data.P x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fp.P.Insts.ZeroizeDefaultIsZeroes) x
    ok (store.Data.P x1)
  | store.Data.Large x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        large.Six.Insts.ZeroizeDefaultIsZeroes) x
    ok (store.Data.Large x1)

/-- Trait implementation: [seed_engine::store::{impl core::ops::drop::Drop for seed_engine::store::Data}]
    Source: 'seed-engine/src/store.rs' -/
@[reducible]
def _root_.seed_engine.store.Data.Insts.CoreOpsDropDrop : core.ops.drop.Drop store.Data := {
  drop := store.Data.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::store::{impl zeroize::Zeroize for seed_engine::store::Data}::zeroize]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.Insts.ZeroizeZeroize.zeroize
  (self : store.Data) : Result store.Data := do
  ok store.Data.None

/-- Trait implementation: [seed_engine::store::{impl zeroize::Zeroize for seed_engine::store::Data}]
    Source: 'seed-engine/src/store.rs' -/
@[reducible]
def _root_.seed_engine.store.Data.Insts.ZeroizeZeroize : zeroize.Zeroize store.Data := {
  zeroize := store.Data.Insts.ZeroizeZeroize.zeroize
}

/-- [seed_engine::store::wipe]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.wipe
  (list : alloc.vec.Vec store.Data) : Result (alloc.vec.Vec store.Data) := do
  let list1 ← alloc.vec.Vec.clear Global list
  alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize store.Data.Insts.ZeroizeZeroize
    list1

/-- [seed_engine::store::over]: loop body 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop_body]
def _root_.seed_engine.store.over_loop.body
  (x : Slice Std.U32) (m : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (UScalar.cast .U64 m)
    let i4 ← lift (core.num.U64.wrapping_sub i2 i3)
    let i5 ← lift (~~~ i4)
    let out1 ← lift (out ||| i5)
    ok (cont (iter1, out1))

/-- [seed_engine::store::over]: loop 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop]
def _root_.seed_engine.store.over_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32) (m : Std.U32)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => store.over_loop.body x m iter1 out1)
    (iter, out)

/-- [seed_engine::store::over]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.over (x : Slice Std.U32) (m : Std.U32) : Result Std.U64 := do
  let i := Slice.len x
  store.over_loop { start := 0#usize, «end» := i } x m 0#u64

/-- [seed_engine::store::over_wide]: loop body 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop_body]
def _root_.seed_engine.store.over_wide_loop.body
  (x : Slice Std.U64) (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_sub i2 m)
    let i4 ← lift (~~~ i3)
    let i5 ← lift (i1 ||| i4)
    let out1 ← lift (out ||| i5)
    ok (cont (iter1, out1))

/-- [seed_engine::store::over_wide]: loop 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop]
def _root_.seed_engine.store.over_wide_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (m : Std.U64)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => store.over_wide_loop.body x m iter1 out1)
    (iter, out)

/-- [seed_engine::store::over_wide]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.over_wide (x : Slice Std.U64) (m : Std.U64) : Result Std.U64 := do
  let i := Slice.len x
  store.over_wide_loop { start := 0#usize, «end» := i } x m 0#u64

/-- [seed_engine::store::over_f]: loop body 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop_body]
def _root_.seed_engine.store.over_f_loop.body
  (x : Slice fq.F) (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize x i
    let s ← lift (Array.to_slice f)
    let i1 ← store.over s mldsa.ring.Q
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [seed_engine::store::over_f]: loop 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop]
def _root_.seed_engine.store.over_f_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fq.F) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => store.over_f_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::store::over_f]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.over_f (x : Slice fq.F) : Result Std.U64 := do
  let i := Slice.len x
  store.over_f_loop { start := 0#usize, «end» := i } x 0#u64

/-- [seed_engine::store::over_p]: loop body 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop_body]
def _root_.seed_engine.store.over_p_loop.body
  (x : Slice fp.P) (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Slice.index_usize x i
    let s ← lift (Array.to_slice p)
    let i1 ← store.over s fp.MOD
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [seed_engine::store::over_p]: loop 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop]
def _root_.seed_engine.store.over_p_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fp.P) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => store.over_p_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::store::over_p]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.over_p (x : Slice fp.P) : Result Std.U64 := do
  let i := Slice.len x
  store.over_p_loop { start := 0#usize, «end» := i } x 0#u64

/-- [seed_engine::store::{seed_engine::store::Data}::reduced]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.reduced
  (self : store.Data) (ring : program.Ring) : Result store.Data := do
  let out ←
    match self with
    | store.Data.None => ok 0#u64
    | store.Data.Words _ => ok 0#u64
    | store.Data.Residues x =>
      do
      let s := alloc.vec.Vec.deref x
      let b ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Short
      let i ← if b
              then ok fp.MOD
              else ok mldsa.ring.Q
      store.over s i
    | store.Data.K _ => ok 0#u64
    | store.Data.F x => let s := alloc.vec.Vec.deref x
                        store.over_f s
    | store.Data.Wide x =>
      do
      let s := alloc.vec.Vec.deref x
      let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.P
      let i ← if b
              then prime.P
              else large.P
      store.over_wide s i
    | store.Data.L _ => ok 0#u64
    | store.Data.Six _ => ok 0#u64
    | store.Data.P x => let s := alloc.vec.Vec.deref x
                        store.over_p s
    | store.Data.Large _ => ok 0#u64
  let i ← out >>> 63#i32
  let i1 ← ct.open core.marker.CopyU64 i
  massert (i1 = 0#u64)
  ok self

/-- [seed_engine::store::{seed_engine::store::Data}::decode]: loop body 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop_body]
def _root_.seed_engine.store.Data.decode_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← i + 1#usize
    let i3 ← 32#usize * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let k1 ← k.K.decode s
    let out1 ← alloc.vec.Vec.push out k1
    ok (cont (iter1, out1))

/-- [seed_engine::store::{seed_engine::store::Data}::decode]: loop 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop]
def _root_.seed_engine.store.Data.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => store.Data.decode_loop0.body b iter1 out1)
    (iter, out)

/-- [seed_engine::store::{seed_engine::store::Data}::decode]: loop body 1:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop_body]
def _root_.seed_engine.store.Data.decode_loop1.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (core.result.Result store.Data Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (store.Data.F out)))
  | some i =>
    let i1 ← 32#usize * i
    let i2 ← i + 1#usize
    let i3 ← 32#usize * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let r ← wire.take_f s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [seed_engine::store::{seed_engine::store::Data}::decode]: loop 1:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop]
def _root_.seed_engine.store.Data.decode_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec fq.F) :
  Result (core.result.Result store.Data Abort)
  := do
  loop
    (fun (iter1, out1) => store.Data.decode_loop1.body b iter1 out1)
    (iter, out)

/-- [seed_engine::store::{seed_engine::store::Data}::decode]: loop body 2:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop_body]
def _root_.seed_engine.store.Data.decode_loop2.body
  (all : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (l, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut l)
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        all { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let a := to_slice_mut_back s2
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [seed_engine::store::{seed_engine::store::Data}::decode]: loop 2:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop]
def _root_.seed_engine.store.Data.decode_loop2
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, out1) => store.Data.decode_loop2.body all iter1 out1)
    (iter, out)

/-- [seed_engine::store::{seed_engine::store::Data}::decode]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.decode
  (ring : program.Ring) (count : Std.Usize) (b : Slice Std.U8) :
  Result (core.result.Result store.Data Abort)
  := do
  let i := Slice.len b
  let i1 ← program.Ring.bytes ring count
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    match ring with
    | program.Ring.Bit =>
      let r ← wire.take_bits b count
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (store.Data.Words val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Residue =>
      let r ← wire.take_residues b count
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (store.Data.Residues val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.K =>
      let out := alloc.vec.Vec.with_capacity k.K count
      let out1 ←
        store.Data.decode_loop0 { start := 0#usize, «end» := count } b out
      ok (core.result.Result.Ok (store.Data.K out1))
    | program.Ring.F =>
      let out := alloc.vec.Vec.with_capacity fq.F count
      store.Data.decode_loop1 { start := 0#usize, «end» := count } b out
    | program.Ring.Z n =>
      let r ← wire.take_wide b count n
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (store.Data.Wide val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.L n =>
      let i2 ← 256#usize * count
      let r ← wire.take_wide b i2 n
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let out ←
          alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
        let out1 ←
          store.Data.decode_loop2 { start := 0#usize, «end» := count } val out
        ok (core.result.Result.Ok (store.Data.L out1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.P =>
      let r ← prime.take b count
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (store.Data.Wide val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Six =>
      let r ← prime.take_ring b true count
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val
        let v ← prime.elements s
        ok (core.result.Result.Ok (store.Data.Six v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Short =>
      let r ← fp.take b count
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (store.Data.Residues val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.P26 =>
      let i2 ← fp.DEGREE * count
      let r ← fp.take b i2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val
        let v ← fp.elements s
        ok (core.result.Result.Ok (store.Data.P v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Large =>
      let r ← large.take b count
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (store.Data.Wide val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
    | program.Ring.Large6 =>
      let i2 ← 6#usize * count
      let r ← large.take b i2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val
        let v ← large.elements s
        ok (core.result.Result.Ok (store.Data.Large v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual

/-- [seed_engine::store::{seed_engine::store::Data}::is_some]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.is_some (self : store.Data) : Result Bool := do
  let b : Bool ←
    match self with
    | store.Data.None => ok true
    | store.Data.Words _ => ok false
    | store.Data.Residues _ => ok false
    | store.Data.K _ => ok false
    | store.Data.F _ => ok false
    | store.Data.Wide _ => ok false
    | store.Data.L _ => ok false
    | store.Data.Six _ => ok false
    | store.Data.P _ => ok false
    | store.Data.Large _ => ok false
  ok (¬ b)

/-- [seed_engine::store::{seed_engine::store::Data}::residues]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.residues (self : store.Data) : Result (Slice Std.U32) := do
  match self with
  | store.Data.None => Shared0Slice.Insts.CoreDefaultDefault.default Std.U32
  | store.Data.Words _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U32
  | store.Data.Residues x => ok (alloc.vec.Vec.deref x)
  | store.Data.K _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U32
  | store.Data.F _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U32
  | store.Data.Wide _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U32
  | store.Data.L _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U32
  | store.Data.Six _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U32
  | store.Data.P _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U32
  | store.Data.Large _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U32

/-- [seed_engine::store::{seed_engine::store::Data}::k]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.k (self : store.Data) : Result (Slice k.K) := do
  match self with
  | store.Data.None => Shared0Slice.Insts.CoreDefaultDefault.default k.K
  | store.Data.Words _ => Shared0Slice.Insts.CoreDefaultDefault.default k.K
  | store.Data.Residues _ => Shared0Slice.Insts.CoreDefaultDefault.default k.K
  | store.Data.K x => ok (alloc.vec.Vec.deref x)
  | store.Data.F _ => Shared0Slice.Insts.CoreDefaultDefault.default k.K
  | store.Data.Wide _ => Shared0Slice.Insts.CoreDefaultDefault.default k.K
  | store.Data.L _ => Shared0Slice.Insts.CoreDefaultDefault.default k.K
  | store.Data.Six _ => Shared0Slice.Insts.CoreDefaultDefault.default k.K
  | store.Data.P _ => Shared0Slice.Insts.CoreDefaultDefault.default k.K
  | store.Data.Large _ => Shared0Slice.Insts.CoreDefaultDefault.default k.K

/-- [seed_engine::store::{seed_engine::store::Data}::wide]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.wide (self : store.Data) : Result (Slice Std.U64) := do
  match self with
  | store.Data.None => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.Words _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.Residues _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.K _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.F _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.Wide x => ok (alloc.vec.Vec.deref x)
  | store.Data.L _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.Six _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.P _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | store.Data.Large _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64

/-- [seed_engine::store::{seed_engine::store::Data}::l]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.l (self : store.Data) : Result (Slice lam.Lam) := do
  match self with
  | store.Data.None => Shared0Slice.Insts.CoreDefaultDefault.default lam.Lam
  | store.Data.Words _ => Shared0Slice.Insts.CoreDefaultDefault.default lam.Lam
  | store.Data.Residues _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default lam.Lam
  | store.Data.K _ => Shared0Slice.Insts.CoreDefaultDefault.default lam.Lam
  | store.Data.F _ => Shared0Slice.Insts.CoreDefaultDefault.default lam.Lam
  | store.Data.Wide _ => Shared0Slice.Insts.CoreDefaultDefault.default lam.Lam
  | store.Data.L x => ok (alloc.vec.Vec.deref x)
  | store.Data.Six _ => Shared0Slice.Insts.CoreDefaultDefault.default lam.Lam
  | store.Data.P _ => Shared0Slice.Insts.CoreDefaultDefault.default lam.Lam
  | store.Data.Large _ => Shared0Slice.Insts.CoreDefaultDefault.default lam.Lam

/-- [seed_engine::store::{seed_engine::store::Data}::p]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.p (self : store.Data) : Result (Slice fp.P) := do
  match self with
  | store.Data.None => Shared0Slice.Insts.CoreDefaultDefault.default fp.P
  | store.Data.Words _ => Shared0Slice.Insts.CoreDefaultDefault.default fp.P
  | store.Data.Residues _ => Shared0Slice.Insts.CoreDefaultDefault.default fp.P
  | store.Data.K _ => Shared0Slice.Insts.CoreDefaultDefault.default fp.P
  | store.Data.F _ => Shared0Slice.Insts.CoreDefaultDefault.default fp.P
  | store.Data.Wide _ => Shared0Slice.Insts.CoreDefaultDefault.default fp.P
  | store.Data.L _ => Shared0Slice.Insts.CoreDefaultDefault.default fp.P
  | store.Data.Six _ => Shared0Slice.Insts.CoreDefaultDefault.default fp.P
  | store.Data.P x => ok (alloc.vec.Vec.deref x)
  | store.Data.Large _ => Shared0Slice.Insts.CoreDefaultDefault.default fp.P

/-- [seed_engine::store::{seed_engine::store::Data}::large]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.large (self : store.Data) : Result (Slice large.Six) := do
  match self with
  | store.Data.None => Shared0Slice.Insts.CoreDefaultDefault.default large.Six
  | store.Data.Words _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default large.Six
  | store.Data.Residues _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default large.Six
  | store.Data.K _ => Shared0Slice.Insts.CoreDefaultDefault.default large.Six
  | store.Data.F _ => Shared0Slice.Insts.CoreDefaultDefault.default large.Six
  | store.Data.Wide _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default large.Six
  | store.Data.L _ => Shared0Slice.Insts.CoreDefaultDefault.default large.Six
  | store.Data.Six _ => Shared0Slice.Insts.CoreDefaultDefault.default large.Six
  | store.Data.P _ => Shared0Slice.Insts.CoreDefaultDefault.default large.Six
  | store.Data.Large x => ok (alloc.vec.Vec.deref x)

/-- [seed_engine::store::{seed_engine::store::Data}::six]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.six (self : store.Data) : Result (Slice prime.Six) := do
  match self with
  | store.Data.None => Shared0Slice.Insts.CoreDefaultDefault.default prime.Six
  | store.Data.Words _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default prime.Six
  | store.Data.Residues _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default prime.Six
  | store.Data.K _ => Shared0Slice.Insts.CoreDefaultDefault.default prime.Six
  | store.Data.F _ => Shared0Slice.Insts.CoreDefaultDefault.default prime.Six
  | store.Data.Wide _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default prime.Six
  | store.Data.L _ => Shared0Slice.Insts.CoreDefaultDefault.default prime.Six
  | store.Data.Six x => ok (alloc.vec.Vec.deref x)
  | store.Data.P _ => Shared0Slice.Insts.CoreDefaultDefault.default prime.Six
  | store.Data.Large _ =>
    Shared0Slice.Insts.CoreDefaultDefault.default prime.Six

/-- [seed_engine::store::{seed_engine::store::Data}::f]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Data.f (self : store.Data) : Result (Slice fq.F) := do
  match self with
  | store.Data.None => Shared0Slice.Insts.CoreDefaultDefault.default fq.F
  | store.Data.Words _ => Shared0Slice.Insts.CoreDefaultDefault.default fq.F
  | store.Data.Residues _ => Shared0Slice.Insts.CoreDefaultDefault.default fq.F
  | store.Data.K _ => Shared0Slice.Insts.CoreDefaultDefault.default fq.F
  | store.Data.F x => ok (alloc.vec.Vec.deref x)
  | store.Data.Wide _ => Shared0Slice.Insts.CoreDefaultDefault.default fq.F
  | store.Data.L _ => Shared0Slice.Insts.CoreDefaultDefault.default fq.F
  | store.Data.Six _ => Shared0Slice.Insts.CoreDefaultDefault.default fq.F
  | store.Data.P _ => Shared0Slice.Insts.CoreDefaultDefault.default fq.F
  | store.Data.Large _ => Shared0Slice.Insts.CoreDefaultDefault.default fq.F

/-- [seed_engine::store::{impl core::ops::drop::Drop for seed_engine::store::Store}::drop]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Store.Insts.CoreOpsDropDrop.drop
  (self : store.Store) : Result store.Store := do
  let v ← store.wipe self.points
  let v1 ← store.wipe self.values
  let v2 ← store.wipe self.publics
  let v3 ← store.wipe self.handed
  ok { self with points := v, values := v1, publics := v2, handed := v3 }

/-- Trait implementation: [seed_engine::store::{impl core::ops::drop::Drop for seed_engine::store::Store}]
    Source: 'seed-engine/src/store.rs' -/
@[reducible]
def _root_.seed_engine.store.Store.Insts.CoreOpsDropDrop : core.ops.drop.Drop store.Store := {
  drop := store.Store.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::store::{seed_engine::store::Store}::point]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Store.point
  (self : store.Store) (w : program.Wire) : Result store.Data := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
    self.points w

/-- [seed_engine::store::{seed_engine::store::Store}::value]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Store.value
  (self : store.Store) (w : program.Wire) : Result store.Data := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
    self.values w

/-- [seed_engine::store::{seed_engine::store::Store}::star]: loop body 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop_body]
def _root_.seed_engine.store.Store.star_loop.body
  (v : alloc.vec.Vec ((program.Wire × program.Wire) × store.Data))
  (wires : (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (p, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((program.Wire
        × program.Wire) × store.Data)) v i
    let b ←
      Pair.Insts.CoreCmpPartialEqPair.eq
        program.Wire.Insts.CoreCmpPartialEqWire
        program.Wire.Insts.CoreCmpPartialEqWire p wires
    if b
    then
      let (_, d) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ((program.Wire × program.Wire) × store.Data)) v i
      let out1 ← store.Data.wide d
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::store::{seed_engine::store::Store}::star]: loop 0:
    Source: 'seed-engine/src/store.rs' -/
@[rust_loop]
def _root_.seed_engine.store.Store.star_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((program.Wire × program.Wire) × store.Data))
  (wires : (program.Wire × program.Wire)) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => store.Store.star_loop.body v wires iter1 out1)
    (iter, out)

/-- [seed_engine::store::{seed_engine::store::Store}::star]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Store.star
  (self : store.Store) (wires : (program.Wire × program.Wire)) :
  Result (Slice Std.U64)
  := do
  let out ← Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  let i := alloc.vec.Vec.len self.stars
  store.Store.star_loop { start := 0#usize, «end» := i } self.stars wires out

/-- [seed_engine::store::{seed_engine::store::Store}::public]:
    Source: 'seed-engine/src/store.rs' -/
def _root_.seed_engine.store.Store.public
  (self : store.Store) (p : program.Public) : Result store.Data := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
    self.publics p

end seed_engine
