-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Commit
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.OptionMore
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::audit::{frazil_robust::audit::Opening}::put]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.Opening.put_loop.body
  (v : alloc.vec.Vec seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) v i
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [frazil_robust::audit::{frazil_robust::audit::Opening}::put]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.Opening.put_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => audit.Opening.put_loop.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::audit::{frazil_robust::audit::Opening}::put]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Opening.put
  (self : audit.Opening) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self.salt)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i := alloc.vec.Vec.len self.keys
  let out2 ←
    audit.Opening.put_loop { start := 0#usize, «end» := i } self.keys out1
  let v ← Array.index_usize self.centres 0#usize
  let s1 := alloc.vec.Vec.deref v
  let out3 ← seed_engine.wire.put_wide out2 s1 17#usize
  let v1 ← Array.index_usize self.centres 1#usize
  let s2 := alloc.vec.Vec.deref v1
  let out4 ← seed_engine.wire.put_wide out3 s2 16#usize
  let s3 := alloc.vec.Vec.deref self.mask
  seed_engine.wire.put_values out4 s3 23#usize

/-- [frazil_robust::audit::set_bytes]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.set_bytes (count : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil count 8#usize

/-- [frazil_robust::audit::has]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.has_loop.body
  (set : Slice Std.Usize) (attempt : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize set i
    ok (cont (iter1, out || (i1 = attempt)))

/-- [frazil_robust::audit::has]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.has_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (attempt : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => audit.has_loop.body set attempt iter1 out1)
    (iter, out)

/-- [frazil_robust::audit::has]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.has (set : Slice Std.Usize) (attempt : Std.Usize) : Result Bool := do
  let i := Slice.len set
  audit.has_loop { start := 0#usize, «end» := i } set attempt false

/-- [frazil_robust::audit::{frazil_robust::audit::Opening}::bytes]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Opening.bytes
  (p : frazil.profile.Profile) («at» : commit.At) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← Array.index_usize p.panels 1#usize
  let i1 ← 1#usize + i
  let i2 ← 32#usize * i1
  let i3 ← commit.At.places «at» 0#usize j
  let i4 ← seed_engine.wire.bytes i3 17#usize
  let i5 ← i2 + i4
  let i6 ← Array.index_usize frazil.profile.PLACES 1#usize
  let i7 ← seed_engine.wire.bytes i6 16#usize
  let i8 ← i5 + i7
  i8 + 3680#usize

/-- [frazil_robust::audit::MOST]
    Source: 'frazil-robust/src/audit.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.audit.MOST : Std.Usize := 8#usize

/-- [frazil_robust::audit::take_set]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.take_set_loop.body
  (bits : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 64#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) bits
        i1
    let i3 ← i % 64#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u64)
    if i5 = 1#u64
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil_robust::audit::take_set]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.take_set_loop
  (iter : core.ops.range.Range Std.Usize) (bits : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => audit.take_set_loop.body bits iter1 out1)
    (iter, out)

/-- [frazil_robust::audit::take_set]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.take_set
  (count : Std.Usize) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) seed_engine.Abort)
  := do
  let r ← seed_engine.wire.take_bits b count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out ←
      audit.take_set_loop { start := 0#usize, «end» := count } val
        (alloc.vec.Vec.new Std.Usize)
    let i := alloc.vec.Vec.len out
    if i <= audit.MOST
    then ok (core.result.Result.Ok out)
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.Usize) (core.convert.FromSame seed_engine.Abort)
      residual

/-- [frazil_robust::audit::{frazil_robust::audit::Sums}::put]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.Sums.put_loop.body
  (iter : core.ops.range.Range Std.Usize) (half : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done half)
  | some i =>
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        half i
    let i2 ← i1 >>> 1#i32
    let half1 := index_mut_back i2
    ok (cont (iter1, half1))

/-- [frazil_robust::audit::{frazil_robust::audit::Sums}::put]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.Sums.put_loop
  (iter : core.ops.range.Range Std.Usize) (half : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, half1) => audit.Sums.put_loop.body iter1 half1)
    (iter, half)

/-- [frazil_robust::audit::{frazil_robust::audit::Sums}::put]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Sums.put
  (self : audit.Sums) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ← Array.index_usize self.x 1#usize
  let half ← alloc.vec.CloneVec.clone core.clone.CloneU64 v
  let i := alloc.vec.Vec.len half
  let half1 ← audit.Sums.put_loop { start := 0#usize, «end» := i } half
  let v1 ← Array.index_usize self.x 0#usize
  let s := alloc.vec.Vec.deref v1
  let out1 ← seed_engine.wire.put_wide out s 17#usize
  let s1 := alloc.vec.Vec.deref half1
  let out2 ← seed_engine.wire.put_wide out1 s1 16#usize
  let out3 ← seed_engine.wire.put_f out2 self.mu
  seed_engine.k.K.encode self.keys out3

/-- [frazil_robust::audit::SUMS]
    Source: 'frazil-robust/src/audit.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.audit.SUMS : Std.Usize := 64#usize

/-- [frazil_robust::audit::{frazil_robust::audit::Sums}::bytes]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Sums.bytes (p : frazil.profile.Profile) : Result Std.Usize := do
  let s ← frazil.profile.Profile.small p
  let i ← s.m * audit.SUMS
  let i1 ← seed_engine.wire.bytes i 17#usize
  let s1 ← frazil.profile.Profile.small p
  let i2 ← s1.m * audit.SUMS
  let i3 ← seed_engine.wire.bytes i2 16#usize
  let i4 ← i1 + i3
  i4 + 64#usize

/-- [frazil_robust::audit::{impl core::ops::drop::Drop for frazil_robust::audit::Sums}::drop]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Sums.Insts.CoreOpsDropDrop.drop
  (self : audit.Sums) : Result audit.Sums := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self.x
  let a1 := self.mu
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) a1
  let k ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes self.keys
  ok { x := a, mu := a2, keys := k }

/-- [frazil_robust::audit::dot]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.dot_loop.body
  (w : Slice Std.U32) (x : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize w i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (core.num.U32.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.U32.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [frazil_robust::audit::dot]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.dot_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U32)
  (x : Slice Std.U64) (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => audit.dot_loop.body w x iter1 sum1)
    (iter, sum)

/-- [frazil_robust::audit::dot]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.dot (w : Slice Std.U32) (x : Slice Std.U64) : Result Std.U32 := do
  let i := Slice.len w
  audit.dot_loop { start := 0#usize, «end» := i } w x 0#u32

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::on]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.Weights.on_loop.body
  (self : audit.Weights) (part : Std.Usize) (x : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let v ← Array.index_usize self.x part
    let i ← Array.index_usize frazil.profile.PLACES part
    let i1 ← i * t
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i1 }
    let i2 ← Array.index_usize frazil.profile.PLACES part
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s
        { «end» := i2 }
    let i3 ← audit.dot s1 x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out t
    let i4 ← lift (UScalar.cast .U64 i3)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::on]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.Weights.on_loop
  (iter : core.ops.range.Range Std.Usize) (self : audit.Weights)
  (part : Std.Usize) (x : Slice Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => audit.Weights.on_loop.body self part x iter1 out1)
    (iter, out)

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::on]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Weights.on
  (self : audit.Weights) (part : Std.Usize) (x : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 audit.SUMS
  audit.Weights.on_loop { start := 0#usize, «end» := audit.SUMS } self part x
    out

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::plane]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.Weights.plane_loop.body
  (row : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) row t
    let i1 ← seed_engine.gr.mask 17#usize
    let i2 ← lift (i &&& i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::plane]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.Weights.plane_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (row : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => audit.Weights.plane_loop.body row iter1 out1)
    (iter, out)

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::plane]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Weights.plane
  (self : audit.Weights) (part : Std.Usize) (x : Slice Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let row ← audit.Weights.on self part x
  let out1 ←
    audit.Weights.plane_loop { start := 0#usize, «end» := audit.SUMS } out row
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) row
  ok out1

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::planes]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.Weights.planes_loop.body
  (self : audit.Weights) (part : Std.Usize) (x : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← frazil.profile.BOTH * c
    let i1 ← Array.index_usize frazil.profile.PLACES 0#usize
    let i2 ← i1 * part
    let i3 ← i + i2
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i3 }
    let out1 ← audit.Weights.plane self part s out
    ok (cont (iter1, out1))

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::planes]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.Weights.planes_loop
  (iter : core.ops.range.Range Std.Usize) (self : audit.Weights)
  (part : Std.Usize) (x : Slice Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => audit.Weights.planes_loop.body self part x iter1
      out1)
    (iter, out)

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::planes]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Weights.planes
  (self : audit.Weights) (part : Std.Usize) (x : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← 8#usize * audit.SUMS
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len x
  let i2 ← i1 / frazil.profile.BOTH
  audit.Weights.planes_loop { start := 0#usize, «end» := i2 } self part x out

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::on_keys]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Weights.on_keys
  (self : audit.Weights) (keys : Slice seed_engine.k.K) :
  Result seed_engine.k.K
  := do
  let s := alloc.vec.Vec.deref self.keys
  seed_engine.k.K.dot s keys

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::on_mu]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.Weights.on_mu_loop0.body
  (mask : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F)) (alloc.vec.Vec seed_engine.fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← Slice.index_usize mask i
    let i2 ← i / seed_engine.fq.DEGREE
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.fq.F) all i2
    let i3 ← i % seed_engine.fq.DEGREE
    let a ← Array.update f i3 i1
    let v := index_mut_back a
    ok (cont (iter1, v))

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::on_mu]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.Weights.on_mu_loop0
  (iter : core.ops.range.Range Std.Usize) (mask : Slice Std.U32)
  (all : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, all1) => audit.Weights.on_mu_loop0.body mask iter1 all1)
    (iter, all)

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::on_mu]: loop body 1:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.Weights.on_mu_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F)) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some i =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.fq.F) all i
    let a ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) f
    let all1 := index_mut_back a
    ok (cont (iter1, all1))

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::on_mu]: loop 1:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.Weights.on_mu_loop1
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec seed_engine.fq.F) :
  Result Unit
  := do
  loop
    (fun (iter1, all1) => audit.Weights.on_mu_loop1.body iter1 all1)
    (iter, all)

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::on_mu]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Weights.on_mu
  (self : audit.Weights) (mask : Slice Std.U32) : Result seed_engine.fq.F := do
  let i := alloc.vec.Vec.len self.mu
  let all ←
    alloc.vec.from_elem seed_engine.fq.F.Insts.CoreCloneClone
      seed_engine.fq.F.ZERO i
  let i1 := Slice.len mask
  let all1 ←
    audit.Weights.on_mu_loop0 { start := 0#usize, «end» := i1 } mask all
  let s := alloc.vec.Vec.deref self.mu
  let s1 := alloc.vec.Vec.deref all1
  let out ← seed_engine.fq.F.dot s s1
  let i2 := alloc.vec.Vec.len all1
  audit.Weights.on_mu_loop1 { start := 0#usize, «end» := i2 } all1
  ok out

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::sums]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Weights.sums
  (self : audit.Weights) (x : Slice Std.U64) (mask : Slice Std.U32)
  (keys : Slice seed_engine.k.K) :
  Result audit.Sums
  := do
  let mu ← audit.Weights.on_mu self mask
  let keys1 ← audit.Weights.on_keys self keys
  let v ← audit.Weights.planes self 0#usize x
  let v1 ← audit.Weights.planes self 1#usize x
  ok { x := (Array.make 2#usize [ v, v1 ]), mu, keys := keys1 }

/-- [frazil_robust::audit::rows]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.rows
  (s : mldsa.keccak.Stream) (p : frazil.profile.Profile) (part : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × mldsa.keccak.Stream)
  := do
  let i ← Array.index_usize frazil.profile.PLACES part
  let i1 ← audit.SUMS * i
  let i2 ← frazil.profile.Profile.ring p part
  let i3 ← seed_engine.wire.bytes i1 i2
  let bytes ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bytes)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let bytes1 := deref_mut_back s3
  let s4 := alloc.vec.Vec.deref bytes1
  let i4 ← Array.index_usize frazil.profile.PLACES part
  let i5 ← audit.SUMS * i4
  let i6 ← frazil.profile.Profile.ring p part
  let r ← seed_engine.wire.take_values s4 i5 i6
  let v ←
    core.result.Result.unwrap_or_default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) r
  ok (v, s2)

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::new]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.Weights.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (mu : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec seed_engine.fq.F)) (mldsa.keccak.Stream × (alloc.vec.Vec
    seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, mu))
  | some _ =>
    let (f, s1) ← seed_engine.fq.F.draw s
    let mu1 ← alloc.vec.Vec.push mu f
    ok (cont (iter1, s1, mu1))

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::new]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.Weights.new_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (mu : alloc.vec.Vec seed_engine.fq.F) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec seed_engine.fq.F))
  := do
  loop
    (fun (iter1, s1, mu1) => audit.Weights.new_loop0.body iter1 s1 mu1)
    (iter, s, mu)

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::new]: loop body 1:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.Weights.new_loop1.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (keys : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some _ =>
    let (k, s1) ← seed_engine.k.K.draw s
    let keys1 ← alloc.vec.Vec.push keys k
    ok (cont (iter1, s1, keys1))

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::new]: loop 1:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.Weights.new_loop1
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (keys : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, s1, keys1) => audit.Weights.new_loop1.body iter1 s1 keys1)
    (iter, s, keys)

/-- [frazil_robust::audit::{frazil_robust::audit::Weights}::new]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Weights.new
  (p : frazil.profile.Profile) (last : Array Std.U8 64#usize)
  (attempt : Std.Usize) (late : Slice Std.U8) :
  Result audit.Weights
  := do
  let i ← lift (UScalar.cast .U16 attempt)
  let index ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
  let s1 ← lift (Array.to_slice last)
  let s2 ← lift (Array.to_slice index)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, late ]))
  let s4 ← seed_engine.hash.oracle (Rust.toStr "frazil-robust/sums") s3
  let (first, s5) ← audit.rows s4 p 0#usize
  let (v, s6) ← audit.rows s5 p 1#usize
  let i1 ← Array.index_usize frazil.profile.PLACES 0#usize
  let i2 ← core.num.Usize.div_ceil i1 seed_engine.fq.DEGREE
  let (s7, mu) ←
    audit.Weights.new_loop0 { start := 0#usize, «end» := i2 } s6
      (alloc.vec.Vec.new seed_engine.fq.F)
  let i3 ← Array.index_usize p.panels 1#usize
  let i4 ← Array.index_usize p.panels 1#usize
  let i5 ← i4 + 1#usize
  let i6 ← i3 * i5
  let i7 ← i6 / 2#usize
  let keys ←
    audit.Weights.new_loop1 { start := 0#usize, «end» := i7 } s7
      (alloc.vec.Vec.new seed_engine.k.K)
  ok { x := (Array.make 2#usize [ first, v ]), mu, keys }

/-- [frazil_robust::audit::put_set]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.put_set_loop.body
  (set : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize set i
    let i2 ← i1 % 8#usize
    let i3 ← 1#u8 <<< i2
    let i4 ← Slice.index_usize set i
    let i5 ← i4 / 8#usize
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i5
    let i7 ← lift (i6 ||| i3)
    let out1 := index_mut_back i7
    ok (cont (iter1, out1))

/-- [frazil_robust::audit::put_set]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.put_set_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => audit.put_set_loop.body set iter1 out1)
    (iter, out)

/-- [frazil_robust::audit::put_set]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.put_set
  (count : Std.Usize) (set : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← audit.set_bytes count
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 := Slice.len set
  audit.put_set_loop { start := 0#usize, «end» := i1 } set out

/-- [frazil_robust::audit::elements]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.elements_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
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
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let k ← seed_engine.k.K.decode s
    let out1 ← alloc.vec.Vec.push out k
    ok (cont (iter1, out1))

/-- [frazil_robust::audit::elements]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.elements_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => audit.elements_loop.body b iter1 out1)
    (iter, out)

/-- [frazil_robust::audit::elements]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.elements
  (b : Slice Std.U8) : Result (alloc.vec.Vec seed_engine.k.K) := do
  let i := Slice.len b
  let i1 ← i / 32#usize
  let out := alloc.vec.Vec.with_capacity seed_engine.k.K i1
  let i2 := Slice.len b
  let i3 ← i2 / 32#usize
  audit.elements_loop { start := 0#usize, «end» := i3 } b out

/-- [frazil_robust::audit::{frazil_robust::audit::Opening}::take]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Opening.take
  (p : frazil.profile.Profile) («at» : commit.At) (j : Std.Usize)
  (b : Slice Std.U8) :
  Result (core.result.Result audit.Opening seed_engine.Abort)
  := do
  let salt := Array.repeat 32#usize 0#u8
  let count ← commit.At.places «at» 0#usize j
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut salt)
  let (r, r1) ← letter.Reader.take 0#usize b 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val
    let i ← Array.index_usize p.panels 1#usize
    let i1 ← 32#usize * i
    let (r2, r3) ← letter.Reader.take r1 b i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let keys ← audit.elements val1
      let i2 ← seed_engine.wire.bytes count 17#usize
      let (r4, r5) ← letter.Reader.take r3 b i2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r6 ← seed_engine.wire.take_wide val2 count 17#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i3 ← Array.index_usize frazil.profile.PLACES 1#usize
          let i4 ← seed_engine.wire.bytes i3 16#usize
          let (r7, r8) ← letter.Reader.take r5 b i4
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r7
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i5 ← Array.index_usize frazil.profile.PLACES 1#usize
            let r9 ← seed_engine.wire.take_wide val4 i5 16#usize
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r9
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let s2 ← letter.Reader.rest r8 b
              let i6 ← Array.index_usize frazil.profile.PLACES 0#usize
              let r10 ← seed_engine.wire.take_residues s2 i6
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let salt1 := to_slice_mut_back s1
                ok (core.result.Result.Ok
                  {
                    salt := salt1,
                    keys,
                    centres := (Array.make 2#usize [ val3, val5 ]),
                    mask := val6
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  audit.Opening (core.convert.FromSame seed_engine.Abort)
                  residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                audit.Opening (core.convert.FromSame seed_engine.Abort)
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              audit.Opening (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            audit.Opening (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          audit.Opening (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        audit.Opening (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      audit.Opening (core.convert.FromSame seed_engine.Abort) residual

/-- Trait implementation: [frazil_robust::audit::{impl core::ops::drop::Drop for frazil_robust::audit::Sums}]
    Source: 'frazil-robust/src/audit.rs' -/
@[reducible]
def _root_.frazil_robust.audit.Sums.Insts.CoreOpsDropDrop : core.ops.drop.Drop audit.Sums := {
  drop := audit.Sums.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_robust::audit::double]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.double_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← i1 <<< 1#i32
    let s ← Slice.update x i i2
    ok (cont (iter1, s))

/-- [frazil_robust::audit::double]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.double_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => audit.double_loop.body iter1 x1)
    (iter, x)

/-- [frazil_robust::audit::double]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.double (x : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  audit.double_loop { start := 0#usize, «end» := i } x

/-- [frazil_robust::audit::{frazil_robust::audit::Sums}::take]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.Sums.take
  (p : frazil.profile.Profile) (b : Slice Std.U8) :
  Result (core.result.Result audit.Sums seed_engine.Abort)
  := do
  let s ← frazil.profile.Profile.small p
  let count ← s.m * audit.SUMS
  let i ← seed_engine.wire.bytes count 17#usize
  let (r, r1) ← letter.Reader.take 0#usize b i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r2 ← seed_engine.wire.take_wide val count 17#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 ← seed_engine.wire.bytes count 16#usize
      let (r3, r4) ← letter.Reader.take r1 b i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r5 ← seed_engine.wire.take_wide val2 count 16#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val3)
          let s2 ← audit.double s1
          let (r6, r7) ← letter.Reader.take r4 b 32#usize
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let r8 ← seed_engine.wire.take_f val4
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let (r9, r10) ← letter.Reader.take r7 b 32#usize
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r9
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let keys ← seed_engine.k.K.decode val6
                let val7 := deref_mut_back s2
                let r11 ← letter.Reader.end r10 b
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r11
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  ok (core.result.Result.Ok
                    {
                      x := (Array.make 2#usize [ val1, val7 ]),
                      mu := val5,
                      keys
                    })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    audit.Sums (core.convert.FromSame seed_engine.Abort)
                    residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  audit.Sums (core.convert.FromSame seed_engine.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                audit.Sums (core.convert.FromSame seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              audit.Sums (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            audit.Sums (core.convert.FromSame seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          audit.Sums (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        audit.Sums (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      audit.Sums (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::audit::fitted]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.fitted_loop.body
  (sums : Slice audit.Sums) (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec seed_engine.store.Data)
  (second : alloc.vec.Vec seed_engine.store.Data)
  (mu : alloc.vec.Vec seed_engine.store.Data)
  (keys : alloc.vec.Vec seed_engine.store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.store.Data) × (alloc.vec.Vec seed_engine.store.Data) ×
    (alloc.vec.Vec seed_engine.store.Data) × (alloc.vec.Vec
    seed_engine.store.Data)) ((alloc.vec.Vec seed_engine.store.Data) ×
    (alloc.vec.Vec seed_engine.store.Data) × (alloc.vec.Vec
    seed_engine.store.Data) × (alloc.vec.Vec seed_engine.store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, second, mu, keys))
  | some j =>
    let s ← Slice.index_usize sums j
    let v ← Array.index_usize s.x 0#usize
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v
    let first1 ← alloc.vec.Vec.push first (seed_engine.store.Data.Wide v1)
    let s1 ← Slice.index_usize sums j
    let v2 ← Array.index_usize s1.x 1#usize
    let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v2
    let second1 ← alloc.vec.Vec.push second (seed_engine.store.Data.Wide v3)
    let s2 ← Slice.index_usize sums j
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s2.mu ] : Array
        seed_engine.fq.F 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let mu1 ← alloc.vec.Vec.push mu (seed_engine.store.Data.F ret)
    let s3 ← Slice.index_usize sums j
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s3.keys ] : Array
        seed_engine.k.K 1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    let keys1 ← alloc.vec.Vec.push keys (seed_engine.store.Data.K ret1)
    ok (cont (iter1, first1, second1, mu1, keys1))

/-- [frazil_robust::audit::fitted]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.fitted_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice audit.Sums)
  (first : alloc.vec.Vec seed_engine.store.Data)
  (second : alloc.vec.Vec seed_engine.store.Data)
  (mu : alloc.vec.Vec seed_engine.store.Data)
  (keys : alloc.vec.Vec seed_engine.store.Data) :
  Result ((alloc.vec.Vec seed_engine.store.Data) × (alloc.vec.Vec
    seed_engine.store.Data) × (alloc.vec.Vec seed_engine.store.Data) ×
    (alloc.vec.Vec seed_engine.store.Data))
  := do
  loop
    (fun (iter1, first1, second1, mu1, keys1) => audit.fitted_loop.body sums
      iter1 first1 second1 mu1 keys1)
    (iter, first, second, mu, keys)

/-- [frazil_robust::audit::fitted]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.fitted
  (terms : seed_engine.keys.Terms) (senders : Std.U32)
  (sums : Slice audit.Sums) :
  Result (Option seed_engine.k.K)
  := do
  let i := Slice.len sums
  let (first, second, mu, keys) ←
    audit.fitted_loop { start := 0#usize, «end» := i } sums (alloc.vec.Vec.new
      seed_engine.store.Data) (alloc.vec.Vec.new seed_engine.store.Data)
      (alloc.vec.Vec.new seed_engine.store.Data) (alloc.vec.Vec.new
      seed_engine.store.Data)
  let s := alloc.vec.Vec.deref first
  let good ←
    seed_engine.firm.fit.fits terms (seed_engine.program.Ring.Z 17#usize)
      audit.SUMS senders s
  let s1 := alloc.vec.Vec.deref second
  let b ←
    seed_engine.firm.fit.fits terms (seed_engine.program.Ring.Z 17#usize)
      audit.SUMS senders s1
  let s2 := alloc.vec.Vec.deref mu
  let b1 ←
    seed_engine.firm.fit.fits terms seed_engine.program.Ring.F 1#usize senders
      s2
  let s3 := alloc.vec.Vec.deref keys
  let b2 ←
    seed_engine.firm.fit.fits terms seed_engine.program.Ring.K 1#usize senders
      s3
  if ((good && b) && b1) && b2
  then
    let s4 := alloc.vec.Vec.deref keys
    let d ←
      seed_engine.firm.fit.read terms seed_engine.program.Ring.K 1#usize
        senders s4 (seed_engine.firm.fit.At.Slot 0#usize)
    let s5 ← seed_engine.store.Data.k d
    let k ← Slice.index_usize s5 0#usize
    ok (some k)
  else ok none

/-- [frazil_robust::audit::equal]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.equal_loop.body
  (a : Slice Std.U64) (b : Slice Std.U64) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some t =>
    let i ← Slice.index_usize a t
    let i1 ← seed_engine.gr.mask bits
    let i2 ← lift (i &&& i1)
    let i3 ← Slice.index_usize b t
    ok (cont (iter1, good && (i2 = i3)))

/-- [frazil_robust::audit::equal]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.equal_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (bits : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => audit.equal_loop.body a b bits iter1 good1)
    (iter, good)

/-- [frazil_robust::audit::equal]:
    Source: 'frazil-robust/src/audit.rs' -/
@[reducible]
def _root_.frazil_robust.audit.equal
  (a : Slice Std.U64) (b : Slice Std.U64) (bits : Std.Usize) :
  Result Bool
  := do
  audit.equal_loop { start := 0#usize, «end» := audit.SUMS } a b bits true

/-- [frazil_robust::audit::meets_part]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.meets_part
  (p : frazil.profile.Profile) (p1 : (commit.At × audit.Weights))
  (p2 : (Std.Usize × Std.Usize)) (x : ((Slice Std.U64) × (Slice Std.U64))) :
  Result Bool
  := do
  let («at», w) := p1
  let (s, s1) := x
  let (part, j) := p2
  let b ← commit.At.sends «at» part j
  if b
  then
    let v ← audit.Weights.on w part s
    let s2 := alloc.vec.Vec.deref v
    let z ← commit.At.centres «at» p part j s1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let s3 := alloc.vec.Vec.deref v1
    let i ← frazil.profile.Profile.ring p part
    audit.equal s2 s3 i
  else ok true

/-- [frazil_robust::audit::meets]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.meets
  (p : frazil.profile.Profile) (p1 : (commit.At × audit.Weights))
  (j : Std.Usize) (opened : audit.Opening) (sums : audit.Sums) :
  Result Bool
  := do
  let (_, w) := p1
  let s := alloc.vec.Vec.deref opened.mask
  let f ← audit.Weights.on_mu w s
  let good ← seed_engine.fq.F.Insts.CoreCmpPartialEqF.eq f sums.mu
  let v ← Array.index_usize opened.centres 0#usize
  let s1 := alloc.vec.Vec.deref v
  let v1 ← Array.index_usize sums.x 0#usize
  let s2 := alloc.vec.Vec.deref v1
  let b ← audit.meets_part p p1 (0#usize, j) (s1, s2)
  let v2 ← Array.index_usize opened.centres 1#usize
  let s3 := alloc.vec.Vec.deref v2
  let v3 ← Array.index_usize sums.x 1#usize
  let s4 := alloc.vec.Vec.deref v3
  let b1 ← audit.meets_part p p1 (1#usize, j) (s3, s4)
  ok ((good && b) && b1)

/-- [frazil_robust::audit::place]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.place
  (count : Std.Usize) (rank : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  let other ←
    if i <= rank
    then ok (core.num.Usize.wrapping_sub i 1#usize)
    else ok i
  let (a, b) ← if other < rank
               then ok (other, rank)
               else ok (rank, other)
  if i = 0#usize
  then ok rank
  else
    let i1 ← 2#usize * count
    let i2 ← i1 - a
    let i3 ← i2 - 1#usize
    let i4 ← a * i3
    let i5 ← i4 / 2#usize
    let i6 ← count + i5
    let i7 ← i6 + b
    let i8 ← i7 - a
    i8 - 1#usize

/-- [frazil_robust::audit::note]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.note_loop.body
  (claims : Slice seed_engine.k.K) (count : Std.Usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (keys : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some i =>
    let k ← Slice.index_usize claims i
    let i1 ← audit.place count r i
    let s ← Slice.update keys i1 k
    ok (cont (iter1, s))

/-- [frazil_robust::audit::note]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.note_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice seed_engine.k.K)
  (claims : Slice seed_engine.k.K) (count : Std.Usize) (r : Std.Usize) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, keys1) => audit.note_loop.body claims count r iter1 keys1)
    (iter, keys)

/-- [frazil_robust::audit::note]:
    Source: 'frazil-robust/src/audit.rs' -/
@[reducible]
def _root_.frazil_robust.audit.note
  (keys : Slice seed_engine.k.K) (claims : Slice seed_engine.k.K)
  (count : Std.Usize) (r : Std.Usize) :
  Result (Slice seed_engine.k.K)
  := do
  audit.note_loop { start := 0#usize, «end» := count } keys claims count r

/-- [frazil_robust::audit::differs]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.differs_loop.body
  (keys : Slice seed_engine.k.K) (claims : Slice seed_engine.k.K)
  (count : Std.Usize) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize claims i
    let i1 ← audit.place count r i
    let k1 ← Slice.index_usize keys i1
    let b ←
      core.cmp.PartialEq.ne.trait_default
        seed_engine.k.K.Insts.CoreCmpPartialEqK k k1
    ok (cont (iter1, out || b))

/-- [frazil_robust::audit::differs]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.differs_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice seed_engine.k.K)
  (claims : Slice seed_engine.k.K) (count : Std.Usize) (r : Std.Usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => audit.differs_loop.body keys claims count r iter1
      out1)
    (iter, out)

/-- [frazil_robust::audit::differs]:
    Source: 'frazil-robust/src/audit.rs' -/
@[reducible]
def _root_.frazil_robust.audit.differs
  (keys : Slice seed_engine.k.K) (claims : Slice seed_engine.k.K)
  (count : Std.Usize) (r : Std.Usize) :
  Result Bool
  := do
  audit.differs_loop { start := 0#usize, «end» := count } keys claims count r
    false

/-- [frazil_robust::audit::claimed]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.claimed_loop0.body
  (opened : Slice audit.Opening) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec seed_engine.k.K)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let o1 ← Slice.index_usize opened r
    let s1 := alloc.vec.Vec.deref o1.keys
    let s2 ← audit.note s s1 count r
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [frazil_robust::audit::claimed]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.claimed_loop0
  (iter : core.ops.range.Range Std.Usize) (opened : Slice audit.Opening)
  (count : Std.Usize) (out : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => audit.claimed_loop0.body opened count iter1 out1)
    (iter, out)

/-- [frazil_robust::audit::claimed]: loop body 1:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.claimed_loop1.body
  (opened : Slice audit.Opening) (count : Std.Usize)
  (out : alloc.vec.Vec seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some r =>
    let s := alloc.vec.Vec.deref out
    let o1 ← Slice.index_usize opened r
    let s1 := alloc.vec.Vec.deref o1.keys
    let b ← audit.differs s s1 count r
    ok (cont (iter1, good && (¬ b)))

/-- [frazil_robust::audit::claimed]: loop 1:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.claimed_loop1
  (iter : core.ops.range.Range Std.Usize) (opened : Slice audit.Opening)
  (count : Std.Usize) (out : alloc.vec.Vec seed_engine.k.K) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => audit.claimed_loop1.body opened count out iter1
      good1)
    (iter, good)

/-- [frazil_robust::audit::claimed]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.claimed
  (opened : Slice audit.Opening) :
  Result (Option (alloc.vec.Vec seed_engine.k.K))
  := do
  let count := Slice.len opened
  let i ← count + 1#usize
  let i1 ← count * i
  let i2 ← i1 / 2#usize
  let out ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i2
  let out1 ←
    audit.claimed_loop0 { start := 0#usize, «end» := count } opened count out
  let good ←
    audit.claimed_loop1 { start := 0#usize, «end» := count } opened count out1
      true
  if good
  then ok (some out1)
  else ok none

/-- [frazil_robust::audit::false_keys]: loop body 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.audit.false_keys_loop.body
  (opened : Slice audit.Opening) (keys : Slice seed_engine.k.K)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let o1 ← Slice.index_usize opened r
    let s := alloc.vec.Vec.deref o1.keys
    let i := alloc.vec.Vec.len all
    let b ← audit.differs keys s i r
    let i1 ← lift (UScalar.cast_fromBool .U32 b)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        r
    let i3 ← i1 <<< i2
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, out1))

/-- [frazil_robust::audit::false_keys]: loop 0:
    Source: 'frazil-robust/src/audit.rs' -/
@[rust_loop]
def _root_.frazil_robust.audit.false_keys_loop
  (iter : core.ops.range.Range Std.Usize) (opened : Slice audit.Opening)
  (keys : Slice seed_engine.k.K) (all : alloc.vec.Vec Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => audit.false_keys_loop.body opened keys all iter1
      out1)
    (iter, out)

/-- [frazil_robust::audit::false_keys]:
    Source: 'frazil-robust/src/audit.rs' -/
def _root_.frazil_robust.audit.false_keys
  («at» : commit.At) (opened : Slice audit.Opening)
  (keys : Slice seed_engine.k.K) :
  Result Std.U32
  := do
  let i ← Array.index_usize «at».panels 1#usize
  let all ← seed_engine.program.members i
  let i1 := alloc.vec.Vec.len all
  audit.false_keys_loop { start := 0#usize, «end» := i1 } opened keys all 0#u32

end frazil_robust
