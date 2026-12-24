-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.Audit
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.PowerOfTwo
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::batch::lay]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.lay_loop.body
  (x : Slice Std.U64) (part : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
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
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) out
        { start := i3 }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := len }
    let i4 ← len * c
    let i5 ← c + 1#usize
    let i6 ← len * i5
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i4, «end» := i6 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s1 s2
    let s4 := index_mut_back1 s3
    let out1 := index_mut_back s4
    ok (cont (iter1, out1))

/-- [frazil_robust::batch::lay]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.lay_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) (part : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.lay_loop.body x part len iter1 out1)
    (iter, out)

/-- [frazil_robust::batch::lay]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.lay
  (out : Slice Std.U64) (x : Slice Std.U64) (m : Std.Usize) (part : Std.Usize)
  :
  Result (Slice Std.U64)
  := do
  let len ← Array.index_usize frazil.profile.PLACES part
  batch.lay_loop { start := 0#usize, «end» := m } out x part len

/-- [frazil_robust::batch::WIDTHS]
    Source: 'frazil-robust/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.batch.WIDTHS : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 4#usize, 5#usize ]

/-- [frazil_robust::batch::bits]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.bits (part : Std.Usize) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← 17#usize - part
  let i2 ← Array.index_usize batch.WIDTHS part
  let i3 ← if i < i2
           then ok i
           else ok 0#usize
  i1 - i3

/-- [frazil_robust::batch::add_lift]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.add_lift
  (x : Slice Std.U64) (p : (Std.Usize × Std.Usize)) (b : Slice Std.U8)
  (rho : Slice Std.U64) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × (Slice Std.U64))
  := do
  let (part, i) := p
  let len ← Array.index_usize frazil.profile.PLACES part
  let width ← Array.index_usize batch.WIDTHS part
  let i1 ← len / 8#usize
  let i2 ← batch.bits part i
  let first ← i1 * i2
  let second ← if i < width
               then len / 8#usize
               else ok 0#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := first }
  let i3 ← batch.bits part i
  let r ← seed_engine.wire.take_wide s len i3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i4 ← first + second
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := first, «end» := i4 }
    let i5 ← 8#usize * second
    let r1 ← seed_engine.wire.take_bits s1 i5
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let weight ←
        if i < width
        then 2#u64 <<< i
        else
          do
          let i6 ← 2#u64 <<< width
          ok (core.num.U64.wrapping_sub 2#u64 i6)
      let weight1 ←
        if part = 0#usize
        then
          do
          let i6 ← lift (UScalar.hcast .I64 weight)
          let i7 ← i6 >>> 1#i32
          ok (IScalar.hcast .U64 i7)
        else ok weight
      let x1 ←
        if i < width
        then
          let s2 := alloc.vec.Vec.deref val
          let s3 := alloc.vec.Vec.deref val1
          seed_engine.lifts.add_even x rho s2 (some s3) weight1
        else
          let s2 := alloc.vec.Vec.deref val
          seed_engine.lifts.add_even x rho s2 none weight1
      let i6 ← first + second
      ok (core.result.Result.Ok i6, x1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, x)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, x)

/-- [frazil_robust::batch::lifted]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.lifted_loop.body
  (part : Std.Usize) (b : Slice Std.U8) (rho : Slice (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) («at» : Std.Usize)
  (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × Std.Usize × (Option seed_engine.Abort))
    ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (Option seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, fault))
  | some i =>
    let b1 := core.option.Option.is_none fault
    if b1
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) x
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := «at» }
      let v1 ← Slice.index_usize rho i
      let s2 := alloc.vec.Vec.deref v1
      let (r, s3) ← batch.add_lift s (part, i) s1 s2
      match r with
      | core.result.Result.Ok len =>
        let at1 ← «at» + len
        let v2 := deref_mut_back1 s3
        let x1 := deref_mut_back v2
        ok (cont (iter1, x1, at1, fault))
      | core.result.Result.Err why =>
        let v2 := deref_mut_back1 s3
        let x1 := deref_mut_back v2
        ok (cont (iter1, x1, «at», some why))
    else ok (cont (iter1, x, «at», fault))

/-- [frazil_robust::batch::lifted]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.lifted_loop
  (iter : core.ops.range.Range Std.Usize) (part : Std.Usize) (b : Slice Std.U8)
  (rho : Slice (alloc.vec.Vec Std.U64))
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) («at» : Std.Usize)
  (fault : Option seed_engine.Abort) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (Option
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, x1, at1, fault1) => batch.lifted_loop.body part b rho iter1 x1
      at1 fault1)
    (iter, x, «at», fault)

/-- [frazil_robust::batch::lifted]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.lifted
  (m : Std.Usize) (part : Std.Usize) (b : Slice Std.U8)
  (rho : Slice (alloc.vec.Vec Std.U64)) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
    seed_engine.Abort)
  := do
  let i ← Array.index_usize frazil.profile.PLACES part
  let i1 ← m * i
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 ← Array.index_usize batch.WIDTHS part
  let i3 ← i2 + 1#usize
  let (x1, fault) ←
    batch.lifted_loop { start := 0#usize, «end» := i3 } part b rho x 0#usize
      none
  match fault with
  | none => ok (core.result.Result.Ok x1)
  | some why => ok (core.result.Result.Err why)

/-- [frazil_robust::batch::FIRST]
    Source: 'frazil-robust/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.batch.FIRST : Result Std.Usize := do
  let i ← 79#usize + 4#usize
  160#usize * i

/-- [frazil_robust::batch::DESCRIBED]
    Source: 'frazil-robust/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.batch.DESCRIBED : Result Std.Usize := do
  let i ← 86#usize + 5#usize
  let i1 ← 192#usize * i
  let i2 ← batch.FIRST
  i2 + i1

/-- [frazil_robust::batch::nonce]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.nonce
  (m : Std.Usize) (described : Slice Std.U8)
  (rho : Slice (alloc.vec.Vec Std.U64)) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
    seed_engine.Abort)
  := do
  let i ← m * frazil.profile.BOTH
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len described
  let i2 ← batch.DESCRIBED
  if i1 != i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i3 := Slice.len rho
    let i4 ← Array.index_usize batch.WIDTHS 0#usize
    let i5 ← Array.index_usize batch.WIDTHS 1#usize
    let i6 ← i4 + i5
    let i7 ← i6 + 2#usize
    if i3 != i7
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let r ← batch.lifted m 0#usize described rho
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) out
        let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) val
        let s1 := alloc.vec.Vec.deref v2
        let s2 ← batch.lay s s1 m 0#usize
        let i8 ← batch.FIRST
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) described
            { start := i8 }
        let i9 ← Array.index_usize batch.WIDTHS 0#usize
        let i10 ← i9 + 1#usize
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice (alloc.vec.Vec
            Std.U64)) rho { start := i10 }
        let r1 ← batch.lifted m 1#usize s3 s4
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let v3 := deref_mut_back1 s2
          let out1 := deref_mut_back v3
          let (v4, deref_mut_back2) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U64.Insts.ZeroizeDefaultIsZeroes)) out1
          let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
          let v5 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U64.Insts.ZeroizeDefaultIsZeroes)) val1
          let s6 := alloc.vec.Vec.deref v5
          let s7 ← batch.lay s5 s6 m 1#usize
          let v6 := deref_mut_back3 s7
          let out2 := deref_mut_back2 v6
          let (v7, deref_mut_back4) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U64.Insts.ZeroizeDefaultIsZeroes)) out2
          let (s8, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v7)
          let s9 ← seed_engine.lifts.cut s8 17#usize
          let v8 := deref_mut_back5 s9
          let out3 := deref_mut_back4 v8
          ok (core.result.Result.Ok out3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (core.convert.FromSame
            seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (core.convert.FromSame
          seed_engine.Abort) residual

/-- [frazil_robust::batch::tell]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.tell
  {R : Type} (RepliesInst : batch.Replies R) (lift1 : frazil.batch.Lift)
  («from» : R) (t : (Std.Usize × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (part, i, «at») := t
  let len ← Array.index_usize frazil.profile.PLACES part
  let out1 ←
    match lift1.square with
    | none => ok out
    | some square =>
      do
      let s ← RepliesInst.wide «from» square
      let i1 ← len * «at»
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s
          { start := i1 }
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
          { «end» := len }
      let i2 ← batch.bits part i
      seed_engine.wire.put_wide out s2 i2
  match lift1.kept with
  | none => ok out1
  | some kept =>
    let s ← RepliesInst.bits «from» kept
    let i1 ← len / 64#usize
    let i2 ← i1 * «at»
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s
        { start := i2 }
    let i3 ← len / 64#usize
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := i3 }
    seed_engine.wire.put_bits out1 s2 len

/-- [frazil_robust::batch::tell_part]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.tell_part_loop.body
  {R : Type} (RepliesInst : batch.Replies R) (lifts : Slice frazil.batch.Lift)
  («from» : R) (part : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize lifts i
    let out1 ← batch.tell RepliesInst l «from» (part, i, «at») out
    ok (cont (iter1, out1))

/-- [frazil_robust::batch::tell_part]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.tell_part_loop
  {R : Type} (RepliesInst : batch.Replies R)
  (iter : core.ops.range.Range Std.Usize) (lifts : Slice frazil.batch.Lift)
  («from» : R) (part : Std.Usize) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => batch.tell_part_loop.body RepliesInst lifts «from»
      part «at» iter1 out1)
    (iter, out)

/-- [frazil_robust::batch::tell_part]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.tell_part
  {R : Type} (RepliesInst : batch.Replies R) (lifts : Slice frazil.batch.Lift)
  («from» : R) (p : (Std.Usize × Std.Usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (part, «at») := p
  let i ← Array.index_usize batch.WIDTHS part
  let i1 ← i + 1#usize
  batch.tell_part_loop RepliesInst { start := 0#usize, «end» := i1 } lifts
    «from» part «at» out

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::describe]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.Layout.describe
  {R : Type} (RepliesInst : batch.Replies R) (self : batch.Layout)
  (source : items.Source) («from» : R) (attempt : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← items.Source.slot source attempt
  let lifts ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec frazil.batch.Lift) 2#usize)) self.nonces i
  let «at» ← attempt / source.slots
  let i1 ← batch.DESCRIBED
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let v ← Array.index_usize lifts 0#usize
  let s := alloc.vec.Vec.deref v
  let out1 ← batch.tell_part RepliesInst s «from» (0#usize, «at») out
  let v1 ← Array.index_usize lifts 1#usize
  let s1 := alloc.vec.Vec.deref v1
  batch.tell_part RepliesInst s1 «from» (1#usize, «at») out1

/-- [frazil_robust::batch::{impl frazil_robust::batch::Replies for seed_engine::run::Run}::bits]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.seed_engine.run.Run.Insts.Frazil_robustBatchReplies.bits
  (self : seed_engine.run.Run) (p : seed_engine.program.Public) :
  Result (Slice Std.U64)
  := do
  seed_engine.run.Run.public_bits self p

/-- [frazil_robust::batch::{impl frazil_robust::batch::Replies for seed_engine::run::Run}::wide]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.seed_engine.run.Run.Insts.Frazil_robustBatchReplies.wide
  (self : seed_engine.run.Run) (p : seed_engine.program.Public) :
  Result (Slice Std.U64)
  := do
  seed_engine.run.Run.public_wide self p

/-- Trait implementation: [frazil_robust::batch::{impl frazil_robust::batch::Replies for seed_engine::run::Run}]
    Source: 'frazil-robust/src/batch.rs' -/
@[reducible]
def _root_.frazil_robust.seed_engine.run.Run.Insts.Frazil_robustBatchReplies : batch.Replies
  seed_engine.run.Run := {
  wide := seed_engine.run.Run.Insts.Frazil_robustBatchReplies.wide
  bits := seed_engine.run.Run.Insts.Frazil_robustBatchReplies.bits
}

/-- [frazil_robust::batch::weighed]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.weighed
  (l : frazil.batch.Kits) (i : Std.Usize) :
  Result (frazil.batch.Lift × Std.U64)
  := do
  if i < frazil.profile.CIRCLE
  then
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Lift) l.circle i
    let i1 ← 1#u64 <<< i
    ok (l1, i1)
  else
    let i1 ← i - frazil.profile.CIRCLE
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Lift) l.low i1
    let i2 ← i - frazil.profile.CIRCLE
    let i3 ← 1#u64 <<< i2
    let i4 ← core.num.U64.wrapping_neg i3
    ok (l1, i4)

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::told]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.Layout.told_loop.body
  {R : Type} (RepliesInst : batch.Replies R)
  (v : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Public)) («from» : R)
  (slot : Std.Usize) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kept : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some j =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.program.Public)) v slot
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Public) v1 j
    let s ← RepliesInst.bits «from» p
    let i ← «at» / 64#usize
    let i1 ← Slice.index_usize s i
    let i2 ← «at» % 64#usize
    let i3 ← i1 >>> i2
    let i4 ← lift (i3 &&& 1#u64)
    let i5 ← lift (UScalar.cast .U128 i4)
    let i6 ← i5 <<< j
    let kept1 ← lift (kept ||| i6)
    ok (cont (iter1, kept1))

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::told]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.Layout.told_loop
  {R : Type} (RepliesInst : batch.Replies R)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Public)) («from» : R)
  (slot : Std.Usize) («at» : Std.Usize) (kept : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, kept1) => batch.Layout.told_loop.body RepliesInst v «from»
      slot «at» iter1 kept1)
    (iter, kept)

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::told]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.Layout.told
  {R : Type} (RepliesInst : batch.Replies R) (self : batch.Layout)
  (source : items.Source) («from» : R) (kit : Std.Usize) :
  Result items.Told
  := do
  let slot ← items.Source.slot source kit
  let «at» ← kit / source.slots
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      seed_engine.program.Public)) self.kept slot
  let i := alloc.vec.Vec.len v
  let kept ←
    batch.Layout.told_loop RepliesInst { start := 0#usize, «end» := i }
      self.kept «from» slot «at» 0#u128
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.batch.Kits) self.kits slot
  let s ← RepliesInst.wide «from» k.shown
  let i1 ← Slice.index_usize s «at»
  let i2 ← lift (UScalar.cast .U32 i1)
  ok { shown := i2, kept }

/-- [frazil_robust::batch::{frazil_robust::batch::Opening}::shown]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.Opening.shown_loop.body
  (source : items.Source) (attempt : Std.Usize) (all : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← attempt / source.slots
    let i2 ← 256#usize * i1
    let i3 ← i2 + i
    let i4 ← Slice.index_usize all i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i5 ← lift (UScalar.cast .U32 i4)
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [frazil_robust::batch::{frazil_robust::batch::Opening}::shown]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.Opening.shown_loop
  (iter : core.ops.range.Range Std.Usize) (source : items.Source)
  (attempt : Std.Usize) (all : Slice Std.U64) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.Opening.shown_loop.body source attempt all
      iter1 out1)
    (iter, out)

/-- [frazil_robust::batch::{frazil_robust::batch::Opening}::shown]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.Opening.shown
  {R : Type} (RepliesInst : batch.Replies R) (self : batch.Opening)
  (source : items.Source) («from» : R) (attempt : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← items.Source.slot source attempt
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice batch.Row)
      self.rows i
  let all ← RepliesInst.wide «from» r.shown
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 256#usize
  batch.Opening.shown_loop { start := 0#usize, «end» := 256#usize } source
    attempt all out

/-- [frazil_robust::batch::replies]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.replies_loop.body
  (plan : seed_engine.program.Plan) (verdicts : Slice seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.program.Public) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.program.Public) × Bool) ((alloc.vec.Vec
    seed_engine.program.Public) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let w ← Slice.index_usize verdicts j
    let o1 ← seed_engine.firm.lanes.Plan.reply plan w
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some reply =>
      let out1 ← alloc.vec.Vec.push out reply
      ok (cont (iter1, out1, good))

/-- [frazil_robust::batch::replies]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.replies_loop
  (iter : core.ops.range.Range Std.Usize) (plan : seed_engine.program.Plan)
  (verdicts : Slice seed_engine.program.Wire)
  (out : alloc.vec.Vec seed_engine.program.Public) (good : Bool) :
  Result ((alloc.vec.Vec seed_engine.program.Public) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => batch.replies_loop.body plan verdicts iter1
      out1 good1)
    (iter, out, good)

/-- [frazil_robust::batch::replies]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.replies
  (plan : seed_engine.program.Plan) (verdicts : Slice seed_engine.program.Wire)
  :
  Result (Option (alloc.vec.Vec seed_engine.program.Public))
  := do
  let i := Slice.len verdicts
  let (out, good) ←
    batch.replies_loop { start := 0#usize, «end» := i } plan verdicts
      (alloc.vec.Vec.new seed_engine.program.Public) true
  if good
  then ok (some out)
  else ok none

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::keep]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.Layout.keep_loop.body
  (v : alloc.vec.Vec frazil.batch.Kits) (plan : seed_engine.program.Plan)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Public)) (good : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.program.Public)) × Bool) ((alloc.vec.Vec
    (alloc.vec.Vec seed_engine.program.Public)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, good))
  | some s =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Kits) v s
    let s1 := alloc.vec.Vec.deref k.verdicts
    let o1 ← batch.replies plan s1
    match o1 with
    | none => ok (cont (iter1, v1, false))
    | some all =>
      let v2 ← alloc.vec.Vec.push v1 all
      ok (cont (iter1, v2, good))

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::keep]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.Layout.keep_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec frazil.batch.Kits)
  (v1 : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Public))
  (plan : seed_engine.program.Plan) (good : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Public)) × Bool)
  := do
  loop
    (fun (iter1, v2, good1) => batch.Layout.keep_loop.body v plan iter1 v2
      good1)
    (iter, v1, good)

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::keep]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.Layout.keep
  (self : batch.Layout) (plan : seed_engine.program.Plan) :
  Result (Bool × batch.Layout)
  := do
  let i := alloc.vec.Vec.len self.kits
  let (v, good) ←
    batch.Layout.keep_loop { start := 0#usize, «end» := i } self.kits 
      self.kept plan true
  ok (good, { self with kept := v })

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::slot]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.Layout.slot
  (self : batch.Layout) (c : frazil.batch.Builder)
  (p : (frazil.profile.Profile × items.Source)) (s : Std.Usize)
  («by» : Std.U32) :
  Result (batch.Layout × frazil.batch.Builder)
  := do
  let (p1, source) := p
  let p2 ← seed_engine.program.Program.turn_to c.program s
  let (self1, c1) ←
    if s < source.order.attempts
    then
      do
      let i ← frazil.items.in_slot source.order.attempts source.slots s
      let (a, c2) ←
        frazil.batch.Builder.lifted { c with program := p2 } p1
          source.order.short i
      let v ← alloc.vec.Vec.push self.nonces a
      ok ({ self with nonces := v }, c2)
    else ok (self, { c with program := p2 })
  if s < source.order.kits
  then
    let i ← frazil.items.in_slot source.order.kits source.slots s
    let (k, c2) ← frazil.batch.Builder.kits c1 p1 i «by»
    let v ← alloc.vec.Vec.push self1.kits k
    ok ({ self1 with kits := v }, c2)
  else ok (self1, c1)

/-- [frazil_robust::batch::lowest]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.lowest_loop.body
  (count : Std.Usize) (set : Std.U32) :
  Result (ControlFlow Std.U32 Std.U32)
  := do
  let i ← core.num.U32.count_ones set
  let i1 ← lift (UScalar.cast .Usize i)
  if i1 > count
  then
    let i2 ← core.num.U32.ilog2 set
    let i3 ← 1#u32 <<< i2
    let i4 ← lift (~~~ i3)
    let set1 ← lift (set &&& i4)
    ok (cont set1)
  else ok (done set)

/-- [frazil_robust::batch::lowest]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.lowest_loop
  (set : Std.U32) (count : Std.Usize) : Result Std.U32 := do
  loop
    (fun set1 => batch.lowest_loop.body count set1)
    set

/-- [frazil_robust::batch::lowest]:
    Source: 'frazil-robust/src/batch.rs' -/
@[reducible]
def _root_.frazil_robust.batch.lowest (set : Std.U32) (count : Std.Usize) : Result Std.U32 := do
  batch.lowest_loop set count

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::new]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.Layout.new_loop.body
  (p : frazil.profile.Profile) (b : seed_engine.firm.tally.Birth)
  (o : items.Order) (a : Array Std.U8 64#usize) (i : Std.Usize)
  («by» : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (c : frazil.batch.Builder) (out : batch.Layout) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × frazil.batch.Builder
    × batch.Layout) (frazil.batch.Builder × batch.Layout))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (c, out))
  | some s =>
    let (out1, c1) ←
      batch.Layout.slot out c (p,
        { birth := b, order := o, rid := a, slots := i }) s «by»
    ok (cont (iter1, c1, out1))

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::new]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.Layout.new_loop
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (b : seed_engine.firm.tally.Birth) (o : items.Order)
  (a : Array Std.U8 64#usize) (i : Std.Usize) (c : frazil.batch.Builder)
  (out : batch.Layout) («by» : Std.U32) :
  Result (frazil.batch.Builder × batch.Layout)
  := do
  loop
    (fun (iter1, c1, out1) => batch.Layout.new_loop.body p b o a i «by» iter1
      c1 out1)
    (iter, c, out)

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::new]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.Layout.new
  (p : frazil.profile.Profile) (terms : seed_engine.keys.Terms)
  (source : items.Source) :
  Result (core.result.Result (batch.Layout × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let all ← items.Source.preparers source
  let p1 ← seed_engine.program.firm.Program.firm terms all
  let (p2, «by») ←
    if source.slots > 1#usize
    then ok (p, all)
    else do
         let i ← p.f + 1#usize
         let by1 ← batch.lowest all i
         ok (p, by1)
  let p3 ← seed_engine.program.Program.check_ring p1 frazil.profile.CIRCLE
  let (c, out) ←
    batch.Layout.new_loop { start := 0#usize, «end» := source.slots } p2
      source.birth source.order source.rid source.slots
      {
        program := p3,
        all,
        fixed := false,
        opened := (alloc.vec.Vec.new seed_engine.program.Public)
      }
      {
        nonces :=
          (alloc.vec.Vec.new (Array (alloc.vec.Vec frazil.batch.Lift) 2#usize)),
        kits := (alloc.vec.Vec.new frazil.batch.Kits),
        kept := (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.program.Public))
      } «by»
  let r ← seed_engine.program.Program.finish c.program
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (b, out1) ← batch.Layout.keep out val
    if b
    then ok (core.result.Result.Ok (out1, val))
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (batch.Layout × seed_engine.program.Plan) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil_robust::batch::read_part]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.read_part_loop.body
  (lifts : Slice frazil.batch.Lift) (part : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize lifts i
    let i1 ← Array.index_usize frazil.profile.PLACES part
    let i2 ← i1 * «at»
    let i3 ← Array.index_usize frazil.profile.PLACES part
    let out1 ← alloc.vec.Vec.push out (l.drawn, i2, i3)
    ok (cont (iter1, out1))

/-- [frazil_robust::batch::read_part]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.read_part_loop
  (iter : core.ops.range.Range Std.Usize) (lifts : Slice frazil.batch.Lift)
  (part : Std.Usize) («at» : Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => batch.read_part_loop.body lifts part «at» iter1 out1)
    (iter, out)

/-- [frazil_robust::batch::read_part]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.read_part
  (lifts : Slice frazil.batch.Lift) (p : (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  := do
  let (part, «at») := p
  let i := Slice.len lifts
  batch.read_part_loop { start := 0#usize, «end» := i } lifts part «at» out

/-- [frazil_robust::batch::{frazil_robust::batch::Layout}::reads]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.Layout.reads
  (self : batch.Layout) (source : items.Source) (attempt : Std.Usize) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  := do
  let i ← items.Source.slot source attempt
  let lifts ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec frazil.batch.Lift) 2#usize)) self.nonces i
  let «at» ← attempt / source.slots
  let v ← Array.index_usize lifts 0#usize
  let s := alloc.vec.Vec.deref v
  let out ←
    batch.read_part s (0#usize, «at») (alloc.vec.Vec.new
      (seed_engine.program.Wire × Std.Usize × Std.Usize))
  let v1 ← Array.index_usize lifts 1#usize
  let s1 := alloc.vec.Vec.deref v1
  batch.read_part s1 (1#usize, «at») out

/-- [frazil_robust::batch::name]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.name
  (group : frazil.key.Group) (source : items.Source)
  (digest : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice group.kid)
  let b ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice group.setup)
  let b1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b s1
  let i ← items.Source.preparers source
  let a ← lift (core.num.U32.to_le_bytes i)
  let s2 ← lift (Array.to_slice a)
  let b2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b1 s2
  let s3 ← lift (Array.to_slice digest)
  let b3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b2 s3
  let s4 := alloc.vec.Vec.deref b3
  seed_engine.name.run s4

/-- [frazil_robust::batch::{frazil_robust::batch::Opening}::new]: loop body 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.batch.Opening.new_loop.body
  (source : items.Source) (i : Std.Usize) (all : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (c : seed_engine.program.Program)
  (rows : alloc.vec.Vec batch.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec batch.Row))
    (seed_engine.program.Program × (alloc.vec.Vec batch.Row)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, rows))
  | some s =>
    let here ← frazil.items.in_slot source.order.attempts i s
    let c1 ← seed_engine.program.Program.turn_to c s
    let i1 ← frazil.profile.BOTH * here
    let (x, c2) ←
      seed_engine.program.Program.given c1 (seed_engine.program.Ring.Z
        17#usize) i1 0#usize 0#u32
    let (key, c3) ←
      seed_engine.program.Program.given c2 (seed_engine.program.Ring.Z
        17#usize) frazil.profile.BOTH 0#usize 0#u32
    let i2 ← 256#usize * here
    let (minus, c4) ←
      seed_engine.program.Program.given c3 (seed_engine.program.Ring.Z
        17#usize) i2 0#usize 0#u32
    let (p, c5) ←
      seed_engine.program.Program.open c4
        {
          products :=
            (alloc.vec.Vec.new
              (seed_engine.program.Wire
              ×
              seed_engine.program.Wire)),
          linear := (some minus),
          star := (some (x, key))
        } all 0#usize
    let rows1 ←
      alloc.vec.Vec.push rows ({ x, key, minus, shown := p } : batch.Row)
    ok (cont (iter1, c5, rows1))

/-- [frazil_robust::batch::{frazil_robust::batch::Opening}::new]: loop 0:
    Source: 'frazil-robust/src/batch.rs' -/
@[rust_loop]
def _root_.frazil_robust.batch.Opening.new_loop
  (source : items.Source) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (all : Std.U32) (c : seed_engine.program.Program)
  (rows : alloc.vec.Vec batch.Row) :
  Result (seed_engine.program.Program × (alloc.vec.Vec batch.Row))
  := do
  loop
    (fun (iter1, c1, rows1) => batch.Opening.new_loop.body source i all iter1
      c1 rows1)
    (iter, c, rows)

/-- [frazil_robust::batch::{frazil_robust::batch::Opening}::new]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.Opening.new
  (terms : seed_engine.keys.Terms) (source : items.Source) :
  Result (core.result.Result (batch.Opening × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let all ← items.Source.preparers source
  let c ← seed_engine.program.firm.Program.firm_run terms all
  let c1 ← seed_engine.program.Program.check_ring c 17#usize
  let c2 ← seed_engine.program.runs.Program.named c1 0#usize 0#usize
  let c3 ← seed_engine.program.Program.pack c2 true
  let i ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize source.slots
      source.order.attempts
  let (c4, rows) ←
    batch.Opening.new_loop source { start := 0#usize, «end» := i } source.slots
      all c3 (alloc.vec.Vec.new batch.Row)
  let i1 ← audit.set_bytes source.order.attempts
  let c5 ← seed_engine.program.firm.Program.append c4 1#usize i1
  let (check, c6) ← seed_engine.program.runs.Program.tally c5 1#usize 1#usize
  let (r, _) ← seed_engine.program.runs.Program.grow c6
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok ({ rows, check }, val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (batch.Opening × seed_engine.program.Plan) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil_robust::batch::{impl frazil_robust::batch::Replies for seed_engine::relay::Relay}::bits]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies.bits
  (self : seed_engine.relay.Relay) (p : seed_engine.program.Public) :
  Result (Slice Std.U64)
  := do
  let d ← seed_engine.relay.firm.Relay.public self p
  seed_engine.store.Data.words d

/-- [frazil_robust::batch::{impl frazil_robust::batch::Replies for seed_engine::relay::Relay}::wide]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies.wide
  (self : seed_engine.relay.Relay) (p : seed_engine.program.Public) :
  Result (Slice Std.U64)
  := do
  seed_engine.relay.Relay.public_wide self p

/-- Trait implementation: [frazil_robust::batch::{impl frazil_robust::batch::Replies for seed_engine::relay::Relay}]
    Source: 'frazil-robust/src/batch.rs' -/
@[reducible]
def _root_.frazil_robust.seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies : batch.Replies
  seed_engine.relay.Relay := {
  wide := seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies.wide
  bits := seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies.bits
}

/-- [frazil_robust::batch::{impl core::clone::Clone for frazil_robust::batch::Row}::clone]:
    Source: 'frazil-robust/src/batch.rs' -/
def _root_.frazil_robust.batch.Row.Insts.CoreCloneClone.clone
  (self : batch.Row) : Result batch.Row := do
  ok self

/-- Trait implementation: [frazil_robust::batch::{impl core::clone::Clone for frazil_robust::batch::Row}]
    Source: 'frazil-robust/src/batch.rs' -/
@[reducible]
def _root_.frazil_robust.batch.Row.Insts.CoreCloneClone : core.clone.Clone batch.Row := {
  clone := batch.Row.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::batch::{impl core::marker::Copy for frazil_robust::batch::Row}]
    Source: 'frazil-robust/src/batch.rs' -/
@[reducible]
def _root_.frazil_robust.batch.Row.Insts.CoreMarkerCopy : core.marker.Copy batch.Row := {
  cloneInst := batch.Row.Insts.CoreCloneClone
}

end frazil_robust
