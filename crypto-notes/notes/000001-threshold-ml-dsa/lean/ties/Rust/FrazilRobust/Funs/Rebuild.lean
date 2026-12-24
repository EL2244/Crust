-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Batch
import Rust.FrazilRobust.Funs.Draw
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Story
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::put_described]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.put_described
  (self : ahead.Ahead) (attempt : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref self.nonces
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option
      ahead.Nonce)) s attempt
  match o with
  | none => ok out
  | some o1 =>
    match o1 with
    | none => ok out
    | some n =>
      let s1 := alloc.vec.Vec.deref n.described
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::described]: loop body 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.ahead.Ahead.described_loop.body
  (self : ahead.Ahead) (these : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize these i
    let out1 ← ahead.Ahead.put_described self i1 out
    ok (cont (iter1, out1))

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::described]: loop 0:
    Source: 'frazil-robust/src/ahead.rs' -/
@[rust_loop]
def _root_.frazil_robust.ahead.Ahead.described_loop
  (iter : core.ops.range.Range Std.Usize) (self : ahead.Ahead)
  (these : Slice Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.Ahead.described_loop.body self these iter1
      out1)
    (iter, out)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::described]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.described
  (self : ahead.Ahead) (these : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len these
  ahead.Ahead.described_loop { start := 0#usize, «end» := i } self these
    (alloc.vec.Vec.new Std.U8)

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::describes]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.describes
  (self : ahead.Ahead) (attempt : Std.Usize) (text : Slice Std.U8) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.nonces
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option
      ahead.Nonce)) s attempt
  match o with
  | none => ok false
  | some o1 =>
    match o1 with
    | none => ok false
    | some n =>
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          n.described ()
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 text

/-- [frazil_robust::ahead::{frazil_robust::ahead::Ahead}::nonce]:
    Source: 'frazil-robust/src/ahead.rs' -/
def _root_.frazil_robust.ahead.Ahead.nonce
  (self : ahead.Ahead) (attempt : Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
    seed_engine.Abort)
  := do
  let s := alloc.vec.Vec.deref self.nonces
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option
      ahead.Nonce)) s attempt
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some o1 =>
    match o1 with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some n =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) n.x
      let s1 := alloc.vec.Vec.deref v
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
      let z ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
      ok (core.result.Result.Ok z)

/-- [frazil_robust::rebuild::nonce_told]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.nonce_told_loop.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (zeros : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done zeros)
  | some i =>
    let i1 ← lift (UScalar.cast_fromBool .Usize (i > 4#usize))
    let i2 ← Array.index_usize frazil.profile.PLACES i1
    let i3 ← m * i2
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
    let zeros1 ← alloc.vec.Vec.push zeros v
    ok (cont (iter1, zeros1))

/-- [frazil_robust::rebuild::nonce_told]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.nonce_told_loop
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize)
  (zeros : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, zeros1) => rebuild.nonce_told_loop.body m iter1 zeros1)
    (iter, zeros)

/-- [frazil_robust::rebuild::nonce_told]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.nonce_told
  (m : Std.Usize) (described : Slice Std.U8) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
    seed_engine.Abort)
  := do
  let zeros ←
    rebuild.nonce_told_loop { start := 0#usize, «end» := 11#usize } m
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
  let s := alloc.vec.Vec.deref zeros
  batch.nonce m described s

/-- [frazil_robust::rebuild::subtract]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.subtract_loop.body
  (y : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i ← Slice.index_usize x k
    let i1 ← Slice.index_usize y k
    let i2 ← lift (core.num.U64.wrapping_sub i i1)
    let s ← Slice.update x k i2
    ok (cont (iter1, s))

/-- [frazil_robust::rebuild::subtract]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.subtract_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => rebuild.subtract_loop.body y iter1 x1)
    (iter, x)

/-- [frazil_robust::rebuild::subtract]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.subtract
  (x : Slice Std.U64) (y : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  rebuild.subtract_loop { start := 0#usize, «end» := i } x y

/-- [frazil_robust::rebuild::recalled]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.recalled
  (memory : Option ahead.Ahead) (attempt : Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
    seed_engine.Abort)
  := do
  match memory with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some ahead1 => ahead.Ahead.nonce ahead1 attempt

/-- [frazil_robust::rebuild::take_run]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.take_run
  (drawn : seed_engine.store.Data)
  (rho : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (seed_engine.store.Data × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  match drawn with
  | seed_engine.store.Data.None => ok (seed_engine.store.Data.None, rho)
  | seed_engine.store.Data.Words _ => ok (drawn, rho)
  | seed_engine.store.Data.Residues _ => ok (drawn, rho)
  | seed_engine.store.Data.K _ => ok (drawn, rho)
  | seed_engine.store.Data.F _ => ok (drawn, rho)
  | seed_engine.store.Data.Wide x =>
    let (v, x1) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) x
    let rho1 ← alloc.vec.Vec.push rho v
    ok (seed_engine.store.Data.Wide x1, rho1)
  | seed_engine.store.Data.L _ => ok (drawn, rho)
  | seed_engine.store.Data.Six _ => ok (drawn, rho)
  | seed_engine.store.Data.P _ => ok (drawn, rho)
  | seed_engine.store.Data.Large _ => ok (drawn, rho)

/-- [frazil_robust::rebuild::formed]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.formed_loop.body
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (drawn : Slice seed_engine.store.Data)
  (rho : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.store.Data) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) ((Slice
    seed_engine.store.Data) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (drawn, rho))
  | some i =>
    let i1 ← «from» + i
    let (d, index_mut_back) ← Slice.index_mut_usize drawn i1
    let (d1, rho1) ← rebuild.take_run d rho
    let s := index_mut_back d1
    ok (cont (iter1, s, rho1))

/-- [frazil_robust::rebuild::formed]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.formed_loop
  (iter : core.ops.range.Range Std.Usize)
  (drawn : Slice seed_engine.store.Data) («from» : Std.Usize)
  (rho : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((Slice seed_engine.store.Data) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)))
  := do
  loop
    (fun (iter1, drawn1, rho1) => rebuild.formed_loop.body «from» iter1 drawn1
      rho1)
    (iter, drawn, rho)

/-- [frazil_robust::rebuild::formed]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.formed
  (m : Std.Usize) (text : Slice Std.U8) (drawn : Slice seed_engine.store.Data)
  («from» : Std.Usize) :
  Result ((core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
    seed_engine.Abort) × (Slice seed_engine.store.Data))
  := do
  let rho := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) 11#usize
  let (drawn1, rho1) ←
    rebuild.formed_loop { start := 0#usize, «end» := 11#usize } drawn «from»
      rho
  let s := alloc.vec.Vec.deref rho1
  let out ← batch.nonce m text s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) rho1
  ok (out, drawn1)

/-- [frazil_robust::rebuild::part]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.part
  (p : (Std.Usize × (Slice Std.U8)))
  (t : ((Option ahead.Ahead) × Std.Usize × Bool))
  (drawn : Slice seed_engine.store.Data) («from» : Std.Usize) :
  Result ((core.result.Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
    seed_engine.Abort) × (Slice seed_engine.store.Data))
  := do
  let (m, text) := p
  let (memory, attempt, known) := t
  if known
  then
    let r ← rebuild.recalled memory attempt
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) val
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let r1 ← rebuild.nonce_told m text
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) val1
        let s1 := alloc.vec.Vec.deref v1
        let s2 ← rebuild.subtract s s1
        let v2 := deref_mut_back1 s2
        let val2 := deref_mut_back v2
        ok (core.result.Result.Ok val2, drawn)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r2, drawn)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r1, drawn)
  else
    let (r, drawn1) ← rebuild.formed m text drawn «from»
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) val
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let r1 ← rebuild.nonce_told m text
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) val1
        let s1 := alloc.vec.Vec.deref v1
        let s2 ← rebuild.subtract s s1
        let v2 := deref_mut_back1 s2
        let val2 := deref_mut_back v2
        ok (core.result.Result.Ok val2, drawn1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r2, drawn1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r1, drawn1)

/-- [frazil_robust::rebuild::knows]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.knows
  (memory : Option ahead.Ahead) (rid : Array Std.U8 64#usize)
  (attempt : Std.Usize) (text : Slice Std.U8) :
  Result Bool
  := do
  match memory with
  | none => ok false
  | some ahead1 =>
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
        ahead1.source.rid rid
    if b
    then ahead.Ahead.describes ahead1 attempt text
    else ok false

/-- [frazil_robust::rebuild::nonces]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.nonces_loop0.body
  (source : items.Source) (memory : Option ahead.Ahead)
  (attempts : Slice Std.Usize) (described : Slice Std.U8)
  (layout : batch.Layout) (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (known : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize)) × (alloc.vec.Vec Bool))
    (items.Source × (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize ×
    Std.Usize)) × (alloc.vec.Vec Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (source, runs, known))
  | some i =>
    let i1 ← Slice.index_usize attempts i
    let i2 ← batch.DESCRIBED
    let i3 ← i2 * i
    let i4 ← i + 1#usize
    let i5 ← batch.DESCRIBED
    let i6 ← i5 * i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) described { start := i3, «end» := i6 }
    let b ← rebuild.knows memory source.rid i1 s
    let known1 ← alloc.vec.Vec.push known b
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) known1 i
    if b1
    then ok (cont (iter1, runs, known1))
    else
      let i7 ← Slice.index_usize attempts i
      let v ← batch.Layout.reads layout source i7
      let s1 := alloc.vec.Vec.deref v
      let runs1 ←
        alloc.vec.Vec.extend_from_slice (BuiltinClone (seed_engine.program.Wire
          × Std.Usize × Std.Usize)) runs s1
      ok (cont (iter1, runs1, known1))

/-- [frazil_robust::rebuild::nonces]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.nonces_loop0
  (iter : core.ops.range.Range Std.Usize) (source : items.Source)
  (memory : Option ahead.Ahead) (attempts : Slice Std.Usize)
  (described : Slice Std.U8) (layout : batch.Layout)
  (runs : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (known : alloc.vec.Vec Bool) :
  Result (items.Source × (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize ×
    Std.Usize)) × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (iter1, runs1, known1) => rebuild.nonces_loop0.body source memory
      attempts described layout iter1 runs1 known1)
    (iter, runs, known)

/-- [frazil_robust::rebuild::nonces]: loop body 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.nonces_loop1.body
  (memory : Option ahead.Ahead) (attempts : Slice Std.Usize)
  (described : Slice Std.U8) (m : Std.Usize) (known : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (drawn : alloc.vec.Vec seed_engine.store.Data) («from» : Std.Usize)
  (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) × (alloc.vec.Vec
    seed_engine.store.Data) × Std.Usize × (Option seed_engine.Abort))
    ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) × (Option
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fault))
  | some i =>
    let b := core.option.Option.is_none fault
    if b
    then
      let i1 ← batch.DESCRIBED
      let i2 ← i1 * i
      let i3 ← i + 1#usize
      let i4 ← batch.DESCRIBED
      let i5 ← i4 * i3
      let text ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) described
          { start := i2, «end» := i5 }
      let i6 ← Slice.index_usize attempts i
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) known
          i
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut drawn)
      let (r, s1) ← rebuild.part (m, text) (memory, i6, b1) s «from»
      let (out1, fault1) ←
        match r with
        | core.result.Result.Ok x =>
          do
          let out2 ← alloc.vec.Vec.push out x
          ok (out2, fault)
        | core.result.Result.Err why => ok (out, some why)
      let b2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) known
          i
      let i7 ← lift (UScalar.cast_fromBool .Usize (¬ b2))
      let i8 ← 11#usize * i7
      let from1 ← «from» + i8
      let drawn1 := deref_mut_back s1
      ok (cont (iter1, out1, drawn1, from1, fault1))
    else ok (cont (iter1, out, drawn, «from», fault))

/-- [frazil_robust::rebuild::nonces]: loop 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.nonces_loop1
  (iter : core.ops.range.Range Std.Usize) (memory : Option ahead.Ahead)
  (attempts : Slice Std.Usize) (described : Slice Std.U8)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  (m : Std.Usize) (known : alloc.vec.Vec Bool)
  (drawn : alloc.vec.Vec seed_engine.store.Data) («from» : Std.Usize)
  (fault : Option seed_engine.Abort) :
  Result ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) × (Option
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, drawn1, from1, fault1) => rebuild.nonces_loop1.body
      memory attempts described m known iter1 out1 drawn1 from1 fault1)
    (iter, out, drawn, «from», fault)

/-- [frazil_robust::rebuild::nonces]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.nonces
  (p : (frazil.key.Share × seed_engine.keys.Keys)) (source : items.Source)
  (p1 : ((Slice Std.Usize) × (Slice Std.U8))) (memory : Option ahead.Ahead) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U64))) seed_engine.Abort)
  := do
  let (share, keys) := p
  let (attempts, described) := p1
  let g ← frazil.key.Share.impl.group share
  let r ← batch.Layout.new g.profile keys.terms source
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (layout, plan) := val
    let i := Slice.len attempts
    let out :=
      alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec Std.U64)) i
    let s ← seed_engine.keys.Terms.small keys.terms
    let i1 := Slice.len described
    let i2 := Slice.len attempts
    let i3 ← batch.DESCRIBED
    let i4 ← i3 * i2
    if i1 != i4
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i5 := Slice.len attempts
      let known := alloc.vec.Vec.with_capacity Bool i5
      let i6 := Slice.len attempts
      let (source1, runs, known1) ←
        rebuild.nonces_loop0 { start := 0#usize, «end» := i6 } source memory
          attempts described layout (alloc.vec.Vec.new
          (seed_engine.program.Wire × Std.Usize × Std.Usize)) known
      let m ← seed_engine.firm.mirror.Mirror.holder plan
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ source1.rid ]))
      let s2 := alloc.vec.Vec.deref runs
      let o ← seed_engine.firm.mirror.Mirror.runs m keys s1 s2
      match o with
      | none => ok (core.result.Result.Err seed_engine.Abort.Order)
      | some drawn =>
        let i7 := Slice.len attempts
        let (out1, fault) ←
          rebuild.nonces_loop1 { start := 0#usize, «end» := i7 } memory
            attempts described out s.m known1 drawn 0#usize none
        match fault with
        | none => ok (core.result.Result.Ok out1)
        | some why => ok (core.result.Result.Err why)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::over_p]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.Masks.over_p_loop.body
  (self : rebuild.Masks) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.large.Six) seed_engine.large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i1 ← 6#usize * i
    let i2 ← i1 + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        self.sums i2
    let i4 ← seed_engine.large.reduce_long i3
    let a ← Array.update out c i4
    ok (cont (iter1, a))

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::over_p]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.Masks.over_p_loop
  (iter : core.ops.range.Range Std.Usize) (self : rebuild.Masks)
  (i : Std.Usize) (out : seed_engine.large.Six) :
  Result seed_engine.large.Six
  := do
  loop
    (fun (iter1, out1) => rebuild.Masks.over_p_loop.body self i iter1 out1)
    (iter, out)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::over_p]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.Masks.over_p
  (self : rebuild.Masks) (i : Std.Usize) : Result seed_engine.large.Six := do
  let out ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
  rebuild.Masks.over_p_loop { start := 0#usize, «end» := 6#usize } self i out

/-- [frazil_robust::rebuild::add_sums]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.add_sums_loop.body
  (p : Array Std.U64 6#usize) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U128))
    (Slice Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let i ← Slice.index_usize sums c
    let i1 ← Array.index_usize p c
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← lift (UScalar.cast .U128 weight)
    let i4 ← lift (core.num.U128.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U128.wrapping_add i i4)
    let s ← Slice.update sums c i5
    ok (cont (iter1, s))

/-- [frazil_robust::rebuild::add_sums]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.add_sums_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U128)
  (p : Array Std.U64 6#usize) (weight : Std.U64) :
  Result (Slice Std.U128)
  := do
  loop
    (fun (iter1, sums1) => rebuild.add_sums_loop.body p weight iter1 sums1)
    (iter, sums)

/-- [frazil_robust::rebuild::add_sums]:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[reducible]
def _root_.frazil_robust.rebuild.add_sums
  (sums : Slice Std.U128) (p : Array Std.U64 6#usize) (weight : Std.U64) :
  Result (Slice Std.U128)
  := do
  rebuild.add_sums_loop { start := 0#usize, «end» := 6#usize } sums p weight

/-- [frazil_robust::rebuild::add_planes]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.add_planes_loop.body
  (small : Std.U8) (k : seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (planes : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← small >>> c
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let k1 ← Slice.index_usize planes c
      let k2 ← seed_engine.k.K.plus k1 k
      let s ← Slice.update planes c k2
      ok (cont (iter1, s))
    else ok (cont (iter1, planes))

/-- [frazil_robust::rebuild::add_planes]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.add_planes_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice seed_engine.k.K)
  (small : Std.U8) (k : seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, planes1) => rebuild.add_planes_loop.body small k iter1
      planes1)
    (iter, planes)

/-- [frazil_robust::rebuild::add_planes]:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[reducible]
def _root_.frazil_robust.rebuild.add_planes
  (planes : Slice seed_engine.k.K) (m : Std.Usize) (small : Std.U8)
  (k : seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  rebuild.add_planes_loop { start := 0#usize, «end» := m } planes small k

/-- [frazil_robust::rebuild::add_six]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.add_six_loop.body
  (x : Slice Std.U64) (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (p : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some c =>
    let term ←
      if add
      then Slice.index_usize x c
      else
        do
        let i ← Slice.index_usize x c
        let i1 ← seed_engine.large.P
        ok (core.num.U64.wrapping_sub i1 i)
    let i ← Array.index_usize p c
    let i1 ← lift (core.num.U64.wrapping_add i term)
    let a ← Array.update p c i1
    ok (cont (iter1, a))

/-- [frazil_robust::rebuild::add_six]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.add_six_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U64 6#usize)
  (x : Slice Std.U64) (add : Bool) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, p1) => rebuild.add_six_loop.body x add iter1 p1)
    (iter, p)

/-- [frazil_robust::rebuild::add_six]:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[reducible]
def _root_.frazil_robust.rebuild.add_six
  (p : Array Std.U64 6#usize) (x : Slice Std.U64) (add : Bool) :
  Result (Array Std.U64 6#usize)
  := do
  rebuild.add_six_loop { start := 0#usize, «end» := 6#usize } p x add

/-- [frazil_robust::rebuild::add_pieces]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.add_pieces_loop.body
  (j : Std.Usize) (others : Slice Std.Usize) (words : Slice Std.U64)
  (place : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (k : seed_engine.k.K) (p : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K ×
    (Array Std.U64 6#usize)) (seed_engine.k.K × (Array Std.U64 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k, p))
  | some o1 =>
    let i ← 32#usize * j
    let i1 ← Slice.index_usize others o1
    let i2 ← i + i1
    let i3 ← Slice.index_usize place i2
    let i4 ← 10#usize * i3
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) words
        { start := i4 }
    let x ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := 10#usize }
    let i5 ← Slice.index_usize x 0#usize
    let i6 ← Slice.index_usize x 1#usize
    let i7 ← Slice.index_usize x 2#usize
    let i8 ← Slice.index_usize x 3#usize
    let k1 ← seed_engine.k.K.plus k (Array.make 4#usize [ i5, i6, i7, i8 ])
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := 4#usize }
    let i9 ← Slice.index_usize others o1
    let p1 ← rebuild.add_six p s1 (j < i9)
    ok (cont (iter1, k1, p1))

/-- [frazil_robust::rebuild::add_pieces]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.add_pieces_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  (others : Slice Std.Usize) (k : seed_engine.k.K) (p : Array Std.U64 6#usize)
  (words : Slice Std.U64) (place : Slice Std.Usize) :
  Result (seed_engine.k.K × (Array Std.U64 6#usize))
  := do
  loop
    (fun (iter1, k1, p1) => rebuild.add_pieces_loop.body j others words place
      iter1 k1 p1)
    (iter, k, p)

/-- [frazil_robust::rebuild::add_pieces]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.add_pieces
  (p : ((Slice Std.U64) × (Slice Std.Usize))) (j : Std.Usize)
  (others : Slice Std.Usize) (k : seed_engine.k.K) (p1 : Array Std.U64 6#usize)
  :
  Result (seed_engine.k.K × (Array Std.U64 6#usize))
  := do
  let (words, place) := p
  let i := Slice.len others
  rebuild.add_pieces_loop { start := 0#usize, «end» := i } j others k p1 words
    place

/-- [frazil_robust::rebuild::weights]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.weights_loop.body
  (e : seed_engine.small.Small) (factors : Slice (Std.U8 × Std.U64))
  (inside : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (small : Std.U8) (weight : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 × Std.U64)
    (Std.U8 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (small, weight))
  | some u =>
    let i ← Slice.index_usize inside u
    let (i1, i2) ← Slice.index_usize factors i
    let small1 ← seed_engine.small.Small.mul e small i1
    let weight1 ← seed_engine.large.mul weight i2
    ok (cont (iter1, small1, weight1))

/-- [frazil_robust::rebuild::weights]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.weights_loop
  (iter : core.ops.range.Range Std.Usize) (e : seed_engine.small.Small)
  (factors : Slice (Std.U8 × Std.U64)) (inside : Slice Std.Usize)
  (small : Std.U8) (weight : Std.U64) :
  Result (Std.U8 × Std.U64)
  := do
  loop
    (fun (iter1, small1, weight1) => rebuild.weights_loop.body e factors inside
      iter1 small1 weight1)
    (iter, small, weight)

/-- [frazil_robust::rebuild::weights]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.weights
  (e : seed_engine.small.Small) (factors : Slice (Std.U8 × Std.U64))
  (inside : Slice Std.Usize) :
  Result (Std.U8 × Std.U64)
  := do
  let i := Slice.len inside
  rebuild.weights_loop { start := 0#usize, «end» := i } e factors inside 1#u8
    1#u64

/-- [frazil_robust::rebuild::outside]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.outside
  (signers : Std.U32) (set : Std.U32) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← set >>> j
  let i1 ← lift (i &&& 1#u32)
  if i1 = 0#u32
  then
    let i2 ← lift (~~~ set)
    let i3 ← lift (signers &&& i2)
    let i4 ← 1#u32 <<< j
    let i5 ← lift (~~~ i4)
    let i6 ← lift (i3 &&& i5)
    seed_engine.program.members i6
  else ok (alloc.vec.Vec.new Std.Usize)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::add]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.Masks.add
  (self : rebuild.Masks) (p : (Std.U32 × (Slice Std.Usize)))
  (p1 : (Std.Usize × Std.Usize)) :
  Result rebuild.Masks
  := do
  let (set, inside) := p
  let (i, j) := p1
  let k ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) seed_engine.k.K.ZERO
  let a := Array.repeat 6#usize 0#u64
  let p2 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 6#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a
  let others ← rebuild.outside self.signers set j
  let i1 ← i * self.n
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Std.U8
      × Std.U64)) self.factors { start := i1 }
  let (small, weight) ← rebuild.weights self.e s inside
  let s1 := alloc.vec.Vec.deref self.words
  let s2 := alloc.vec.Vec.deref self.place
  let s3 := alloc.vec.Vec.deref others
  let (k1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k
  let (a1, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 6#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) p2
  let (k2, a2) ← rebuild.add_pieces (s1, s2) j s3 k1 a1
  let i2 ← 8#usize * i
  let i3 ← i + 1#usize
  let i4 ← 8#usize * i3
  let (s4, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      seed_engine.k.K) self.planes { start := i2, «end» := i4 }
  let k3 := deref_mut_back k2
  let k4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k3
  let s5 ← rebuild.add_planes s4 self.e.m small k4
  let i5 ← 6#usize * i
  let i6 ← i + 1#usize
  let i7 ← 6#usize * i6
  let (s6, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U128) self.sums { start := i5, «end» := i7 }
  let p3 := deref_mut_back1 a2
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      6#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) p3
  let s7 ← rebuild.add_sums s6 a3 weight
  let v := index_mut_back s5
  let v1 := index_mut_back1 s7
  ok { self with planes := v, sums := v1 }

/-- [frazil_robust::rebuild::mend]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.mend_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some c =>
    let i ← Slice.index_usize x c
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← seed_engine.large.reduce i1
    let s ← Slice.update x c i2
    ok (cont (iter1, s))

/-- [frazil_robust::rebuild::mend]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.mend_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => rebuild.mend_loop.body iter1 x1)
    (iter, x)

/-- [frazil_robust::rebuild::mend]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.mend
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) (block : Std.Usize)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← seed_engine.large.ROOM
  let x1 ← frazil.sources.mend pieces «at» block x i
  let i1 := Slice.len x1
  rebuild.mend_loop { start := 0#usize, «end» := i1 } x1

/-- [frazil_robust::rebuild::MOST]
    Source: 'frazil-robust/src/rebuild.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rebuild.MOST : Result Std.Usize := 1#usize <<< 14#i32

/-- [frazil_robust::rebuild::SPAN]
    Source: 'frazil-robust/src/rebuild.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rebuild.SPAN : Result Std.Usize := rebuild.MOST

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::add_set]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.Masks.add_set_loop0.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some r =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v r
    let i1 ← i + 2#usize
    let i2 ← 10#usize * r
    let i3 ← i2 + 4#usize
    let i4 ← r + 1#usize
    let i5 ← 10#usize * i4
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) v1 { start := i3, «end» := i5 }
    let s1 ← rebuild.mend pieces «at» i1 s
    let v2 := index_mut_back s1
    ok (cont (iter1, v2))

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::add_set]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.Masks.add_set_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (v1 : alloc.vec.Vec Std.U64)
  (pieces : seed_engine.pieces.Pieces) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v2) => rebuild.Masks.add_set_loop0.body v pieces «at» iter1
      v2)
    (iter, v1)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::add_set]: loop body 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.Masks.add_set_loop1.body
  (provers : Slice Std.Usize) (set : Std.U32)
  (inside : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : rebuild.Masks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rebuild.Masks)
    rebuild.Masks)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let s := alloc.vec.Vec.deref inside
    let i1 ← Slice.index_usize provers i
    let self1 ← rebuild.Masks.add self (set, s) (i, i1)
    ok (cont (iter1, self1))

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::add_set]: loop 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.Masks.add_set_loop1
  (iter : core.ops.range.Range Std.Usize) (self : rebuild.Masks)
  (provers : Slice Std.Usize) (set : Std.U32)
  (inside : alloc.vec.Vec Std.Usize) :
  Result rebuild.Masks
  := do
  loop
    (fun (iter1, self1) => rebuild.Masks.add_set_loop1.body provers set inside
      iter1 self1)
    (iter, self)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::add_set]: loop body 2:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.Masks.add_set_loop2.body
  (iter : core.ops.range.Range Std.Usize) (self : rebuild.Masks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rebuild.Masks)
    rebuild.Masks)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128)
        self.sums i
    let i2 ← seed_engine.large.reduce_long i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        self.sums i
    let i3 ← lift (UScalar.cast .U128 i2)
    let v := index_mut_back i3
    ok (cont (iter1, { self with sums := v }))

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::add_set]: loop 2:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.Masks.add_set_loop2
  (iter : core.ops.range.Range Std.Usize) (self : rebuild.Masks) :
  Result rebuild.Masks
  := do
  loop
    (fun (iter1, self1) => rebuild.Masks.add_set_loop2.body iter1 self1)
    (iter, self)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::add_set]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.Masks.add_set
  (self : rebuild.Masks) (pieces : seed_engine.pieces.Pieces)
  («at» : Std.Usize) (provers : Slice Std.Usize) :
  Result (rebuild.Masks × seed_engine.pieces.Pieces)
  := do
  let s ← seed_engine.pieces.Pieces.impl.sets pieces
  let set ← Slice.index_usize s «at»
  let inside ← seed_engine.program.members set
  let s1 := alloc.vec.Vec.deref self.runs
  let (pieces1, v) ← seed_engine.pieces.Pieces.read pieces «at» s1 self.words
  let i := alloc.vec.Vec.len self.runs
  let v1 ←
    rebuild.Masks.add_set_loop0 { start := 0#usize, «end» := i } self.runs v
      pieces1 «at»
  let i1 := Slice.len provers
  let self1 ←
    rebuild.Masks.add_set_loop1 { start := 0#usize, «end» := i1 }
      { self with words := v1 } provers set inside
  let i2 ← «at» + 1#usize
  let i3 ← rebuild.SPAN
  let b ← core.num.Usize.is_multiple_of i2 i3
  let (self2, i4) ←
    if b
    then let i5 := alloc.vec.Vec.len self1.sums
         ok (self1, i5)
    else ok (self1, 0#usize)
  let self3 ←
    rebuild.Masks.add_set_loop2 { start := 0#usize, «end» := i4 } self2
  ok (self3, pieces1)

/-- [frazil_robust::rebuild::factors]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.factors_loop.body
  (keys : seed_engine.keys.Keys) (i : Std.Usize) (provers : Slice Std.Usize)
  (e : seed_engine.small.Small) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.U8 × Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × Std.U64))) (alloc.vec.Vec (Std.U8 × Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← i1 / i
    let j ← Slice.index_usize provers i2
    let u ← i1 % i
    let i3 ← lift (UScalar.cast .U64 j)
    let i4 ← lift (UScalar.cast .U64 u)
    let i5 ← seed_engine.large.sub i3 i4
    let under ← seed_engine.large.inverse i5
    let small ←
      if u = j
      then ok 0#u8
      else
        do
        let i6 ← 1#u32 <<< u
        let i7 ← lift (UScalar.cast .U8 j)
        let i8 ← i7 + 1#u8
        seed_engine.small.Small.phi_at e i6 keys.me i8
    let i6 ← lift (UScalar.cast .U64 keys.me)
    let i7 ← lift (UScalar.cast .U64 u)
    let i8 ← seed_engine.large.sub i6 i7
    let i9 ← seed_engine.large.mul i8 under
    let out1 ← alloc.vec.Vec.push out (small, i9)
    ok (cont (iter1, out1))

/-- [frazil_robust::rebuild::factors]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.factors_loop
  (keys : seed_engine.keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (provers : Slice Std.Usize) (e : seed_engine.small.Small)
  (out : alloc.vec.Vec (Std.U8 × Std.U64)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U64))
  := do
  loop
    (fun (iter1, out1) => rebuild.factors_loop.body keys i provers e iter1
      out1)
    (iter, out)

/-- [frazil_robust::rebuild::factors]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.factors
  (keys : seed_engine.keys.Keys) (provers : Slice Std.Usize) :
  Result (alloc.vec.Vec (Std.U8 × Std.U64))
  := do
  let e ← seed_engine.keys.Terms.small keys.terms
  let i := Slice.len provers
  let i1 ← i * keys.terms.n
  rebuild.factors_loop keys { start := 0#usize, «end» := i1 } keys.terms.n
    provers e (alloc.vec.Vec.new (Std.U8 × Std.U64))

/-- [frazil_robust::rebuild::pair_up]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.pair_up_loop.body
  (all : Slice Std.Usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (place : Slice Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (Slice Std.Usize)) ((alloc.vec.Vec (Std.Usize ×
    Std.Usize)) × (Slice Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (runs, place))
  | some b =>
    let i := alloc.vec.Vec.len runs
    let i1 := alloc.vec.Vec.len runs
    let i2 ← Slice.index_usize all a
    let i3 ← 32#usize * i2
    let i4 ← Slice.index_usize all b
    let i5 ← i3 + i4
    let place1 ← Slice.update place i5 i
    let i6 ← Slice.index_usize all b
    let i7 ← 32#usize * i6
    let i8 ← Slice.index_usize all a
    let i9 ← i7 + i8
    let s ← Slice.update place1 i9 i1
    let i10 ← Slice.index_usize all a
    let i11 ← Slice.index_usize all b
    let w ← story.Quarrel.mask i10 i11 0#usize
    let runs1 ← alloc.vec.Vec.push runs (w.block, 5#usize)
    ok (cont (iter1, runs1, s))

/-- [frazil_robust::rebuild::pair_up]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.pair_up_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (a : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (place : Slice Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Slice Std.Usize))
  := do
  loop
    (fun (iter1, runs1, place1) => rebuild.pair_up_loop.body all a iter1 runs1
      place1)
    (iter, runs, place)

/-- [frazil_robust::rebuild::pair_up]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.pair_up
  (all : Slice Std.Usize) (a : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (place : Slice Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Slice Std.Usize))
  := do
  let i ← a + 1#usize
  let i1 := Slice.len all
  rebuild.pair_up_loop { start := i, «end» := i1 } all a runs place

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::new]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.Masks.new_loop.body
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (place : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (runs, place))
  | some a =>
    let s := alloc.vec.Vec.deref all
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut place)
    let (runs1, s2) ← rebuild.pair_up s a runs s1
    let place1 := deref_mut_back s2
    ok (cont (iter1, runs1, place1))

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::new]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.Masks.new_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (place : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, runs1, place1) => rebuild.Masks.new_loop.body all iter1 runs1
      place1)
    (iter, runs, place)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Masks}::new]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.Masks.new
  (keys : seed_engine.keys.Keys) (signers : Std.U32)
  (provers : Slice Std.Usize) :
  Result rebuild.Masks
  := do
  let all ← seed_engine.program.members signers
  let i ← 32#usize * 32#usize
  let place ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
  let i1 := alloc.vec.Vec.len all
  let (runs, place1) ←
    rebuild.Masks.new_loop { start := 0#usize, «end» := i1 } all
      (alloc.vec.Vec.new (Std.Usize × Std.Usize)) place
  let factors ← rebuild.factors keys provers
  let i2 := alloc.vec.Vec.len runs
  let i3 ← 10#usize * i2
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let i4 := Slice.len provers
  let i5 ← 8#usize * i4
  let planes ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i5
  let i6 := Slice.len provers
  let i7 ← 6#usize * i6
  let sums ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i7
  let s ← seed_engine.keys.Terms.small keys.terms
  ok
    {
      e := s,
      n := keys.terms.n,
      signers,
      runs,
      place := place1,
      factors,
      words,
      planes,
      sums
    }

/-- [frazil_robust::rebuild::{impl core::ops::drop::Drop for frazil_robust::rebuild::Masks}::drop]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.Masks.Insts.CoreOpsDropDrop.drop
  (self : rebuild.Masks) : Result rebuild.Masks := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.words
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.planes
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.sums
  ok { self with words := v, planes := v1, sums := v2 }

/-- [frazil_robust::rebuild::masks]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.masks_loop0.body
  (provers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : rebuild.Masks) (pieces : seed_engine.pieces.Pieces) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × rebuild.Masks ×
    seed_engine.pieces.Pieces) rebuild.Masks)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some «at» =>
    let (all1, pieces1) ← rebuild.Masks.add_set all pieces «at» provers
    ok (cont (iter1, all1, pieces1))

/-- [frazil_robust::rebuild::masks]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.masks_loop0
  (iter : core.ops.range.Range Std.Usize) (provers : Slice Std.Usize)
  (all : rebuild.Masks) (pieces : seed_engine.pieces.Pieces) :
  Result rebuild.Masks
  := do
  loop
    (fun (iter1, all1, pieces1) => rebuild.masks_loop0.body provers iter1 all1
      pieces1)
    (iter, all, pieces)

/-- [frazil_robust::rebuild::masks]: loop body 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.masks_loop1.body
  (s : seed_engine.small.Small) (i : Std.Usize) (i1 : Std.U32)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Std.U8 × Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec seed_engine.k.K) (v5 : alloc.vec.Vec Std.U128)
  (z : Array seed_engine.k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (k : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  (p : zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec seed_engine.k.K)) × (zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.large.Six))) ((zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.k.K)) × (zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.large.Six))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k, p))
  | some i2 =>
    let (v6, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) k
    let s1 ← lift (Array.to_slice z)
    let i3 ← 8#usize * i2
    let i4 ← i2 + 1#usize
    let i5 ← 8#usize * i4
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.k.K) v4 { start := i3, «end» := i5 }
    let k1 ← seed_engine.k.K.dot s1 s2
    let v7 ← alloc.vec.Vec.push v6 k1
    let (v8, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes)) p
    let s3 ←
      rebuild.Masks.over_p
        {
          e := s,
          n := i,
          signers := i1,
          runs := v,
          place := v1,
          factors := v2,
          words := v3,
          planes := v4,
          sums := v5
        } i2
    let v9 ← alloc.vec.Vec.push v8 s3
    let p1 := deref_mut_back1 v9
    let k2 := deref_mut_back v7
    ok (cont (iter1, k2, p1))

/-- [frazil_robust::rebuild::masks]: loop 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.masks_loop1
  (iter : core.ops.range.Range Std.Usize) (s : seed_engine.small.Small)
  (i : Std.Usize) (i1 : Std.U32) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Std.U8 × Std.U64))
  (v3 : alloc.vec.Vec Std.U64) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec Std.U128) (z : Array seed_engine.k.K 8#usize)
  (k : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  (p : zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) ×
    (zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)))
  := do
  loop
    (fun (iter1, k1, p1) => rebuild.masks_loop1.body s i i1 v v1 v2 v3 v4 v5 z
      iter1 k1 p1)
    (iter, k, p)

/-- [frazil_robust::rebuild::masks]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.masks
  (keys : seed_engine.keys.Keys) (q : story.Quarrel) (signers : Std.U32)
  (provers : Slice Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) ×
    (zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)))
  := do
  let all ← rebuild.Masks.new keys signers provers
  let a ← story.Quarrel.masks q
  let a1 ← frazil.sources.name a
  let pieces ← seed_engine.pieces.Pieces.new keys a1
  let s ← seed_engine.pieces.Pieces.impl.sets pieces
  let i := Slice.len s
  let all1 ←
    rebuild.masks_loop0 { start := 0#usize, «end» := i } provers all pieces
  let z ← seed_engine.k.K.powers all1.e
  let count := Slice.len provers
  let v := alloc.vec.Vec.with_capacity seed_engine.k.K count
  let k ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 := alloc.vec.Vec.with_capacity seed_engine.large.Six count
  let p ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes)) v1
  rebuild.masks_loop1 { start := 0#usize, «end» := count } all1.e all1.n
    all1.signers all1.runs all1.place all1.factors all1.words all1.planes
    all1.sums z k p

/-- [frazil_robust::list::embed]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.embed_loop.body
  (a : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bits : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some c =>
    let i ← lift (UScalar.cast .U64 a)
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u64)
    let a1 ←
      Array.update bits c (Array.make 4#usize [ i2, 0#u64, 0#u64, 0#u64 ] :
        Array Std.U64 4#usize)
    ok (cont (iter1, a1))

/-- [frazil_robust::list::embed]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.embed_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U8)
  (bits : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, bits1) => list.embed_loop.body a iter1 bits1)
    (iter, bits)

/-- [frazil_robust::list::embed]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.embed
  (z : Array seed_engine.k.K 8#usize) (a : Std.U8) :
  Result seed_engine.k.K
  := do
  let bits := Array.repeat 8#usize seed_engine.k.K.ZERO
  let bits1 ← list.embed_loop { start := 0#usize, «end» := 8#usize } a bits
  let s ← lift (Array.to_slice z)
  let s1 ← lift (Array.to_slice bits1)
  seed_engine.k.K.dot s s1

/-- [frazil_robust::rebuild::image]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.image_loop.body
  (planes : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (point : zeroize.Zeroizing Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    Std.U8)) (zeroize.Zeroizing Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some c =>
    let i ← Slice.index_usize planes c
    let i1 ← lift (i &&& 1#u64)
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← i2 <<< c
    let (i4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) point
    let i5 ← lift (i4 ||| i3)
    let point1 := deref_mut_back i5
    ok (cont (iter1, point1))

/-- [frazil_robust::rebuild::image]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.image_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (point : zeroize.Zeroizing Std.U8) :
  Result (zeroize.Zeroizing Std.U8)
  := do
  loop
    (fun (iter1, point1) => rebuild.image_loop.body planes iter1 point1)
    (iter, point)

/-- [frazil_robust::rebuild::image]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.image
  (z : Array seed_engine.k.K 8#usize) (planes : Slice Std.U64) :
  Result seed_engine.k.K
  := do
  let point ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) 0#u8
  let i := Slice.len planes
  let point1 ← rebuild.image_loop { start := 0#usize, «end» := i } planes point
  let i1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) point1
  list.embed z i1

/-- [frazil_robust::rebuild::among]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.among_loop.body
  (items1 : Slice (Std.Usize × Std.Usize)) (source : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (indices : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (places, indices))
  | some i =>
    let (i1, _) ← Slice.index_usize items1 i
    if i1 = source
    then
      let places1 ← alloc.vec.Vec.push places i
      let (_, i2) ← Slice.index_usize items1 i
      let indices1 ← alloc.vec.Vec.push indices i2
      ok (cont (iter1, places1, indices1))
    else ok (cont (iter1, places, indices))

/-- [frazil_robust::rebuild::among]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.among_loop
  (iter : core.ops.range.Range Std.Usize)
  (items1 : Slice (Std.Usize × Std.Usize)) (source : Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (indices : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, places1, indices1) => rebuild.among_loop.body items1 source
      iter1 places1 indices1)
    (iter, places, indices)

/-- [frazil_robust::rebuild::among]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.among
  (items1 : Slice (Std.Usize × Std.Usize)) (source : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  let i := Slice.len items1
  rebuild.among_loop { start := 0#usize, «end» := i } items1 source
    (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new Std.Usize)

/-- [frazil_robust::rebuild::put_verdicts]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.put_verdicts_loop0.body
  (source : items.Source) (cells : Slice Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (layout : batch.Layout) (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize))) (items.Source ×
    (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (source, runs))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let i2 ← items.Source.slot source i1
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Kits) layout.kits i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i4 ← Slice.index_usize cells i3
    let wire ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) k.verdicts i4
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let i6 ← i5 / source.slots
    let runs1 ← alloc.vec.Vec.push runs (wire, i6, 1#usize)
    ok (cont (iter1, runs1))

/-- [frazil_robust::rebuild::put_verdicts]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.put_verdicts_loop0
  (iter : core.ops.range.Range Std.Usize) (source : items.Source)
  (cells : Slice Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize)
  (runs : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  (layout : batch.Layout) :
  Result (items.Source × (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize ×
    Std.Usize)))
  := do
  loop
    (fun (iter1, runs1) => rebuild.put_verdicts_loop0.body source cells v v1
      layout iter1 runs1)
    (iter, runs)

/-- [frazil_robust::rebuild::put_verdicts]: loop body 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.put_verdicts_loop1.body
  (z : Array seed_engine.k.K 8#usize) (v : alloc.vec.Vec Std.Usize)
  (drawn : alloc.vec.Vec seed_engine.store.Data)
  (iter : core.ops.range.Range Std.Usize) (out : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.store.Data) drawn i
    let s ← seed_engine.store.Data.words d
    let k ← rebuild.image z s
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s1 ← Slice.update out i1 k
    ok (cont (iter1, s1))

/-- [frazil_robust::rebuild::put_verdicts]: loop 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.put_verdicts_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Array seed_engine.k.K 8#usize)
  (out : Slice seed_engine.k.K) (v : alloc.vec.Vec Std.Usize)
  (drawn : alloc.vec.Vec seed_engine.store.Data) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, out1) => rebuild.put_verdicts_loop1.body z v drawn iter1 out1)
    (iter, out)

/-- [frazil_robust::rebuild::put_verdicts]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.put_verdicts
  (p : (frazil.key.Share × seed_engine.keys.Keys))
  (p1 : (Std.Usize × items.Source))
  (p2 : ((Slice (Std.Usize × Std.Usize)) × (Slice Std.Usize)))
  (z : Array seed_engine.k.K 8#usize) (out : Slice seed_engine.k.K) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice
    seed_engine.k.K))
  := do
  let (share, keys) := p
  let (b, source) := p1
  let (kits, cells) := p2
  let (v, v1) ← rebuild.among kits b
  let b1 ← alloc.vec.Vec.is_empty Global v
  if b1
  then ok (core.result.Result.Ok (), out)
  else
    let g ← frazil.key.Share.impl.group share
    let r ← batch.Layout.new g.profile keys.terms source
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (layout, plan) := val
      let i := alloc.vec.Vec.len v
      let (source1, runs) ←
        rebuild.put_verdicts_loop0 { start := 0#usize, «end» := i } source
          cells v v1 (alloc.vec.Vec.new (seed_engine.program.Wire × Std.Usize ×
          Std.Usize)) layout
      let m ← seed_engine.firm.mirror.Mirror.holder plan
      let s ← lift (Array.to_slice (Array.make 1#usize [ source1.rid ]))
      let s1 := alloc.vec.Vec.deref runs
      let o ← seed_engine.firm.mirror.Mirror.runs m keys s s1
      match o with
      | none => ok (core.result.Result.Err seed_engine.Abort.Order, out)
      | some drawn =>
        let i1 := alloc.vec.Vec.len drawn
        let out1 ←
          rebuild.put_verdicts_loop1 { start := 0#usize, «end» := i1 } z out v
            drawn
        ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, out)

/-- [frazil_robust::rebuild::verdicts]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.verdicts_loop.body
  (sources : Slice items.Source) (kits : Slice (Std.Usize × Std.Usize))
  (cells : Slice Std.Usize) (share : frazil.key.Share)
  (t : seed_engine.keys.Terms) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : seed_engine.keys.Tag)
  (o : seed_engine.keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option seed_engine.sealed.Hedge) (z : Array seed_engine.k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec seed_engine.k.K)) × (core.result.Result Unit
    seed_engine.Abort)) ((zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (out, result))
  | some b =>
    let b1 ← core.result.Result.is_ok result
    if b1
    then
      let s ← Slice.index_usize sources b
      let (v5, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) out
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v5)
      let (result1, s2) ←
        rebuild.put_verdicts (share,
          {
            terms := t,
            me := i,
            «name» := a,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t1,
            origin := o,
            salt := a1,
            «seal» := o1
          }) (b, s) (kits, cells) z s1
      let v6 := deref_mut_back1 s2
      let out1 := deref_mut_back v6
      ok (cont (iter1, out1, result1))
    else ok (cont (iter1, out, result))

/-- [frazil_robust::rebuild::verdicts]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.verdicts_loop
  (iter : core.ops.range.Range Std.Usize) (sources : Slice items.Source)
  (kits : Slice (Std.Usize × Std.Usize)) (cells : Slice Std.Usize)
  (share : frazil.key.Share) (t : seed_engine.keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : seed_engine.keys.Tag) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (o1 : Option seed_engine.sealed.Hedge)
  (z : Array seed_engine.k.K 8#usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) ×
    (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, result1) => rebuild.verdicts_loop.body sources kits
      cells share t i a v v1 v2 v3 v4 t1 o a1 o1 z iter1 out1 result1)
    (iter, out, result)

/-- [frazil_robust::rebuild::verdicts]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.verdicts
  (p : (frazil.key.Share × seed_engine.keys.Keys))
  (sources : Slice items.Source) (kits : Slice (Std.Usize × Std.Usize))
  (cells : Slice Std.Usize) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.k.K)) seed_engine.Abort)
  := do
  let (share, keys) := p
  let s ← seed_engine.keys.Terms.small keys.terms
  let z ← seed_engine.k.K.powers s
  let i := Slice.len kits
  let v ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len sources
  let (out1, result) ←
    rebuild.verdicts_loop { start := 0#usize, «end» := i1 } sources kits cells
      share keys.terms keys.me keys.name keys.pairs keys.sets keys.seeds
      keys.crews keys.covers keys.tag keys.origin keys.salt keys.seal z out
      (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_robust::list::form]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.form_loop.body
  (c : Slice Std.I64) (cc : Slice Std.I64) (u : Slice Std.U64)
  (gamma : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 := Slice.len u
    let (weight, x) ←
      if i < i1
      then
        do
        let i2 ← Slice.index_usize c i
        let i3 ← Slice.index_usize u i
        ok (i2, i3)
      else
        do
        let i2 := Slice.len u
        let i3 ← i - i2
        let i4 ← Slice.index_usize cc i3
        let i5 := Slice.len u
        let i6 ← i - i5
        let i7 ← Slice.index_usize gamma i6
        ok (i4, i7)
    let value ←
      if weight < 0#i64
      then do
           let i2 ← seed_engine.large.P
           ok (core.num.U64.wrapping_sub i2 x)
      else ok x
    let i2 := Slice.len u
    let i3 ← lift (UScalar.cast_fromBool .U64 (i > i2))
    let twice ← 1#u64 + i3
    let i4 ← lift (UScalar.cast .U128 value)
    let i5 ← core.num.I64.unsigned_abs weight
    let i6 ← twice * i5
    let i7 ← lift (UScalar.cast .U128 i6)
    let i8 ← lift (core.num.U128.wrapping_mul i4 i7)
    let sum1 ← lift (core.num.U128.wrapping_add sum i8)
    ok (cont (iter1, sum1))

/-- [frazil_robust::list::form]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.form_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice Std.I64)
  (cc : Slice Std.I64) (u : Slice Std.U64) (gamma : Slice Std.U64)
  (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => list.form_loop.body c cc u gamma iter1 sum1)
    (iter, sum)

/-- [frazil_robust::list::form]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.form
  (c : Slice Std.I64) (cc : Slice Std.I64) (u : Slice Std.U64)
  (gamma : Slice Std.U64) :
  Result Std.U64
  := do
  let i := Slice.len u
  let i1 := Slice.len gamma
  let i2 ← i + i1
  let sum ←
    list.form_loop { start := 0#usize, «end» := i2 } c cc u gamma 0#u128
  seed_engine.large.reduce sum

/-- [frazil_robust::rebuild::add_numbers]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.add_numbers_loop0.body
  (hashes : Slice (Array Std.U8 48#usize)) (share : frazil.key.Share)
  (v : alloc.vec.Vec Std.Usize)
  (drawn : ((alloc.vec.Vec draw.OfAttempt) × (zeroize.Zeroizing (alloc.vec.Vec
  draw.OfKit)))) (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    ((Slice Std.U64) × ((alloc.vec.Vec draw.OfAttempt) × (zeroize.Zeroizing
    (alloc.vec.Vec draw.OfKit)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, drawn))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let a ← Slice.index_usize hashes i1
    let c ← moulin_core.fips.ball a
    let s ← lift (Array.to_slice c)
    let a1 ← moulin_core.pick.self_product c
    let s1 ← lift (Array.to_slice a1)
    let (v1, _) := drawn
    let oa ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        draw.OfAttempt) v1 i
    let s2 := alloc.vec.Vec.deref oa.u
    let (_, _, s3) ← frazil.key.Share.points share
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s3
        { «end» := frazil.profile.GAMMA }
    let part ← list.form s s1 s2 s4
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i3 ← Slice.index_usize out i2
    let i4 ← seed_engine.large.add i3 part
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s5 ← Slice.update out i5 i4
    ok (cont (iter1, s5))

/-- [frazil_robust::rebuild::add_numbers]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.add_numbers_loop0
  (iter : core.ops.range.Range Std.Usize)
  (hashes : Slice (Array Std.U8 48#usize)) (out : Slice Std.U64)
  (share : frazil.key.Share) (v : alloc.vec.Vec Std.Usize)
  (drawn : ((alloc.vec.Vec draw.OfAttempt) × (zeroize.Zeroizing (alloc.vec.Vec
  draw.OfKit)))) :
  Result ((Slice Std.U64) × ((alloc.vec.Vec draw.OfAttempt) ×
    (zeroize.Zeroizing (alloc.vec.Vec draw.OfKit))))
  := do
  loop
    (fun (iter1, out1) => rebuild.add_numbers_loop0.body hashes share v drawn
      iter1 out1)
    (iter, out)

/-- [frazil_robust::rebuild::add_numbers]: loop body 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.add_numbers_loop1.body
  (v : alloc.vec.Vec Std.Usize)
  (drawn : ((alloc.vec.Vec draw.OfAttempt) × (zeroize.Zeroizing (alloc.vec.Vec
  draw.OfKit)))) (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← Slice.index_usize out i1
    let (_, z) := drawn
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize draw.OfKit.Insts.ZeroizeZeroize) z
    let ok1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice draw.OfKit) v1
        i
    let i3 ← seed_engine.large.add i2 ok1.mask
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s ← Slice.update out i4 i3
    ok (cont (iter1, s))

/-- [frazil_robust::rebuild::add_numbers]: loop 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.add_numbers_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (v : alloc.vec.Vec Std.Usize)
  (drawn : ((alloc.vec.Vec draw.OfAttempt) × (zeroize.Zeroizing (alloc.vec.Vec
  draw.OfKit)))) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => rebuild.add_numbers_loop1.body v drawn iter1 out1)
    (iter, out)

/-- [frazil_robust::rebuild::add_numbers]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.add_numbers
  (p : (frazil.key.Share × seed_engine.keys.Keys))
  (p1 : (Std.Usize × items.Source))
  (p2 : ((Slice (Std.Usize × Std.Usize)) × (Slice (Std.Usize × Std.Usize))))
  (hashes : Slice (Array Std.U8 48#usize)) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let (share, keys) := p
  let (b, source) := p1
  let (attempts, kits) := p2
  let g ← frazil.key.Share.impl.group share
  let these ← rebuild.among attempts b
  let those ← rebuild.among kits b
  let (v, v1) := these
  let s := alloc.vec.Vec.deref v1
  let (v2, v3) := those
  let s1 := alloc.vec.Vec.deref v3
  let drawn ← draw.items keys g.profile (source.rid, source.slots) s s1
  let i := alloc.vec.Vec.len v
  let (out1, drawn1) ←
    rebuild.add_numbers_loop0 { start := 0#usize, «end» := i } hashes out share
      v drawn
  let i1 := alloc.vec.Vec.len v2
  rebuild.add_numbers_loop1 { start := 0#usize, «end» := i1 } out1 v2 drawn1

/-- [frazil_robust::rebuild::numbers]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.numbers_loop.body
  (sources : Slice items.Source) (hashes : Slice (Array Std.U8 48#usize))
  (share : frazil.key.Share) (keys : seed_engine.keys.Keys)
  (attempts : Slice (Std.Usize × Std.Usize))
  (kits : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let s ← Slice.index_usize sources b
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) out
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 ←
      rebuild.add_numbers (share, keys) (b, s) (attempts, kits) hashes s1
    let v1 := deref_mut_back1 s2
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [frazil_robust::rebuild::numbers]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.numbers_loop
  (iter : core.ops.range.Range Std.Usize) (sources : Slice items.Source)
  (hashes : Slice (Array Std.U8 48#usize)) (share : frazil.key.Share)
  (keys : seed_engine.keys.Keys) (attempts : Slice (Std.Usize × Std.Usize))
  (kits : Slice (Std.Usize × Std.Usize))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => rebuild.numbers_loop.body sources hashes share keys
      attempts kits iter1 out1)
    (iter, out)

/-- [frazil_robust::rebuild::numbers]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.numbers
  (p : (frazil.key.Share × seed_engine.keys.Keys))
  (sources : Slice items.Source)
  (p1 : ((Slice (Std.Usize × Std.Usize)) × (Slice (Std.Usize × Std.Usize))))
  (hashes : Slice (Array Std.U8 48#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let (share, keys) := p
  let (attempts, kits) := p1
  let i := Slice.len attempts
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len sources
  rebuild.numbers_loop { start := 0#usize, «end» := i1 } sources hashes share
    keys attempts kits out

/-- [frazil_robust::rebuild::of]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.of_loop.body
  (all : Slice (Std.Usize × frazil.sources.Want)) (source : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (wants : alloc.vec.Vec frazil.sources.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec frazil.sources.Want)) ((alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec frazil.sources.Want)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (places, wants))
  | some i =>
    let (i1, _) ← Slice.index_usize all i
    if i1 = source
    then
      let places1 ← alloc.vec.Vec.push places i
      let (_, w) ← Slice.index_usize all i
      let wants1 ← alloc.vec.Vec.push wants w
      ok (cont (iter1, places1, wants1))
    else ok (cont (iter1, places, wants))

/-- [frazil_robust::rebuild::of]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.of_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : Slice (Std.Usize × frazil.sources.Want)) (source : Std.Usize)
  (places : alloc.vec.Vec Std.Usize)
  (wants : alloc.vec.Vec frazil.sources.Want) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec frazil.sources.Want))
  := do
  loop
    (fun (iter1, places1, wants1) => rebuild.of_loop.body all source iter1
      places1 wants1)
    (iter, places, wants)

/-- [frazil_robust::rebuild::of]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.of
  (all : Slice (Std.Usize × frazil.sources.Want)) (source : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec frazil.sources.Want))
  := do
  let i := Slice.len all
  rebuild.of_loop { start := 0#usize, «end» := i } all source
    (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new frazil.sources.Want)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Wants}::pass]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.Wants.pass_loop0.body
  (v : alloc.vec.Vec Std.Usize) (drawn : frazil.sources.Expanded)
  (iter : core.ops.range.Range Std.Usize) (over_k : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) ((Slice seed_engine.k.K) × frazil.sources.Expanded))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (over_k, drawn))
  | some i =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) drawn.k i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s ← Slice.update over_k i1 k
    ok (cont (iter1, s))

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Wants}::pass]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.Wants.pass_loop0
  (iter : core.ops.range.Range Std.Usize) (over_k : Slice seed_engine.k.K)
  (v : alloc.vec.Vec Std.Usize) (drawn : frazil.sources.Expanded) :
  Result ((Slice seed_engine.k.K) × frazil.sources.Expanded)
  := do
  loop
    (fun (iter1, over_k1) => rebuild.Wants.pass_loop0.body v drawn iter1
      over_k1)
    (iter, over_k)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Wants}::pass]: loop body 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.Wants.pass_loop1.body
  (v : alloc.vec.Vec Std.Usize) (drawn : frazil.sources.Expanded)
  (iter : core.ops.range.Range Std.Usize)
  (over_p : Slice seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.large.Six)) (Slice seed_engine.large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done over_p)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) drawn.p i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s1 ← Slice.update over_p i1 s
    ok (cont (iter1, s1))

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Wants}::pass]: loop 1:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.Wants.pass_loop1
  (iter : core.ops.range.Range Std.Usize)
  (over_p : Slice seed_engine.large.Six) (v : alloc.vec.Vec Std.Usize)
  (drawn : frazil.sources.Expanded) :
  Result (Slice seed_engine.large.Six)
  := do
  loop
    (fun (iter1, over_p1) => rebuild.Wants.pass_loop1.body v drawn iter1
      over_p1)
    (iter, over_p)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Wants}::pass]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.Wants.pass
  (self : rebuild.Wants) (keys : seed_engine.keys.Keys)
  (p : (Std.Usize × (Array Std.U8 64#usize))) (over_k : Slice seed_engine.k.K)
  (over_p : Slice seed_engine.large.Six) :
  Result ((Slice seed_engine.k.K) × (Slice seed_engine.large.Six))
  := do
  let (b, rid) := p
  let s := alloc.vec.Vec.deref self.k
  let k ← rebuild.of s b
  let s1 := alloc.vec.Vec.deref self.p
  let p1 ← rebuild.of s1 b
  let (v, v1) := k
  let i := alloc.vec.Vec.len v
  let (v2, v3) := p1
  let i1 := alloc.vec.Vec.len v2
  let i2 ← i + i1
  if i2 > 0#usize
  then
    let s2 := alloc.vec.Vec.deref v1
    let s3 := alloc.vec.Vec.deref v3
    let drawn ← frazil.sources.expand keys rid s2 s3
    let i3 := alloc.vec.Vec.len v
    let (over_k1, drawn1) ←
      rebuild.Wants.pass_loop0 { start := 0#usize, «end» := i3 } over_k v drawn
    let i4 := alloc.vec.Vec.len v2
    let over_p1 ←
      rebuild.Wants.pass_loop1 { start := 0#usize, «end» := i4 } over_p v2
        drawn1
    ok (over_k1, over_p1)
  else ok (over_k, over_p)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Wants}::expand]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.Wants.expand_loop.body
  (v : alloc.vec.Vec (Std.Usize × frazil.sources.Want))
  (v1 : alloc.vec.Vec (Std.Usize × frazil.sources.Want))
  (keys : seed_engine.keys.Keys) (sources : Slice items.Source)
  (iter : core.ops.range.Range Std.Usize)
  (k : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  (p : zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec seed_engine.k.K)) × (zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.large.Six))) ((zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.k.K)) × (zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.large.Six))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k, p))
  | some b =>
    let s ← Slice.index_usize sources b
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) k
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let (v3, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes)) p
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
    let (s3, s4) ← rebuild.Wants.pass { k := v, p := v1 } keys (b, s.rid) s1 s2
    let v4 := deref_mut_back3 s4
    let p1 := deref_mut_back2 v4
    let v5 := deref_mut_back1 s3
    let k1 := deref_mut_back v5
    ok (cont (iter1, k1, p1))

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Wants}::expand]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.Wants.expand_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × frazil.sources.Want))
  (v1 : alloc.vec.Vec (Std.Usize × frazil.sources.Want))
  (keys : seed_engine.keys.Keys) (sources : Slice items.Source)
  (k : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  (p : zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) ×
    (zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)))
  := do
  loop
    (fun (iter1, k1, p1) => rebuild.Wants.expand_loop.body v v1 keys sources
      iter1 k1 p1)
    (iter, k, p)

/-- [frazil_robust::rebuild::{frazil_robust::rebuild::Wants}::expand]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.Wants.expand
  (self : rebuild.Wants) (keys : seed_engine.keys.Keys)
  (sources : Slice items.Source) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) ×
    (zeroize.Zeroizing (alloc.vec.Vec seed_engine.large.Six)))
  := do
  let i := alloc.vec.Vec.len self.k
  let v ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i
  let k ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) v
  let s ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
  let i1 := alloc.vec.Vec.len self.p
  let v1 ← alloc.vec.from_elem seed_engine.large.Six.Insts.CoreCloneClone s i1
  let p ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes)) v1
  let i2 := Slice.len sources
  rebuild.Wants.expand_loop { start := 0#usize, «end» := i2 } self.k 
    self.p keys sources k p

/-- [frazil_robust::rebuild::{impl core::default::Default for frazil_robust::rebuild::Wants}::default]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.Wants.Insts.CoreDefaultDefault.default : Result rebuild.Wants := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.Usize ×
      frazil.sources.Want)
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.Usize ×
      frazil.sources.Want)
  ok { k := v, p := v1 }

/-- [frazil_robust::rebuild::number_told]: loop body 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.rebuild.number_told_loop.body
  (u : Slice Std.U32) (m : frazil.draw.Modulus)
  (iter : core.ops.range.Range Std.Usize) (scaled : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done scaled)
  | some i =>
    let i1 ← Slice.index_usize u i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 1#u64 <<< 17#i32
    let i4 ← frazil.draw.Modulus.scaled m i2 i3
    let scaled1 ← alloc.vec.Vec.push scaled i4
    ok (cont (iter1, scaled1))

/-- [frazil_robust::rebuild::number_told]: loop 0:
    Source: 'frazil-robust/src/rebuild.rs' -/
@[rust_loop]
def _root_.frazil_robust.rebuild.number_told_loop
  (iter : core.ops.range.Range Std.Usize) (u : Slice Std.U32)
  (m : frazil.draw.Modulus) (scaled : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, scaled1) => rebuild.number_told_loop.body u m iter1 scaled1)
    (iter, scaled)

/-- [frazil_robust::rebuild::number_told]:
    Source: 'frazil-robust/src/rebuild.rs' -/
def _root_.frazil_robust.rebuild.number_told
  (hash : Array Std.U8 48#usize) (u : Slice Std.U32) (o : Std.U32) :
  Result Std.U64
  := do
  let i ← seed_engine.large.P
  let m ← frazil.draw.Modulus.new i
  let c ← moulin_core.fips.ball hash
  let i1 := Slice.len u
  let scaled := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 := Slice.len u
  let scaled1 ←
    rebuild.number_told_loop { start := 0#usize, «end» := i2 } u m scaled
  let s ← lift (Array.to_slice c)
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.I64))
  let s2 := alloc.vec.Vec.deref scaled1
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U64))
  let i3 ← list.form s s1 s2 s3
  let i4 ← lift (UScalar.cast .U64 o)
  let i5 ← 1#u64 <<< frazil.profile.CIRCLE
  let i6 ← frazil.draw.Modulus.scaled m i4 i5
  seed_engine.large.add i3 i6

/-- [frazil_robust::rebuild::_]
    Source: 'frazil-robust/src/rebuild.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.rebuild._ : Result Unit := do
  let i ← rebuild.MOST
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← i1 + 1#u128
  let i3 ← seed_engine.large.P
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← 25#u128 * i4
  let i6 ← seed_engine.large.P
  let i7 ← lift (UScalar.cast .U128 i6)
  let i8 ← i5 * i7
  let i9 ← core.num.U128.MAX / i8
  massert (i2 < i9)

/-- Trait implementation: [frazil_robust::rebuild::{impl core::default::Default for frazil_robust::rebuild::Wants}]
    Source: 'frazil-robust/src/rebuild.rs' -/
@[reducible]
def _root_.frazil_robust.rebuild.Wants.Insts.CoreDefaultDefault : core.default.Default rebuild.Wants
  := {
  default := rebuild.Wants.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil_robust::rebuild::{impl core::ops::drop::Drop for frazil_robust::rebuild::Masks}]
    Source: 'frazil-robust/src/rebuild.rs' -/
@[reducible]
def _root_.frazil_robust.rebuild.Masks.Insts.CoreOpsDropDrop : core.ops.drop.Drop rebuild.Masks := {
  drop := rebuild.Masks.Insts.CoreOpsDropDrop.drop
}

end frazil_robust
