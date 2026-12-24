-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.Case
import Rust.FrazilRobust.Funs.Certificate
import Rust.FrazilRobust.Funs.Coordinator
import Rust.FrazilRobust.Funs.CoordinatorRun
import Rust.FrazilRobust.Funs.CoordinatorStep
import Rust.FrazilRobust.Funs.CoreSrcOption
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.Story
import Rust.FrazilRobust.Funs.Watch
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::coordinator::after::differ]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.differ
  (all : Slice Std.Usize) (t : (Std.Usize × Std.Usize × Std.Usize))
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (Option ((Std.Usize × Std.Usize) × Std.Usize × (Array (alloc.vec.Vec
    Std.U8) 2#usize)))
  := do
  let (ring, a, b) := t
  let each ← Array.index_usize story.SKETCH_BYTES ring
  let i := Slice.len all
  let i1 ← i - 1#usize
  let i2 ← 32#usize * i1
  let «from» ← i2 * ring
  let s := alloc.vec.Vec.deref got
  let i3 ← Slice.index_usize all a
  let s1 ← coordinator.bytes s i3
  let i4 ← b - 1#usize
  let i5 ← each * i4
  let i6 ← «from» + i5
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s1
      { start := i6 }
  let first ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s2 { «end» := each }
  let s3 := alloc.vec.Vec.deref got
  let i7 ← Slice.index_usize all b
  let s4 ← coordinator.bytes s3 i7
  let i8 ← each * a
  let i9 ← «from» + i8
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s4
      { start := i9 }
  let second ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s5 { «end» := each }
  let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 first second
  if b1
  then ok none
  else
    let i10 ← Slice.index_usize all a
    let i11 ← Slice.index_usize all b
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 first
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 second
    ok (some ((i10, i11), ring, Array.make 2#usize [ v, v1 ]))

/-- [frazil_robust::coordinator::after::apart]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.apart_loop.body
  (all : Slice Std.Usize) (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Option ((Std.Usize × Std.Usize) × Std.Usize × (Array (alloc.vec.Vec
  Std.U8) 2#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option ((Std.Usize ×
    Std.Usize) × Std.Usize × (Array (alloc.vec.Vec Std.U8) 2#usize)))) (Option
    ((Std.Usize × Std.Usize) × Std.Usize × (Array (alloc.vec.Vec Std.U8)
    2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← count * count
    let ring ← k / i
    let i1 ← k / count
    let a ← i1 % count
    let b ← k % count
    if a < b
    then
      let b1 := core.option.Option.is_none out
      if b1
      then
        let out1 ← coordinator.after.differ all (ring, a, b) got
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_robust::coordinator::after::apart]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.apart_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (count : Std.Usize)
  (out : Option ((Std.Usize × Std.Usize) × Std.Usize × (Array (alloc.vec.Vec
  Std.U8) 2#usize))) :
  Result (Option ((Std.Usize × Std.Usize) × Std.Usize × (Array (alloc.vec.Vec
    Std.U8) 2#usize)))
  := do
  loop
    (fun (iter1, out1) => coordinator.after.apart_loop.body all got count iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::after::apart]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.apart
  (all : Slice Std.Usize) (rings : Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (Option ((Std.Usize × Std.Usize) × Std.Usize × (Array (alloc.vec.Vec
    Std.U8) 2#usize)))
  := do
  let count := Slice.len all
  let i ← rings * count
  let i1 ← i * count
  coordinator.after.apart_loop { start := 0#usize, «end» := i1 } all got count
    none

/-- [frazil_robust::coordinator::after::torn]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.torn
  (answer : Option (alloc.vec.Vec Std.U8)) : Result Bool := do
  match answer with
  | none => ok false
  | some x => let i := alloc.vec.Vec.len x
              ok (i != 64#usize)

/-- [frazil_robust::coordinator::after::take_sums]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.take_sums_loop.body
  (x : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F)) (alloc.vec.Vec seed_engine.fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some s =>
    let i ← 32#usize * s
    let i1 ← 32#usize * s
    let i2 ← i1 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) x { start := i, «end» := i2 }
    let r ← seed_engine.wire.take_f s1
    match r with
    | core.result.Result.Ok sum =>
      let sums1 ← alloc.vec.Vec.push sums sum
      ok (cont (iter1, sums1))
    | core.result.Result.Err _ => ok (cont (iter1, sums))

/-- [frazil_robust::coordinator::after::take_sums]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.take_sums_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8)
  (sums : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, sums1) => coordinator.after.take_sums_loop.body x iter1 sums1)
    (iter, sums)

/-- [frazil_robust::coordinator::after::take_sums]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.take_sums
  (x : Slice Std.U8) (lanes : Std.Usize)
  (sums : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  let i := Slice.len x
  let i1 ← 32#usize * lanes
  let i2 ← if i = i1
           then ok lanes
           else ok 0#usize
  coordinator.after.take_sums_loop { start := 0#usize, «end» := i2 } x sums

/-- [frazil_robust::coordinator::after::gap]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.gap_loop0.body
  (p : frazil.profile.Profile) (j : Std.Usize) (sums : Slice seed_engine.fq.F)
  (iter : core.ops.range.Range Std.Usize) (out : seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.fq.F)
    seed_engine.fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let f ← Slice.index_usize sums s
    let i ← frazil.view.lane_weight p s j
    let f1 ← seed_engine.fq.F.scale f i
    let out1 ← seed_engine.fq.F.plus out f1
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::after::gap]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.gap_loop0
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (j : Std.Usize) (sums : Slice seed_engine.fq.F) (out : seed_engine.fq.F) :
  Result seed_engine.fq.F
  := do
  loop
    (fun (iter1, out1) => coordinator.after.gap_loop0.body p j sums iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::after::gap]: loop body 1:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.gap_loop1.body
  (weights : Slice seed_engine.fq.F) (bundles : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.fq.F)
    seed_engine.fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let f ← Slice.index_usize weights t
    let i ← Slice.index_usize bundles t
    let f1 ← seed_engine.fq.F.scale f i
    let out1 ← seed_engine.fq.F.minus out f1
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::after::gap]: loop 1:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.gap_loop1
  (iter : core.ops.range.Range Std.Usize) (weights : Slice seed_engine.fq.F)
  (bundles : Slice Std.U32) (out : seed_engine.fq.F) :
  Result seed_engine.fq.F
  := do
  loop
    (fun (iter1, out1) => coordinator.after.gap_loop1.body weights bundles
      iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::after::gap]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.gap
  (p : frazil.profile.Profile) (j : Std.Usize) (sums : Slice seed_engine.fq.F)
  (p1 : ((Slice seed_engine.fq.F) × (Slice Std.U32))) :
  Result seed_engine.fq.F
  := do
  let (weights, bundles) := p1
  let i ← frazil.profile.Profile.lanes p
  let out ←
    coordinator.after.gap_loop0 { start := 0#usize, «end» := i } p j sums
      seed_engine.fq.F.ZERO
  let i1 := Slice.len bundles
  coordinator.after.gap_loop1 { start := 0#usize, «end» := i1 } weights bundles
    out

/-- [frazil_robust::coordinator::after::points]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.points
  (answer : Option (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  match answer with
  | none => ok none
  | some x =>
    let s := alloc.vec.Vec.deref x
    let i ← Array.index_usize frazil.profile.PLACES 0#usize
    let r ← seed_engine.wire.take_residues s i
    core.result.Result.ok r

/-- [frazil_robust::coordinator::after::put_lane]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.put_lane_loop.body
  (lanes : Std.Usize) (s : Std.Usize) (there : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some t =>
    let i ← lanes * t
    let i1 ← i + s
    let i2 ← Slice.index_usize there i1
    let i3 ← lanes * t
    let i4 ← i3 + s
    let s1 ← Slice.update values i4 i2
    ok (cont (iter1, s1))

/-- [frazil_robust::coordinator::after::put_lane]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.put_lane_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (lanes : Std.Usize) (s : Std.Usize) (there : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1) => coordinator.after.put_lane_loop.body lanes s there
      iter1 values1)
    (iter, values)

/-- [frazil_robust::coordinator::after::put_lane]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.put_lane
  (values : Slice Std.U32) (lanes : Std.Usize) (s : Std.Usize)
  (there : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let i1 ← i - s
  let i2 ← core.num.Usize.div_ceil i1 lanes
  coordinator.after.put_lane_loop { start := 0#usize, «end» := i2 } values
    lanes s there

/-- [frazil_robust::coordinator::after::take_six]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.take_six
  (x : Slice Std.U8) (out : alloc.vec.Vec seed_engine.large.Six) :
  Result (alloc.vec.Vec seed_engine.large.Six)
  := do
  let r ← seed_engine.large.Six.decode x
  match r with
  | core.result.Result.Ok sketch => alloc.vec.Vec.push out sketch
  | core.result.Result.Err _ => ok out

/-- [frazil_robust::coordinator::after::sketches]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.sketches_loop.body
  (x : Slice Std.U8) (others : Std.Usize) (rings : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : story.Open) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Open)
    story.Open)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some o1 =>
    let i ← 32#usize * o1
    let i1 ← 32#usize * o1
    let i2 ← i1 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) x { start := i, «end» := i2 }
    let k ← seed_engine.k.K.decode s
    let v ← alloc.vec.Vec.push out.k k
    if rings = 2#usize
    then
      let i3 ← 32#usize * others
      let i4 ← seed_engine.large.Six.BYTES * o1
      let i5 ← i3 + i4
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x
          { start := i5 }
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s1
          { «end» := seed_engine.large.Six.BYTES }
      let v1 ← coordinator.after.take_six s2 out.p
      ok (cont (iter1, { k := v, p := v1 }))
    else ok (cont (iter1, { out with k := v }))

/-- [frazil_robust::coordinator::after::sketches]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.sketches_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8)
  (others : Std.Usize) (rings : Std.Usize) (out : story.Open) :
  Result story.Open
  := do
  loop
    (fun (iter1, out1) => coordinator.after.sketches_loop.body x others rings
      iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::after::sketches]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.sketches
  (x : Slice Std.U8) (t : (Std.Usize × Std.Usize × Std.Usize)) :
  Result story.Open
  := do
  let (others, rings, len) := t
  let out ← story.Open.Insts.CoreDefaultDefault.default
  let i := Slice.len x
  let i1 ← if i >= len
           then ok others
           else ok 0#usize
  coordinator.after.sketches_loop { start := 0#usize, «end» := i1 } x others
    rings out

/-- [frazil_robust::coordinator::after::pointed]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.pointed
  (answer : Option (alloc.vec.Vec Std.U8)) (ring : seed_engine.program.Ring) :
  Result Bool
  := do
  match answer with
  | none => ok false
  | some x =>
    let i := alloc.vec.Vec.len x
    if i >= 32#usize
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) x { start := 32#usize }
      let r ← seed_engine.store.Data.decode ring 1#usize s
      core.result.Result.is_ok r
    else ok false

/-- [frazil_robust::coordinator::after::gather]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.gather_loop.body
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  (ring : seed_engine.program.Ring) (iter : core.ops.range.Range Std.Usize)
  (answers : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («from» : Std.U32)
  (blame : coordinator.Blame) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.U32 × coordinator.Blame) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.U32 × coordinator.Blame))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (answers, «from», blame))
  | some i =>
    let i1 ← Slice.index_usize all i
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) got i1
    let b ← coordinator.after.pointed o1 ring
    if b
    then
      let i2 ← Slice.index_usize all i
      let i3 ← 1#u32 <<< i2
      let from1 ← lift («from» ||| i3)
      let s := alloc.vec.Vec.deref got
      let i4 ← Slice.index_usize all i
      let s1 ← coordinator.bytes s i4
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let answers1 ← alloc.vec.Vec.push answers v
      ok (cont (iter1, answers1, from1, blame))
    else
      let i2 ← Slice.index_usize all i
      let i3 ← Slice.index_usize all i
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (alloc.vec.Vec Std.U8))) got i3
      let b1 := core.option.Option.is_some o2
      let blame1 ← coordinator.Blame.fault blame i2 b1
      ok (cont (iter1, answers, «from», blame1))

/-- [frazil_robust::coordinator::after::gather]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.gather_loop
  (iter : core.ops.range.Range Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  (ring : seed_engine.program.Ring)
  (answers : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («from» : Std.U32)
  (blame : coordinator.Blame) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.U32 × coordinator.Blame)
  := do
  loop
    (fun (iter1, answers1, from1, blame1) => coordinator.after.gather_loop.body
      got all ring iter1 answers1 from1 blame1)
    (iter, answers, «from», blame)

/-- [frazil_robust::coordinator::after::gather]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.gather
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  (ring : seed_engine.program.Ring) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.U32 × coordinator.Blame)
  := do
  let blame ← coordinator.Blame.Insts.CoreDefaultDefault.default
  let i := Slice.len all
  coordinator.after.gather_loop { start := 0#usize, «end» := i } got all ring
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) 0#u32 blame

/-- [frazil_robust::coordinator::after::request]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.request
  (q : story.Quarrel) (ends : (Std.Usize × Std.Usize)) (ring : Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (i, i1) := ends
  let i2 ← lift (UScalar.cast .U8 i)
  let i3 ← lift (UScalar.cast .U8 i1)
  let i4 ← lift (UScalar.cast .U8 ring)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i2, i3, i4 ] : Array Std.U8
      3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s ← lift (Array.to_slice q.d)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let i5 ← lift (UScalar.cast .U8 q.height)
  let ret2 ← alloc.vec.Vec.push ret1 i5
  let s1 ← lift (Array.to_slice q.dl)
  let ret3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret2 s1
  let i6 ← lift (UScalar.cast .U16 count)
  let a ← lift (core.num.U16.to_le_bytes i6)
  let s2 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret3 s2

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::after::Sums}::take]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Sums.take_loop.body
  (all : Slice Std.Usize) (lanes : Std.Usize) (torn : Std.U32)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.after.Sums)
  («from» : Std.U32) (points : alloc.vec.Vec seed_engine.store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.after.Sums × Std.U32 × (alloc.vec.Vec seed_engine.store.Data))
    (coordinator.after.Sums × Std.U32 × (alloc.vec.Vec
    seed_engine.store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «from», points))
  | some i =>
    let j ← Slice.index_usize all i
    let s := alloc.vec.Vec.deref got
    let s1 ← coordinator.bytes s j
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec seed_engine.fq.F)) self.sums j
    let v1 ← coordinator.after.take_sums s1 lanes v
    let v2 := index_mut_back v1
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.fq.F)) v2 j
    let i1 := alloc.vec.Vec.len v3
    if i1 = lanes
    then
      let i2 ← torn >>> j
      let i3 ← lift (i2 &&& 1#u32)
      if i3 = 0#u32
      then
        let i4 ← 1#u32 <<< j
        let from1 ← lift («from» ||| i4)
        let v4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec seed_engine.fq.F)) v2 j
        let v5 ←
          alloc.vec.CloneVec.clone seed_engine.fq.F.Insts.CoreCloneClone v4
        let points1 ← alloc.vec.Vec.push points (seed_engine.store.Data.F v5)
        ok (cont (iter1, { self with sums := v2 }, from1, points1))
      else
        let o1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
            (alloc.vec.Vec Std.U8))) got j
        let b := core.option.Option.is_some o1
        let b1 ← coordinator.Blame.fault self.blame j b
        ok (cont (iter1, { self with sums := v2, blame := b1 }, «from»,
          points))
    else
      let o1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (alloc.vec.Vec Std.U8))) got j
      let b := core.option.Option.is_some o1
      let b1 ← coordinator.Blame.fault self.blame j b
      ok (cont (iter1, { self with sums := v2, blame := b1 }, «from», points))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::after::Sums}::take]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Sums.take_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.after.Sums)
  (all : Slice Std.Usize) (lanes : Std.Usize) (torn : Std.U32)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) («from» : Std.U32)
  (points : alloc.vec.Vec seed_engine.store.Data) :
  Result (coordinator.after.Sums × Std.U32 × (alloc.vec.Vec
    seed_engine.store.Data))
  := do
  loop
    (fun (iter1, self1, from1, points1) =>
      coordinator.after.Sums.take_loop.body all lanes torn got iter1 self1
      from1 points1)
    (iter, self, «from», points)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::after::Sums}::take]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Sums.take
  (self : coordinator.after.Sums) (all : Slice Std.Usize)
  (p : (Std.Usize × Std.U32))
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result ((Std.U32 × (alloc.vec.Vec seed_engine.store.Data)) ×
    coordinator.after.Sums)
  := do
  let (lanes, torn) := p
  let i := Slice.len all
  let (self1, «from», points) ←
    coordinator.after.Sums.take_loop { start := 0#usize, «end» := i } self all
      lanes torn got 0#u32 (alloc.vec.Vec.new seed_engine.store.Data)
  ok ((«from», points), self1)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::after::Sums}::meets]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Sums.meets
  (self : coordinator.after.Sums) (group : frazil.key.Group)
  (run : coordinator.run.Run) (weights : Slice seed_engine.fq.F)
  (j : Std.Usize) :
  Result Bool
  := do
  let b ← alloc.vec.Vec.is_empty Global self.places
  if b
  then
    let i ← coordinator.after.rank run.story.signers j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) run.signers i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.fq.F)) self.sums j
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref s.bundles
    let f ← coordinator.after.gap group.profile j s1 (weights, s2)
    seed_engine.fq.F.Insts.CoreCmpPartialEqF.eq f seed_engine.fq.F.ZERO
  else
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) self.places j
    let s := alloc.vec.Vec.deref v
    let v1 ← story.lane_sums group weights s
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.fq.F)) self.sums j
    alloc.vec.partial_eq.PartialEqVec.eq
      seed_engine.fq.F.Insts.CoreCmpPartialEqF v1 v2

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::after::Sums}::test]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Sums.test_loop.body
  (group : frazil.key.Group) (run : coordinator.run.Run)
  (weights : Slice seed_engine.fq.F) (all : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.after.Sums)
  (kept : alloc.vec.Vec seed_engine.store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.after.Sums × (alloc.vec.Vec seed_engine.store.Data))
    ((alloc.vec.Vec seed_engine.store.Data) × coordinator.after.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kept, self))
  | some i =>
    let j ← Slice.index_usize all i
    let good ← coordinator.after.Sums.meets self group run weights j
    let i1 ← lift (UScalar.cast_fromBool .U32 (¬ good))
    let i2 ← i1 <<< j
    let i3 ← lift (self.blame.named ||| i2)
    let i4 ← coordinator.Blame.any { self.blame with named := i3 }
    let i5 ← i4 >>> j
    let i6 ← lift (i5 &&& 1#u32)
    if i6 = 0#u32
    then
      let b ← alloc.vec.Vec.is_empty Global self.places
      if b
      then
        ok (cont (iter1,
          { self with blame := { self.blame with named := i3 } }, kept))
      else
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) self.places j
        let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
        let kept1 ←
          alloc.vec.Vec.push kept (seed_engine.store.Data.Residues v1)
        ok (cont (iter1,
          { self with blame := { self.blame with named := i3 } }, kept1))
    else
      ok (cont (iter1, { self with blame := { self.blame with named := i3 } },
        kept))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::after::Sums}::test]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Sums.test_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.after.Sums)
  (group : frazil.key.Group) (run : coordinator.run.Run)
  (weights : Slice seed_engine.fq.F) (all : Slice Std.Usize)
  (kept : alloc.vec.Vec seed_engine.store.Data) :
  Result ((alloc.vec.Vec seed_engine.store.Data) × coordinator.after.Sums)
  := do
  loop
    (fun (iter1, self1, kept1) => coordinator.after.Sums.test_loop.body group
      run weights all iter1 self1 kept1)
    (iter, self, kept)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::after::Sums}::test]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Sums.test
  (self : coordinator.after.Sums) (group : frazil.key.Group)
  (run : coordinator.run.Run) (weights : Slice seed_engine.fq.F)
  (all : Slice Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.store.Data) × coordinator.after.Sums)
  := do
  let i := Slice.len all
  coordinator.after.Sums.test_loop { start := 0#usize, «end» := i } self group
    run weights all (alloc.vec.Vec.new seed_engine.store.Data)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::exhibit]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.exhibit
  (self : coordinator.Coordinator) (p : (coordinator.run.Run × story.Quarrel))
  (p1 : ((Std.Usize × Std.Usize) × Std.Usize))
  (claim : seed_engine.firm.spot.Signed) (request : Slice Std.U8) :
  Result coordinator.Coordinator
  := do
  let (run, q) := p
  let (ends, ring) := p1
  let v ← story.Story.bunches run.story self.group q.height
  let s := alloc.vec.Vec.deref v
  let a ← story.counts s
  let count ← Array.index_usize a ring
  let on ← story.Quarrel.digest q self.group.kid ends ring count
  let (i, i1) := ends
  let i2 ← 1#u32 <<< i
  let i3 ← 1#u32 <<< i1
  let i4 ← lift (i2 ||| i3)
  let s1 ← lift (Array.to_slice (Std.Array.empty seed_engine.firm.spot.Signed))
  let tail ← seed_engine.firm.sketch.certificate i4 on claim s1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice ((Array
      Std.U8 64#usize) × frazil.view.Name)) run.digests ()
  let s3 := alloc.vec.Vec.deref run.picks
  let preface ←
    certificate.preface (run.story, s3) (run.mu, run.coin, s2) q ring
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ preface, tail ]))
  let v1 ← letter.join s4
  let s5 := alloc.vec.Vec.deref v1
  let head ← coordinator.led 2#u8 s5
  let body ← coordinator.led 2#u8 request
  let r ← Array.index_usize story.RINGS ring
  let y ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [ seed_engine.program.Ring.K, r ] : Array
      seed_engine.program.Ring 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v2 ←
    alloc.vec.Vec.push self.docket
      ({ body, head, tag := seed_engine.firm.claims.Tag.Point, on, rings := ret
       } : coordinator.trial.Exhibit)
  ok { self with docket := v2 }

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::compare]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.compare
  (self : coordinator.Coordinator) (p : (coordinator.run.Run × story.Quarrel))
  (p1 : ((Std.Usize × Std.Usize) × Std.Usize))
  (p2 : (seed_engine.firm.spot.Signed × (Slice Std.U8)))
  (request : Slice Std.U8) :
  Result (Std.U32 × coordinator.Coordinator)
  := do
  let (claim, value) := p2
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
      claim.values ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s value
  if b
  then ok (0#u32, self)
  else
    let self1 ←
      if self.choice.certify
      then coordinator.after.Coordinator.exhibit self p p1 claim request
      else ok self
    let i ← 1#u32 <<< claim.by
    ok (i, self1)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::opened]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.opened
  (self : coordinator.Coordinator)
  (t : (coordinator.run.Run × story.Quarrel × Std.Usize))
  (p : ((Slice seed_engine.firm.spot.Signed) × (Slice Std.U8)))
  (opened : seed_engine.firm.sketch.Opened) :
  Result (Std.U32 × coordinator.Coordinator)
  := do
  let (run, q, ring) := t
  let (claims, request) := p
  let s ← Slice.index_usize claims 0#usize
  let s1 ← Slice.index_usize claims 1#usize
  let value ←
    certificate.sketch_of self.group (run.story, q) ((s.by, s1.by), ring)
      opened
  let s2 ← Slice.index_usize claims 0#usize
  let s3 := alloc.vec.Vec.deref value
  let (i, self1) ←
    coordinator.after.Coordinator.compare self (run, q) ((s.by, s1.by), ring)
      (s2, s3) request
  let named ← lift (opened.off ||| i)
  let s4 ← Slice.index_usize claims 1#usize
  let s5 := alloc.vec.Vec.deref value
  let (i1, self2) ←
    coordinator.after.Coordinator.compare self1 (run, q) ((s.by, s1.by), ring)
      (s4, s5) request
  let i2 ← lift (named ||| i1)
  ok (i2, self2)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::paired]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.paired
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (p : (story.Quarrel × Std.Usize))
  (p1 : ((Slice seed_engine.firm.spot.Signed) × (alloc.vec.Vec Std.U8)))
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let (q, ring) := p
  let (claims, request) := p1
  let v ← seed_engine.program.members self.asked
  let s := alloc.vec.Vec.deref v
  let r ← Array.index_usize story.RINGS ring
  let (answers, «from», blame) ← coordinator.after.gather got s r
  let r1 ← Array.index_usize story.RINGS ring
  let s1 := alloc.vec.Vec.deref answers
  let o ← seed_engine.firm.sketch.open self.terms r1 «from» s1
  let (self1, blame1) ←
    match o with
    | none => ok (self, blame)
    | some opened =>
      do
      let s2 := alloc.vec.Vec.deref request
      let (i, self2) ←
        coordinator.after.Coordinator.opened self (run, q, ring) (claims, s2)
          opened
      let i1 ← lift (blame.named ||| i)
      ok (self2, { blame with named := i1 })
  coordinator.run.Coordinator.dismiss self1 run blame1

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::claim]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.claim
  (self : coordinator.Coordinator) («by» : Std.Usize)
  (on : Array Std.U8 64#usize) (values : Slice Std.U8)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (Option seed_engine.firm.spot.Signed)
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (alloc.vec.Vec Std.U8))) got «by»
  match o with
  | none => ok none
  | some x =>
    let s := alloc.vec.Vec.deref x
    let b ←
      seed_engine.firm.claims.Roster.holds self.roster
        seed_engine.firm.claims.Tag.Sketch «by» on values s
    if b
    then
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 values
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 x
      ok (some { «by», values := v, signature := v1 })
    else ok none

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::signed]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.signed
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (t : (story.Quarrel × (Std.Usize × Std.Usize) × Std.Usize))
  (values : Array (alloc.vec.Vec Std.U8) 2#usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let (q, ends, ring) := t
  let v ← story.Story.bunches run.story self.group q.height
  let s := alloc.vec.Vec.deref v
  let a ← story.counts s
  let count ← Array.index_usize a ring
  let on ← story.Quarrel.digest q self.group.kid ends ring count
  let (i, i1) := ends
  let v1 ← Array.index_usize values 0#usize
  let s1 := alloc.vec.Vec.deref v1
  let first ← coordinator.after.Coordinator.claim self i on s1 got
  let v2 ← Array.index_usize values 1#usize
  let s2 := alloc.vec.Vec.deref v2
  let second ← coordinator.after.Coordinator.claim self i1 on s2 got
  let b := core.option.Option.is_none first
  let i2 ← lift (UScalar.cast_fromBool .U32 b)
  let i3 ← i2 <<< i
  let b1 := core.option.Option.is_none second
  let i4 ← lift (UScalar.cast_fromBool .U32 b1)
  let i5 ← i4 <<< i1
  let late ← lift (i3 ||| i5)
  match first with
  | none =>
    coordinator.run.Coordinator.dismiss self run { named := 0#u32, late }
  | some first1 =>
    match second with
    | none =>
      coordinator.run.Coordinator.dismiss self run { named := 0#u32, late }
    | some second1 =>
      let request ← coordinator.after.request q ends ring count
      let request1 ← seed_engine.firm.spot.Signed.put first1 request
      let request2 ← seed_engine.firm.spot.Signed.put second1 request1
      let i6 ← frazil.profile.Profile.all self.group.profile
      let i7 ← lift (~~~ self.named)
      let «to» ← lift (i6 &&& i7)
      let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 request2
      let y ←
        lift (Std.Array.to_slice (Array.make 2#usize [ first1, second1 ] :
          Array seed_engine.firm.spot.Signed 2#usize))
      let ret := alloc.slice.Slice.into_vec y
      let s3 ← lift (Array.to_slice (Array.make 1#usize [ v3 ]))
      coordinator.Coordinator.send self (coordinator.Job.After run
        (coordinator.after.Stage.Pair q ring ret request2)) «to» letter.PAIR s3

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::by_tags]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.by_tags
  (self : coordinator.Coordinator) (run : coordinator.run.Run) :
  Result Std.U32
  := do
  match run.shown with
  | none => ok run.missed
  | some shown =>
    let i ← Array.index_usize shown 1#usize
    let i1 ← core.num.U32.count_ones i
    let i2 ← lift (UScalar.cast .Usize i1)
    let b ← lift (UScalar.cast_fromBool .Usize (i2 > self.terms.f))
    let i3 ← Array.index_usize shown b
    let i4 ← lift (~~~ i3)
    let i5 ← lift (run.story.signers &&& i4)
    ok (run.missed ||| i5)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::response]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.response_loop.body
  (t : seed_engine.keys.Terms) («from» : Std.U32)
  (points : Slice seed_engine.store.Data) (lanes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some s =>
    let i ← Array.index_usize frazil.profile.PLACES 0#usize
    let i1 ← s + 1#usize
    let there ←
      seed_engine.firm.fit.read t seed_engine.program.Ring.Residue i «from»
        points (seed_engine.firm.fit.At.Slot i1)
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
    let s2 ← seed_engine.store.Data.residues there
    let s3 ← coordinator.after.put_lane s1 lanes s s2
    let values1 := deref_mut_back s3
    ok (cont (iter1, values1))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::response]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.response_loop
  (iter : core.ops.range.Range Std.Usize) (t : seed_engine.keys.Terms)
  («from» : Std.U32) (points : Slice seed_engine.store.Data)
  (lanes : Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => coordinator.after.Coordinator.response_loop.body t
      «from» points lanes iter1 values1)
    (iter, values)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::response]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.response
  (self : coordinator.Coordinator) («from» : Std.U32)
  (points : Slice seed_engine.store.Data) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let lanes ← frazil.profile.Profile.lanes self.group.profile
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  coordinator.after.Coordinator.response_loop
    { start := 0#usize, «end» := lanes } self.terms «from» points lanes values

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::decoded]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.decoded
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  («from» : Std.U32) (points : Slice seed_engine.store.Data)
  (blame : coordinator.Blame) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let i ← core.num.U32.count_ones «from»
  let i1 ← lift (UScalar.cast .Usize i)
  if i1 <= self.terms.f
  then coordinator.run.Coordinator.dismiss self run blame
  else
    let v ← coordinator.after.Coordinator.response self «from» points
    let s := alloc.vec.Vec.deref v
    let o ← coordinator.run.Coordinator.signature self run s
    match o with
    | none => coordinator.run.Coordinator.dismiss self run blame
    | some signature =>
      let self1 ← coordinator.run.Coordinator.erase self run
      let self2 ← coordinator.Coordinator.settle self1 blame
      let (l, self3) ← coordinator.Coordinator.rest { self2 with task := none }
      ok (coordinator.Turn.Signed signature l, self3)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::stop]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.stop_loop.body
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) got j
    let b ← coordinator.after.torn o1
    let i ← lift (UScalar.cast_fromBool .U32 b)
    let i1 ← i <<< j
    let bad1 ← lift (bad ||| i1)
    ok (cont (iter1, bad1))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::stop]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.stop_loop
  (iter : core.ops.range.Range Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => coordinator.after.Coordinator.stop_loop.body got
      iter1 bad1)
    (iter, bad)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::stop]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.stop
  (self : coordinator.Coordinator) :
  Result (Std.U32 × coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.beside
  match o with
  | none => ok (0#u32, { self with beside := o1 })
  | some p =>
    let (run, got) := p
    let i := alloc.vec.Vec.len got
    let bad ←
      coordinator.after.Coordinator.stop_loop { start := 0#usize, «end» := i }
        got 0#u32
    let i1 := alloc.vec.Vec.len run.positions
    let self1 ←
      coordinator.run.Coordinator.end { self with beside := o1 } run i1
    let self2 ← coordinator.run.Coordinator.erase self1 run
    ok (bad, self2)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::tested]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.tested
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (z : coordinator.after.Sums) («from» : Std.U32) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let i ← coordinator.run.Run.opened run
  let «at» ← i - 1#usize
  let first ← alloc.vec.Vec.is_empty Global z.places
  let o ← story.Story.sent_under run.story «at»
  let a := Array.repeat 64#usize 0#u8
  let a1 ← lift (core.option.Option.unwrap_or o a)
  let s ← lift (Array.to_slice z.late)
  let weights ← story.bundle_weights self.group a1 «at» s
  let s1 := alloc.vec.Vec.deref weights
  let v ← seed_engine.program.members «from»
  let s2 := alloc.vec.Vec.deref v
  let (kept, z1) ← coordinator.after.Sums.test z self.group run s1 s2
  let i1 ← coordinator.Blame.any z1.blame
  if i1 = 0#u32
  then
    let (o1, o2) := core.option.Option.take self.beside
    match o1 with
    | none =>
      let (i2, self1) ←
        coordinator.after.Coordinator.stop { self with beside := o2 }
      let i3 ← lift (z1.blame.named ||| i2)
      let i4 ← coordinator.Blame.any { z1.blame with named := i3 }
      let i5 ← lift (~~~ i4)
      let left ← lift («from» &&& i5)
      if first
      then
        let i6 ← coordinator.Blame.any { z1.blame with named := i3 }
        if i6 = 0#u32
        then
          coordinator.run.Coordinator.dismiss self1 run
            { z1.blame with named := i3 }
        else
          let i7 ← core.num.U32.count_ones left
          let i8 ← lift (UScalar.cast .Usize i7)
          if i8 <= self1.group.profile.f
          then
            coordinator.run.Coordinator.dismiss self1 run
              { z1.blame with named := i3 }
          else
            let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            let bodies ← coordinator.after.Coordinator.showings run left s3
            let s4 := alloc.vec.Vec.deref bodies
            coordinator.Coordinator.send self1 (coordinator.Job.After run
              (coordinator.after.Stage.Places { z1.blame with named := i3 }))
              left letter.PLACES s4
      else
        let s3 := alloc.vec.Vec.deref kept
        coordinator.after.Coordinator.decoded self1 run left s3
          { z1.blame with named := i3 }
    | some p =>
      let (next, got) := p
      let self1 ←
        coordinator.run.Coordinator.erase { self with beside := o2 } run
      coordinator.run.Coordinator.step self1 next got
  else
    let (i2, self1) ← coordinator.after.Coordinator.stop self
    let i3 ← lift (z1.blame.named ||| i2)
    let i4 ← coordinator.Blame.any { z1.blame with named := i3 }
    let i5 ← lift (~~~ i4)
    let left ← lift («from» &&& i5)
    if first
    then
      let i6 ← coordinator.Blame.any { z1.blame with named := i3 }
      if i6 = 0#u32
      then
        coordinator.run.Coordinator.dismiss self1 run
          { z1.blame with named := i3 }
      else
        let i7 ← core.num.U32.count_ones left
        let i8 ← lift (UScalar.cast .Usize i7)
        if i8 <= self1.group.profile.f
        then
          coordinator.run.Coordinator.dismiss self1 run
            { z1.blame with named := i3 }
        else
          let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let bodies ← coordinator.after.Coordinator.showings run left s3
          let s4 := alloc.vec.Vec.deref bodies
          coordinator.Coordinator.send self1 (coordinator.Job.After run
            (coordinator.after.Stage.Places { z1.blame with named := i3 }))
            left letter.PLACES s4
    else
      let s3 := alloc.vec.Vec.deref kept
      coordinator.after.Coordinator.decoded self1 run left s3
        { z1.blame with named := i3 }

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::hear]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.hear
  (self : coordinator.Coordinator)
  (t : (coordinator.run.Run × story.Quarrel × (Slice story.Bunch)))
  (t1 : (Std.Usize × Std.Usize × Std.Usize))
  (t2 : (Std.Usize × Std.Usize × (alloc.vec.Vec (Option (alloc.vec.Vec
  Std.U8))))) (heard : coordinator.after.Heard) :
  Result coordinator.after.Heard
  := do
  let (run, q, bunches) := t
  let (i, j, got) := t2
  let (others, rings, len) := t1
  let s := alloc.vec.Vec.deref got
  let x ← coordinator.bytes s j
  let sketches ← coordinator.after.sketches x t1
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (alloc.vec.Vec Std.U8))) got j
  let b := core.option.Option.is_none o
  if b
  then
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) got j
    let b1 := core.option.Option.is_some o1
    let b2 ← coordinator.Blame.fault heard.blame j b1
    ok { heard with blame := b2 }
  else
    let i1 := alloc.vec.Vec.len sketches.k
    let i2 := alloc.vec.Vec.len sketches.p
    let i3 ← i1 + i2
    let i4 ← rings * others
    if i3 != i4
    then
      let o1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (alloc.vec.Vec Std.U8))) got j
      let b1 := core.option.Option.is_some o1
      let b2 ← coordinator.Blame.fault heard.blame j b1
      ok { heard with blame := b2 }
    else
      let o1 ← coordinator.run.Run.open run bunches i
      let r ←
        case.dispute (self.group, self.terms, j) (run.story, q) o1 sketches
      let (b1, i5) ← watch.Inquiry.add heard.inquiry r
      if b1
      then
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x
            { start := len }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option (alloc.vec.Vec Std.U8))) heard.accounts j
        let v1 := index_mut_back (some v)
        ok { heard with inquiry := i5, accounts := v1 }
      else ok { heard with inquiry := i5 }

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::hear_all]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.hear_all_loop.body
  (g : frazil.key.Group) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : seed_engine.keys.Long) (i2 : Std.Usize)
  (r : seed_engine.firm.claims.Roster) (ot : moulin_core.pick.OffsetTable)
  (pk : mldsa.verify.PublicKey) (s : frazil.coordinator.Schedule)
  (p : ((zeroize.Zeroizing (Array Std.U8 32#usize)) × Std.U64)) (b : Bool)
  (i3 : Std.U32) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32))
  (a1 : Array (alloc.vec.Vec frazil.view.Name) 3#usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (i4 : Std.U64) (i5 : Std.U32) (v4 : alloc.vec.Vec Std.Usize) (i6 : Std.U32)
  (j : coordinator.Job)
  (o : Option (coordinator.run.Run × (alloc.vec.Vec (Option (alloc.vec.Vec
  Std.U8))))) (o1 : Option (Array Std.U8 64#usize)) (b1 : Bool)
  (v5 : alloc.vec.Vec coordinator.trial.Exhibit)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (c : coordinator.Choice)
  (v8 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (c1 : coordinator.Counts) (rings : Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (i7 : Std.U32)
  (v9 : alloc.vec.Vec items.Source) (p1 : (Std.Usize × Std.Usize))
  (v10 : alloc.vec.Vec story.Position) (a2 : Array Std.U8 64#usize)
  (v11 : alloc.vec.Vec Std.U8) (v12 : alloc.vec.Vec story.Step)
  (v13 : alloc.vec.Vec (Array Std.U8 48#usize)) (v14 : alloc.vec.Vec Std.U64)
  (a3 : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v15 : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v16 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v17 : alloc.vec.Vec frazil.view.Picked)
  (v18 : alloc.vec.Vec coordinator.run.Signer) (i8 : Std.U32)
  (o2 : Option (Array Std.U32 2#usize)) (i9 : Std.U32)
  (v19 : alloc.vec.Vec Std.U32) (q : story.Quarrel)
  (bunches : Slice story.Bunch) (all : alloc.vec.Vec Std.Usize)
  (others : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : coordinator.after.Heard) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.after.Heard) coordinator.after.Heard)
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done out)
  | some i10 =>
    let i11 ← others * each
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i10
    let out1 ←
      coordinator.after.Coordinator.hear
        {
          group := g,
          terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
          roster := r,
          table := ot,
          verifier := pk,
          schedule := s,
          coins := p,
          broken := b,
          named := i3,
          late := v,
          stays := v1,
          batches := v2,
          free := a1,
          owed := v3,
          number := i4,
          asked := i5,
          counted := v4,
          written := i6,
          job := j,
          beside := o,
          task := o1,
          signing := b1,
          docket := v5,
          riding := v6,
          again := v7,
          choice := c,
          certificates := v8,
          counts := c1
        }
        ({
           story :=
             {
               signers := i7,
               sources := v9,
               coin := p1,
               positions := v10,
               first := a2,
               shown := v11,
               steps := v12,
               hashes := v13,
               numbers := v14
             },
           mu := a3,
           coin := n,
           positions := v15,
           digests := v16,
           picks := v17,
           signers := v18,
           missed := i8,
           shown := o2,
           cut := i9,
           e := v19
         }, q, bunches) (others, rings, i11) (i10, i12, got) out
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::hear_all]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.hear_all_loop
  (iter : core.ops.range.Range Std.Usize) (g : frazil.key.Group)
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize)
  (l : seed_engine.keys.Long) (i2 : Std.Usize)
  (r : seed_engine.firm.claims.Roster) (ot : moulin_core.pick.OffsetTable)
  (pk : mldsa.verify.PublicKey) (s : frazil.coordinator.Schedule)
  (p : ((zeroize.Zeroizing (Array Std.U8 32#usize)) × Std.U64)) (b : Bool)
  (i3 : Std.U32) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32))
  (a1 : Array (alloc.vec.Vec frazil.view.Name) 3#usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (i4 : Std.U64) (i5 : Std.U32) (v4 : alloc.vec.Vec Std.Usize) (i6 : Std.U32)
  (j : coordinator.Job)
  (o : Option (coordinator.run.Run × (alloc.vec.Vec (Option (alloc.vec.Vec
  Std.U8))))) (o1 : Option (Array Std.U8 64#usize)) (b1 : Bool)
  (v5 : alloc.vec.Vec coordinator.trial.Exhibit)
  (v6 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (c : coordinator.Choice)
  (v8 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (c1 : coordinator.Counts) (rings : Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (i7 : Std.U32)
  (v9 : alloc.vec.Vec items.Source) (p1 : (Std.Usize × Std.Usize))
  (v10 : alloc.vec.Vec story.Position) (a2 : Array Std.U8 64#usize)
  (v11 : alloc.vec.Vec Std.U8) (v12 : alloc.vec.Vec story.Step)
  (v13 : alloc.vec.Vec (Array Std.U8 48#usize)) (v14 : alloc.vec.Vec Std.U64)
  (a3 : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v15 : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v16 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v17 : alloc.vec.Vec frazil.view.Picked)
  (v18 : alloc.vec.Vec coordinator.run.Signer) (i8 : Std.U32)
  (o2 : Option (Array Std.U32 2#usize)) (i9 : Std.U32)
  (v19 : alloc.vec.Vec Std.U32) (q : story.Quarrel)
  (bunches : Slice story.Bunch) (all : alloc.vec.Vec Std.Usize)
  (out : coordinator.after.Heard) (others : Std.Usize) (each : Std.Usize) :
  Result coordinator.after.Heard
  := do
  loop
    (fun (iter1, out1) => coordinator.after.Coordinator.hear_all_loop.body g i
      i1 a l i2 r ot pk s p b i3 v v1 v2 a1 v3 i4 i5 v4 i6 j o o1 b1 v5 v6 v7 c
      v8 c1 rings got i7 v9 p1 v10 a2 v11 v12 v13 v14 a3 n v15 v16 v17 v18 i8
      o2 i9 v19 q bunches all others each iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::hear_all]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.hear_all
  (self : coordinator.Coordinator)
  (t : (coordinator.run.Run × story.Quarrel × (Slice story.Bunch)))
  (rings : Std.Usize) (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result coordinator.after.Heard
  := do
  let (run, q, bunches) := t
  let all ← seed_engine.program.members run.story.signers
  let inquiry ← watch.Inquiry.new run.story.signers (alloc.vec.Vec.new Std.U8)
  let v ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec core.clone.CloneU8)) none self.terms.n
  let b ← coordinator.Blame.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len all
  let others ← i - 1#usize
  let i1 ← rings - 1#usize
  let i2 ← seed_engine.large.Six.BYTES * i1
  let each ← 32#usize + i2
  let i3 := alloc.vec.Vec.len all
  coordinator.after.Coordinator.hear_all_loop { start := 0#usize, «end» := i3 }
    self.group self.terms.n self.terms.f self.terms.holders self.terms.long
    self.terms.slots self.roster self.table self.verifier self.schedule
    self.coins self.broken self.named self.late self.stays self.batches
    self.free self.owed self.number self.asked self.counted self.written
    self.job self.beside self.task self.signing self.docket self.riding
    self.again self.choice self.certificates self.counts rings got
    run.story.signers run.story.sources run.story.coin run.story.positions
    run.story.first run.story.shown run.story.steps run.story.hashes
    run.story.numbers run.mu run.coin run.positions run.digests run.picks
    run.signers run.missed run.shown run.cut run.e q bunches all
    { inquiry, accounts := v, blame := b } others each

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::cut_one]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.cut_one
  (self : coordinator.Coordinator) (case1 : Slice Std.U8)
  (shadows : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  (account : Option (alloc.vec.Vec Std.U8)) :
  Result (Std.U32 × (alloc.vec.Vec seed_engine.firm.account.sheet.Sheet))
  := do
  match account with
  | none => ok (0#u32, shadows)
  | some x =>
    let (o, shadows1) ← alloc.vec.Vec.pop Global shadows
    match o with
    | none => ok (0#u32, shadows1)
    | some rows =>
      let s := alloc.vec.Vec.deref x
      let r ←
        seed_engine.firm.account.prover.summarize self.roster self.group.kid
          case1 rows s
      match r with
      | core.result.Result.Ok _ => ok (0#u32, shadows1)
      | core.result.Result.Err f =>
        match f with
        | seed_engine.firm.Fault.Named set => ok (set, shadows1)
        | seed_engine.firm.Fault.Late _ => ok (0#u32, shadows1)
        | seed_engine.firm.Fault.Order => ok (0#u32, shadows1)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::cut]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.cut_loop.body
  (self : coordinator.Coordinator) (case1 : Slice Std.U8)
  (accounts : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize)
  (shadows : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.firm.account.sheet.Sheet) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i := alloc.vec.Vec.len accounts
    let i1 ← i - 1#usize
    let i2 ← i1 - k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) accounts i2
    let (i3, shadows1) ←
      coordinator.after.Coordinator.cut_one self case1 shadows o1
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, shadows1, out1))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::cut]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.cut_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (case1 : Slice Std.U8)
  (shadows : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  (accounts : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, shadows1, out1) => coordinator.after.Coordinator.cut_loop.body
      self case1 accounts iter1 shadows1 out1)
    (iter, shadows, out)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::cut]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.cut
  (self : coordinator.Coordinator) (case1 : Slice Std.U8)
  (shadows : alloc.vec.Vec seed_engine.firm.account.sheet.Sheet)
  (accounts : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result Std.U32
  := do
  let i := alloc.vec.Vec.len accounts
  coordinator.after.Coordinator.cut_loop { start := 0#usize, «end» := i } self
    case1 shadows accounts 0#u32

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::placed]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.placed_loop.body
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (blame : coordinator.Blame) («from» : Std.U32)
  (found : alloc.vec.Vec seed_engine.store.Data)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Blame ×
    Std.U32 × (alloc.vec.Vec seed_engine.store.Data) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (coordinator.Blame × Std.U32 × (alloc.vec.Vec
    seed_engine.store.Data) × (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (blame, «from», found, places))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) got i1
    let o2 ← coordinator.after.points o1
    match o2 with
    | none =>
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let o3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (alloc.vec.Vec Std.U8))) got i3
      let b := core.option.Option.is_some o3
      let blame1 ← coordinator.Blame.fault blame i2 b
      ok (cont (iter1, blame1, «from», found, places))
    | some values =>
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let i3 ← 1#u32 <<< i2
      let from1 ← lift («from» ||| i3)
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 values
      let found1 ← alloc.vec.Vec.push found (seed_engine.store.Data.Residues v)
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) places i4
      let places1 := index_mut_back values
      ok (cont (iter1, blame, from1, found1, places1))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::placed]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.placed_loop
  (iter : core.ops.range.Range Std.Usize) (blame : coordinator.Blame)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (all : alloc.vec.Vec Std.Usize) («from» : Std.U32)
  (found : alloc.vec.Vec seed_engine.store.Data)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (coordinator.Blame × Std.U32 × (alloc.vec.Vec seed_engine.store.Data)
    × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, blame1, from1, found1, places1) =>
      coordinator.after.Coordinator.placed_loop.body got all iter1 blame1 from1
      found1 places1)
    (iter, blame, «from», found, places)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::placed]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.placed
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (blame : coordinator.Blame)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let all ← seed_engine.program.members self.asked
  let places ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
      (alloc.vec.Vec.new Std.U32) self.terms.n
  let i := alloc.vec.Vec.len all
  let (blame1, «from», found, places1) ←
    coordinator.after.Coordinator.placed_loop { start := 0#usize, «end» := i }
      blame got all 0#u32 (alloc.vec.Vec.new seed_engine.store.Data) places
  let i1 ← Array.index_usize frazil.profile.PLACES 0#usize
  let s := alloc.vec.Vec.deref found
  let b ←
    seed_engine.firm.fit.fits self.terms seed_engine.program.Ring.Residue i1
      «from» s
  if b
  then
    let s1 := alloc.vec.Vec.deref found
    coordinator.after.Coordinator.decoded self run «from» s1 blame1
  else coordinator.after.Coordinator.lanes_with self run «from» places1 blame1

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::on_sums]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.on_sums_loop.body
  (self : coordinator.Coordinator) (s : story.Story)
  (z : coordinator.after.Sums) (provers : alloc.vec.Vec Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : watch.Inquiry) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × watch.Inquiry)
    watch.Inquiry)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        provers i
    let s1 ← lift (Array.to_slice z.late)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        provers i
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.fq.F)) z.sums i2
    let s2 := alloc.vec.Vec.deref v
    let r ← case.lanes (self.group, self.terms, i1) s («at», s1) s2
    let (_, out1) ← watch.Inquiry.add out r
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::on_sums]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.on_sums_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (s : story.Story) (z : coordinator.after.Sums)
  (provers : alloc.vec.Vec Std.Usize) («at» : Std.Usize) (out : watch.Inquiry)
  :
  Result watch.Inquiry
  := do
  loop
    (fun (iter1, out1) => coordinator.after.Coordinator.on_sums_loop.body self
      s z provers «at» iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::on_sums]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.on_sums
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (z : coordinator.after.Sums) («from» : Std.U32) :
  Result watch.Inquiry
  := do
  let provers ← seed_engine.program.members «from»
  let i ← coordinator.run.Run.opened run
  let «at» ← i - 1#usize
  let i1 ← lift (UScalar.cast .U8 «at»)
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← coordinator.body run.coin s s1 s2
  let s3 := alloc.vec.Vec.deref v
  let v1 ← coordinator.led 0#u8 s3
  let out ← watch.Inquiry.new «from» v1
  let i2 := alloc.vec.Vec.len provers
  coordinator.after.Coordinator.on_sums_loop { start := 0#usize, «end» := i2 }
    self run.story z provers «at» out

end frazil_robust
