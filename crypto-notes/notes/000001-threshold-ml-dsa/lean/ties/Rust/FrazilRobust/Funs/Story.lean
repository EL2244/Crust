-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.CoreSrcArrayEquality
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::story::lane_sums]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.lane_sums_loop.body
  (weights : Slice seed_engine.fq.F) (places : Slice Std.U32)
  (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F)) (alloc.vec.Vec seed_engine.fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i % lanes
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.fq.F) out i1
    let i2 ← i / lanes
    let f1 ← Slice.index_usize weights i2
    let i3 ← Slice.index_usize places i
    let f2 ← seed_engine.fq.F.scale f1 i3
    let f3 ← seed_engine.fq.F.plus f f2
    let i4 ← i % lanes
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.fq.F) out i4
    let out1 := index_mut_back f3
    ok (cont (iter1, out1))

/-- [frazil_robust::story::lane_sums]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.lane_sums_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Slice seed_engine.fq.F)
  (places : Slice Std.U32) (lanes : Std.Usize)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, out1) => story.lane_sums_loop.body weights places lanes iter1
      out1)
    (iter, out)

/-- [frazil_robust::story::lane_sums]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.lane_sums
  (group : frazil.key.Group) (weights : Slice seed_engine.fq.F)
  (places : Slice Std.U32) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  let lanes ← frazil.profile.Profile.lanes group.profile
  let i ← frazil.profile.Profile.lanes group.profile
  let out ←
    alloc.vec.from_elem seed_engine.fq.F.Insts.CoreCloneClone
      seed_engine.fq.F.ZERO i
  let i1 := Slice.len places
  story.lane_sums_loop { start := 0#usize, «end» := i1 } weights places lanes
    out

/-- [frazil_robust::story::bundle_weights]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.bundle_weights_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec seed_engine.fq.F)) (alloc.vec.Vec seed_engine.fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (f, s1) ← seed_engine.fq.F.draw s
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, s1, out1))

/-- [frazil_robust::story::bundle_weights]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.bundle_weights_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, s1, out1) => story.bundle_weights_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [frazil_robust::story::bundle_weights]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.bundle_weights
  (group : frazil.key.Group) (d : Array Std.U8 64#usize) (position : Std.Usize)
  (late : Slice Std.U8) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 1#u8 ]))
  let s1 ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 position)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, late ]))
  let s4 ← seed_engine.hash.oracle (Rust.toStr "frazil-robust/sums") s3
  let i1 ← frazil.profile.Profile.bundles group.profile
  story.bundle_weights_loop { start := 0#usize, «end» := i1 } s4
    (alloc.vec.Vec.new seed_engine.fq.F)

/-- [frazil_robust::story::{impl core::ops::drop::Drop for frazil_robust::story::Open}::drop]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Open.Insts.CoreOpsDropDrop.drop
  (self : story.Open) : Result story.Open := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.k
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes) self.p
  ok { k := v, p := v1 }

/-- [frazil_robust::story::{impl core::default::Default for frazil_robust::story::Open}::default]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Open.Insts.CoreDefaultDefault.default : Result story.Open := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.k.K
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default seed_engine.large.Six
  ok { k := v, p := v1 }

/-- [frazil_robust::story::{frazil_robust::story::Quarrel}::weights]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Quarrel.weights_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : story.Open) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    story.Open) (mldsa.keccak.Stream × story.Open))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some _ =>
    let (k, s1) ← seed_engine.k.K.draw s
    let v ← alloc.vec.Vec.push out.k k
    ok (cont (iter1, s1, { out with k := v }))

/-- [frazil_robust::story::{frazil_robust::story::Quarrel}::weights]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Quarrel.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : story.Open) :
  Result (mldsa.keccak.Stream × story.Open)
  := do
  loop
    (fun (iter1, s1, out1) => story.Quarrel.weights_loop0.body iter1 s1 out1)
    (iter, s, out)

/-- [frazil_robust::story::{frazil_robust::story::Quarrel}::weights]: loop body 1:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Quarrel.weights_loop1.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : story.Open) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    story.Open) story.Open)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (s1, s2) ← seed_engine.large.Six.draw s
    let v ← alloc.vec.Vec.push out.p s1
    ok (cont (iter1, s2, { out with p := v }))

/-- [frazil_robust::story::{frazil_robust::story::Quarrel}::weights]: loop 1:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Quarrel.weights_loop1
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : story.Open) :
  Result story.Open
  := do
  loop
    (fun (iter1, s1, out1) => story.Quarrel.weights_loop1.body iter1 s1 out1)
    (iter, s, out)

/-- [frazil_robust::story::{frazil_robust::story::Quarrel}::weights]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Quarrel.weights
  (self : story.Quarrel) (counts : Array Std.Usize 2#usize) :
  Result story.Open
  := do
  let s ← lift (Array.to_slice self.d)
  let i ← lift (UScalar.cast .U8 self.height)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice self.dl)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← seed_engine.hash.oracle (Rust.toStr "frazil-robust/weights") s3
  let out ← story.Open.Insts.CoreDefaultDefault.default
  let i1 ← Array.index_usize counts 0#usize
  let (s5, out1) ←
    story.Quarrel.weights_loop0 { start := 0#usize, «end» := i1 } s4 out
  let i2 ← Array.index_usize counts 1#usize
  story.Quarrel.weights_loop1 { start := 0#usize, «end» := i2 } s5 out1

/-- [frazil_robust::story::MASK]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.story.MASK : Std.U8 := 4#u8

/-- [frazil_robust::story::KEEPERS]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.story.KEEPERS : Std.U8 := 2#u8

/-- [frazil_robust::story::over_p]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.over_p (kind : Std.U8) : Result Bool := do
  if kind = story.KEEPERS
  then ok true
  else ok (kind = story.MASK)

/-- [frazil_robust::story::counts]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.counts_loop.body
  (bunches : Slice story.Bunch) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize)) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize bunches i
    let b1 ← Slice.index_usize bunches i
    let b2 ← story.over_p b1.kind
    let i1 ← lift (UScalar.cast_fromBool .Usize b2)
    let i2 ← Array.index_usize out i1
    let i3 ← i2 + b.count
    let a ← Array.update out i1 i3
    ok (cont (iter1, a))

/-- [frazil_robust::story::counts]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.counts_loop
  (iter : core.ops.range.Range Std.Usize) (bunches : Slice story.Bunch)
  (out : Array Std.Usize 2#usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, out1) => story.counts_loop.body bunches iter1 out1)
    (iter, out)

/-- [frazil_robust::story::counts]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.counts
  (bunches : Slice story.Bunch) : Result (Array Std.Usize 2#usize) := do
  let out := Array.repeat 2#usize 0#usize
  let i := Slice.len bunches
  story.counts_loop { start := 0#usize, «end» := i } bunches out

/-- [frazil_robust::story::{frazil_robust::story::Story}::has_coin]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.has_coin (self : story.Story) : Result Bool := do
  let («at», index) := self.coin
  let i := alloc.vec.Vec.len self.sources
  if «at» < i
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Source)
        self.sources «at»
    let i1 ← Array.index_usize frazil.items.MOST 2#usize
    let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize s.order.coins i1
    ok (index < i2)
  else ok false

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_position]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.take_position
  (self : story.Story) (b : Slice Std.U8) : Result (Bool × story.Story) := do
  let i ← Slice.index_usize b 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize b 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← Slice.index_usize b 2#usize
  let i5 ← lift (UScalar.cast .Usize i4)
  let i6 ← Slice.index_usize b 3#usize
  let i7 ← lift (UScalar.cast .Usize i6)
  let i8 ← Slice.index_usize b 4#usize
  let i9 ← lift (UScalar.cast .Usize i8)
  let i10 ← 256#usize * i9
  let i11 ← i7 + i10
  let hash := Array.repeat 48#usize 0#u8
  let sources := alloc.vec.Vec.len self.sources
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut hash)
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
      { start := 5#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let (hash1, first) ←
    if i1 < sources
    then
      do
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          items.Source) self.sources i1
      let hash2 := to_slice_mut_back s2
      ok (hash2, decide (i3 < s3.order.attempts))
    else let hash2 := to_slice_mut_back s2
         ok (hash2, false)
  let second : Bool ←
    if i5 < sources
    then
      do
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          items.Source) self.sources i5
      ok (i11 < s3.order.kits)
    else ok false
  let t ← items.Told.Insts.CoreDefaultDefault.default
  let v ←
    alloc.vec.Vec.push self.positions
      ({
         attempt := (i1, i3),
         kit := (i5, i11),
         shown := (alloc.vec.Vec.new Std.U32),
         told := t
       } : story.Position)
  let v1 ← alloc.vec.Vec.push self.hashes hash1
  ok (first && second, { self with positions := v, hashes := v1 })

/-- [frazil_robust::story::POSITION]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.story.POSITION : Std.Usize := 53#usize

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_positions]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.take_positions_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : story.Story) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Story × Bool)
    (Bool × story.Story))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, self))
  | some i =>
    let i1 ← story.POSITION * i
    let i2 ← i + 1#usize
    let i3 ← story.POSITION * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let (b1, self1) ← story.Story.take_position self s
    ok (cont (iter1, self1, good && b1))

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_positions]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.take_positions_loop
  (iter : core.ops.range.Range Std.Usize) (self : story.Story)
  (b : Slice Std.U8) (good : Bool) :
  Result (Bool × story.Story)
  := do
  loop
    (fun (iter1, self1, good1) => story.Story.take_positions_loop.body b iter1
      self1 good1)
    (iter, self, good)

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_positions]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.take_positions
  (self : story.Story) (b : Slice Std.U8) : Result (Bool × story.Story) := do
  let i := Slice.len b
  let i1 ← i / story.POSITION
  story.Story.take_positions_loop { start := 0#usize, «end» := i1 } self b true

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_steps]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.take_steps_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : story.Story) (all : Std.Usize) (waits : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Story ×
    Std.Usize × Std.Usize × Bool) (story.Story × Std.Usize × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, all, waits, good))
  | some s =>
    let i ← 2#usize * s
    let i1 ← Slice.index_usize b i
    let masked ← lift (UScalar.cast .Usize i1)
    let i2 ← 2#usize * s
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize b i3
    let released ← lift (UScalar.cast .Usize i4)
    let i5 ← masked + released
    let all1 ← all + masked
    let a := Array.repeat 64#usize 0#u8
    let v ←
      alloc.vec.Vec.push self.steps ({ d := a, masked, released } : story.Step)
    ok (cont (iter1, { self with steps := v }, all1, masked, good && ((released
      = waits) && (i5 > 0#usize))))

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_steps]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.take_steps_loop
  (iter : core.ops.range.Range Std.Usize) (self : story.Story)
  (b : Slice Std.U8) (all : Std.Usize) (waits : Std.Usize) (good : Bool) :
  Result (story.Story × Std.Usize × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, self1, all1, waits1, good1) =>
      story.Story.take_steps_loop.body b iter1 self1 all1 waits1 good1)
    (iter, self, all, waits, good)

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_steps]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.take_steps
  (self : story.Story) (b : Slice Std.U8) :
  Result ((Std.Usize × Std.Usize × Bool) × story.Story)
  := do
  let i := Slice.len b
  let i1 ← i / 2#usize
  let (self1, all, waits, good) ←
    story.Story.take_steps_loop { start := 0#usize, «end» := i1 } self b
      0#usize 0#usize true
  let i2 ← all - waits
  ok ((all, i2, good), self1)

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_source]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.take_source
  (self : story.Story) (group : frazil.key.Group) (b : Slice Std.U8)
  (r : letter.Reader) :
  Result ((core.result.Result Bool seed_engine.Abort) × story.Story ×
    letter.Reader)
  := do
  let i ← items.Source.BYTES
  let (r1, r2) ← letter.Reader.take r b i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r3 ← seed_engine.firm.tally.Birth.decode group.kid group.setup val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r4 ← items.Source.new group val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i1 ← items.Source.preparers val2
        let i2 ← lift (~~~ i1)
        let i3 ← lift (self.signers &&& i2)
        let v ← alloc.vec.Vec.push self.sources val2
        ok (core.result.Result.Ok (i3 = 0#u32), { self with sources := v }, r2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame seed_engine.Abort) residual
        ok (r5, self, r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame seed_engine.Abort) residual
      ok (r4, self, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame seed_engine.Abort) residual
    ok (r3, self, r2)

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_sources]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.take_sources_loop.body
  (group : frazil.key.Group) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : story.Story)
  (r : letter.Reader) (good : Bool) (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Story ×
    letter.Reader × Bool × (Option seed_engine.Abort)) (story.Story ×
    letter.Reader × Bool × (Option seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, r, good, fault))
  | some _ =>
    let b1 := core.option.Option.is_none fault
    if b1
    then
      let (r1, self1, r2) ← story.Story.take_source self group b r
      match r1 with
      | core.result.Result.Ok among =>
        ok (cont (iter1, self1, r2, good && among, fault))
      | core.result.Result.Err why =>
        ok (cont (iter1, self1, r2, good, some why))
    else ok (cont (iter1, self, r, good, fault))

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_sources]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.take_sources_loop
  (iter : core.ops.range.Range Std.Usize) (self : story.Story)
  (group : frazil.key.Group) (b : Slice Std.U8) (r : letter.Reader)
  (good : Bool) (fault : Option seed_engine.Abort) :
  Result (story.Story × letter.Reader × Bool × (Option seed_engine.Abort))
  := do
  loop
    (fun (iter1, self1, r1, good1, fault1) =>
      story.Story.take_sources_loop.body group b iter1 self1 r1 good1 fault1)
    (iter, self, r, good, fault)

/-- [frazil_robust::story::{frazil_robust::story::Story}::take_sources]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.take_sources
  (self : story.Story) (group : frazil.key.Group) (b : Slice Std.U8)
  (r : letter.Reader) (count : Std.Usize) :
  Result ((core.result.Result Bool seed_engine.Abort) × story.Story ×
    letter.Reader)
  := do
  let (self1, r1, good, fault) ←
    story.Story.take_sources_loop { start := 0#usize, «end» := count } self
      group b r true none
  match fault with
  | none => ok (core.result.Result.Ok good, self1, r1)
  | some why => ok (core.result.Result.Err why, self1, r1)

/-- [frazil_robust::story::{frazil_robust::story::Story}::new]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.new (signers : Std.U32) : Result story.Story := do
  let a := Array.repeat 64#usize 0#u8
  ok
    {
      signers,
      sources := (alloc.vec.Vec.new items.Source),
      coin := (0#usize, 0#usize),
      positions := (alloc.vec.Vec.new story.Position),
      first := a,
      shown := (alloc.vec.Vec.new Std.U8),
      steps := (alloc.vec.Vec.new story.Step),
      hashes := (alloc.vec.Vec.new (Array Std.U8 48#usize)),
      numbers := (alloc.vec.Vec.new Std.U64)
    }

/-- [frazil_robust::story::{frazil_robust::story::Story}::decode]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.decode
  (group : frazil.key.Group) (b : Slice Std.U8) :
  Result (core.result.Result (story.Story × story.Quarrel) seed_engine.Abort)
  := do
  let (r, r1) ← letter.Reader.number 0#usize b 4#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let signers ← lift (UScalar.cast .U32 val)
    let (r2, r3) ← letter.Reader.digest r1 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← letter.Reader.digest r3 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r6, r7) ← letter.Reader.number r5 b 1#usize
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r8, r9) ← letter.Reader.number r7 b 1#usize
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (r10, r11) ← letter.Reader.number r9 b 1#usize
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r10
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let (r12, r13) ← letter.Reader.number r11 b 1#usize
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let (r14, r15) ← letter.Reader.number r13 b 1#usize
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r14
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let out ← story.Story.new signers
                  let i ← core.num.U32.count_ones signers
                  let i1 ← lift (UScalar.cast .Usize i)
                  let i2 ← 2#usize * frazil.profile.MOST_POSITIONS
                  let i3 ← i2 + 1#usize
                  let (r16, out1, r17) ←
                    story.Story.take_sources { out with coin := (val6, val7) }
                      group b r15 val4
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r16
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    let i4 ← 2#usize * val5
                    let (r18, r19) ← letter.Reader.take r17 b i4
                    let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r18
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue val9 =>
                      let ((masked, released, counts), out2) ←
                        story.Story.take_steps out1 val9
                      let b1 ← story.Story.has_coin out2
                      let i5 ← story.POSITION * masked
                      let i6 ←
                        lift (UScalar.cast_fromBool .Usize ((((((i1 =
                          group.profile.t) && (val4 <= i3)) && val8) && counts)
                          && ((masked <= frazil.profile.MOST_POSITIONS) &&
                          (val3 <= released))) && b1))
                      let i7 ← i5 * i6
                      let (r20, r21) ← letter.Reader.take r19 b i7
                      let cf10 ← core.result.Result.Insts.CoreOpsTry.branch r20
                      match cf10 with
                      | core.ops.control_flow.ControlFlow.Continue val10 =>
                        let (items1, out3) ←
                          story.Story.take_positions out2 val10
                        if (((((i1 = group.profile.t) && (val4 <= i3)) && val8)
                          && counts) && ((masked <=
                          frazil.profile.MOST_POSITIONS) && (val3 <=
                          released))) && b1
                        then
                          if items1
                          then
                            let s ← letter.Reader.rest r21 b
                            let r22 ← seed_engine.large.take s released
                            let cf11 ←
                              core.result.Result.Insts.CoreOpsTry.branch r22
                            match cf11 with
                            | core.ops.control_flow.ControlFlow.Continue val11
                              =>
                              ok (core.result.Result.Ok
                                ({ out3 with numbers := val11 },
                                { d := val1, height := val3, dl := val2 }))
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                                (story.Story × story.Quarrel)
                                (core.convert.FromSame seed_engine.Abort)
                                residual
                          else
                            ok (core.result.Result.Err seed_engine.Abort.Order)
                        else
                          ok (core.result.Result.Err seed_engine.Abort.Order)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (story.Story × story.Quarrel) (core.convert.FromSame
                          seed_engine.Abort) residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (story.Story × story.Quarrel) (core.convert.FromSame
                        seed_engine.Abort) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (story.Story × story.Quarrel) (core.convert.FromSame
                      seed_engine.Abort) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (story.Story × story.Quarrel) (core.convert.FromSame
                    seed_engine.Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (story.Story × story.Quarrel) (core.convert.FromSame
                  seed_engine.Abort) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (story.Story × story.Quarrel) (core.convert.FromSame
                seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (story.Story × story.Quarrel) (core.convert.FromSame
              seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (story.Story × story.Quarrel) (core.convert.FromSame
            seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (story.Story × story.Quarrel) (core.convert.FromSame
          seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (story.Story × story.Quarrel) (core.convert.FromSame seed_engine.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (story.Story × story.Quarrel) (core.convert.FromSame seed_engine.Abort)
      residual

/-- [frazil_robust::story::BODY]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.story.BODY : Std.U8 := 3#u8

/-- [frazil_robust::story::KEYS]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.story.KEYS : Std.U8 := 1#u8

/-- [frazil_robust::story::{frazil_robust::story::Step}::bunches]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Step.bunches_loop0.body
  (self : story.Step) (p : frazil.profile.Profile)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec story.Bunch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    story.Bunch)) (alloc.vec.Vec story.Bunch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some position =>
    let out1 ←
      alloc.vec.Vec.push out
        ({
           d := self.d,
           kind := story.BODY,
           position,
           «end» := 0#usize,
           count := p.t
         } : story.Bunch)
    ok (cont (iter1, out1))

/-- [frazil_robust::story::{frazil_robust::story::Step}::bunches]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Step.bunches_loop0
  (self : story.Step) (iter : core.ops.range.Range Std.Usize)
  (p : frazil.profile.Profile) (out : alloc.vec.Vec story.Bunch) :
  Result (alloc.vec.Vec story.Bunch)
  := do
  loop
    (fun (iter1, out1) => story.Step.bunches_loop0.body self p iter1 out1)
    (iter, out)

/-- [frazil_robust::story::{frazil_robust::story::Step}::bunches]: loop body 1:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Step.bunches_loop1.body
  (self : story.Step) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec story.Bunch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    story.Bunch)) (alloc.vec.Vec story.Bunch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some position =>
    let out1 ←
      alloc.vec.Vec.push out
        ({
           d := self.d,
           kind := story.MASK,
           position,
           «end» := 0#usize,
           count := 1#usize
         } : story.Bunch)
    ok (cont (iter1, out1))

/-- [frazil_robust::story::{frazil_robust::story::Step}::bunches]: loop 1:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Step.bunches_loop1
  (self : story.Step) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec story.Bunch) :
  Result (alloc.vec.Vec story.Bunch)
  := do
  loop
    (fun (iter1, out1) => story.Step.bunches_loop1.body self iter1 out1)
    (iter, out)

/-- [frazil_robust::story::{frazil_robust::story::Step}::bunches]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Step.bunches
  (self : story.Step) (p : frazil.profile.Profile)
  (p1 : (Std.Usize × Std.Usize)) (height : Std.Usize)
  (out : alloc.vec.Vec story.Bunch) :
  Result (alloc.vec.Vec story.Bunch)
  := do
  let (masked, released) := p1
  let «end» ← released + self.released
  let (p2, out1) ←
    if released = 0#usize
    then
      if «end» > 0#usize
      then
        do
        let out2 ←
          alloc.vec.Vec.push out
            ({
               d := self.d,
               kind := story.KEYS,
               position := 0#usize,
               «end» := 0#usize,
               count := p.t
             } : story.Bunch)
        ok (p, out2)
      else ok (p, out)
    else ok (p, out)
  let (p3, out2) ←
    if «end» > released
    then
      do
      let i ← p2.f + 1#usize
      let out3 ←
        alloc.vec.Vec.push out1
          ({
             d := self.d,
             kind := story.KEEPERS,
             position := released,
             «end»,
             count := i
           } : story.Bunch)
      ok (p2, out3)
    else ok (p2, out1)
  let i ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize «end» height
  let out3 ←
    story.Step.bunches_loop0 self { start := released, «end» := i } p3 out2
  let i1 ← masked + self.masked
  story.Step.bunches_loop1 self { start := masked, «end» := i1 } out3

/-- [frazil_robust::story::COIN]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.story.COIN : Std.U8 := 0#u8

/-- [frazil_robust::story::{frazil_robust::story::Story}::bunches]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.bunches_loop.body
  (v : alloc.vec.Vec story.Step) (group : frazil.key.Group)
  (height : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (masked : Std.Usize) (released : Std.Usize) (out : alloc.vec.Vec story.Bunch)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × (alloc.vec.Vec story.Bunch)) (alloc.vec.Vec story.Bunch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step) v
        s
    let out1 ←
      story.Step.bunches s1 group.profile (masked, released) height out
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step) v
        s
    let masked1 ← masked + s2.masked
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step) v
        s
    let released1 ← released + s3.released
    ok (cont (iter1, masked1, released1, out1))

/-- [frazil_robust::story::{frazil_robust::story::Story}::bunches]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.bunches_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec story.Step)
  (group : frazil.key.Group) (height : Std.Usize) (masked : Std.Usize)
  (released : Std.Usize) (out : alloc.vec.Vec story.Bunch) :
  Result (alloc.vec.Vec story.Bunch)
  := do
  loop
    (fun (iter1, masked1, released1, out1) => story.Story.bunches_loop.body v
      group height iter1 masked1 released1 out1)
    (iter, masked, released, out)

/-- [frazil_robust::story::{frazil_robust::story::Story}::bunches]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.bunches
  (self : story.Story) (group : frazil.key.Group) (height : Std.Usize) :
  Result (alloc.vec.Vec story.Bunch)
  := do
  let out ←
    alloc.vec.Vec.push (alloc.vec.Vec.new story.Bunch)
      ({
         d := self.first,
         kind := story.COIN,
         position := 0#usize,
         «end» := 0#usize,
         count := 2#usize
       } : story.Bunch)
  let i := alloc.vec.Vec.len self.steps
  story.Story.bunches_loop { start := 0#usize, «end» := i } self.steps group
    height 0#usize 0#usize out

/-- [frazil_robust::story::{frazil_robust::story::Quarrel}::masks]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Quarrel.masks
  (self : story.Quarrel) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice self.d)
  let i ← lift (UScalar.cast .U8 self.height)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice self.dl)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-robust/sketch") s3

/-- [frazil_robust::story::{frazil_robust::story::Quarrel}::mask]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Quarrel.mask
  (j : Std.Usize) (l : Std.Usize) (ring : Std.Usize) :
  Result frazil.sources.Want
  := do
  let (low, high) ← if j < l
                    then ok (j, l)
                    else ok (l, j)
  let i ← 32#usize * low
  let i1 ← i + high
  let i2 ← 5#usize * i1
  let i3 ← 2#usize * ring
  let i4 ← i2 + i3
  let i5 ← 1#u32 <<< j
  let i6 ← 1#u32 <<< l
  let i7 ← lift (i5 ||| i6)
  ok { block := i4, slot := 0#usize, owner := i7 }

/-- [frazil_robust::story::{frazil_robust::story::Open}::under]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Open.under_loop.body
  (v : alloc.vec.Vec seed_engine.large.Six) (weights : story.Open)
  (iter : core.ops.range.Range Std.Usize) (p : seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.large.Six) (story.Open × seed_engine.large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, p))
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) v i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) weights.p i
    let s2 ← seed_engine.large.Six.times s s1
    let p1 ← seed_engine.large.Six.plus p s2
    ok (cont (iter1, p1))

/-- [frazil_robust::story::{frazil_robust::story::Open}::under]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Open.under_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.large.Six) (weights : story.Open)
  (p : seed_engine.large.Six) :
  Result (story.Open × seed_engine.large.Six)
  := do
  loop
    (fun (iter1, p1) => story.Open.under_loop.body v weights iter1 p1)
    (iter, p)

/-- [frazil_robust::story::{frazil_robust::story::Open}::under]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Open.under
  (self : story.Open) (weights : story.Open) :
  Result (seed_engine.k.K × seed_engine.large.Six)
  := do
  let p ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len self.p
  let (weights1, p1) ←
    story.Open.under_loop { start := 0#usize, «end» := i } self.p weights p
  let s := alloc.vec.Vec.deref self.k
  let s1 := alloc.vec.Vec.deref weights1.k
  let k ← seed_engine.k.K.dot s s1
  ok (k, p1)

/-- [frazil_robust::story::{frazil_robust::story::Story}::encode]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.encode_loop0.body
  (counts : Array Std.Usize 5#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize counts i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [frazil_robust::story::{frazil_robust::story::Story}::encode]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (counts : Array Std.Usize 5#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => story.Story.encode_loop0.body counts iter1 out1)
    (iter, out)

/-- [frazil_robust::story::{frazil_robust::story::Story}::encode]: loop body 1:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.encode_loop1.body
  (v : alloc.vec.Vec items.Source) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Source)
        v i
    let v1 ← seed_engine.firm.tally.Birth.encode s.birth
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [frazil_robust::story::{frazil_robust::story::Story}::encode]: loop 1:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.encode_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec items.Source)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => story.Story.encode_loop1.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::story::{frazil_robust::story::Story}::encode]: loop body 2:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.encode_loop2.body
  (v : alloc.vec.Vec story.Step) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step) v
        s
    let i ← lift (UScalar.cast .U8 s1.masked)
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step) v
        s
    let i1 ← lift (UScalar.cast .U8 s2.released)
    let s3 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
    ok (cont (iter1, out1))

/-- [frazil_robust::story::{frazil_robust::story::Story}::encode]: loop 2:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.encode_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec story.Step)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => story.Story.encode_loop2.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::story::{frazil_robust::story::Story}::encode]: loop body 3:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.encode_loop3.body
  (v : alloc.vec.Vec story.Position)
  (v1 : alloc.vec.Vec (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        story.Position) v i
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        story.Position) v i
    let (i1, i2) := p.attempt
    let i3 ← lift (UScalar.cast .U8 i1)
    let i4 ← lift (UScalar.cast .U8 i2)
    let (i5, i6) := p1.kit
    let i7 ← lift (UScalar.cast .U8 i5)
    let i8 ← lift (UScalar.cast .U8 i6)
    let i9 ← i6 >>> 8#i32
    let i10 ← lift (UScalar.cast .U8 i9)
    let s ← lift (Array.to_slice (Array.make 5#usize [ i3, i4, i7, i8, i10 ]))
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        48#usize)) v1 i
    let s1 ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [frazil_robust::story::{frazil_robust::story::Story}::encode]: loop 3:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.encode_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec story.Position)
  (v1 : alloc.vec.Vec (Array Std.U8 48#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => story.Story.encode_loop3.body v v1 iter1 out1)
    (iter, out)

/-- [frazil_robust::story::{frazil_robust::story::Story}::encode]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.encode
  (self : story.Story) (q : story.Quarrel) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U32.to_le_bytes self.signers)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice q.d)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 ← lift (Array.to_slice q.dl)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  let i := alloc.vec.Vec.len self.sources
  let i1 := alloc.vec.Vec.len self.steps
  let (i2, i3) := self.coin
  let s3 ←
    lift (Array.to_slice (Array.make 5#usize [ q.height, i, i1, i2, i3 ]))
  let i4 := Slice.len s3
  let out3 ←
    story.Story.encode_loop0 { start := 0#usize, «end» := i4 } out2
      (Array.make 5#usize [ q.height, i, i1, i2, i3 ])
  let i5 := alloc.vec.Vec.len self.sources
  let out4 ←
    story.Story.encode_loop1 { start := 0#usize, «end» := i5 } self.sources
      out3
  let i6 := alloc.vec.Vec.len self.steps
  let out5 ←
    story.Story.encode_loop2 { start := 0#usize, «end» := i6 } self.steps out4
  let i7 := alloc.vec.Vec.len self.hashes
  let out6 ←
    story.Story.encode_loop3 { start := 0#usize, «end» := i7 } self.positions
      self.hashes out5
  let s4 := alloc.vec.Vec.deref self.numbers
  seed_engine.wire.put_wide out6 s4 49#usize

/-- [frazil_robust::story::{frazil_robust::story::Story}::sent_under]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.sent_under_loop.body
  (v : alloc.vec.Vec story.Step) (position : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («end» : Std.Usize)
  (out : Option (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Option
    (Array Std.U8 64#usize))) (Option (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step) v
        s
    let end1 ← «end» + s1.released
    let b := core.option.Option.is_none out
    if b
    then
      if position < end1
      then
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            story.Step) v s
        ok (cont (iter1, end1, some s2.d))
      else ok (cont (iter1, end1, out))
    else ok (cont (iter1, end1, out))

/-- [frazil_robust::story::{frazil_robust::story::Story}::sent_under]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.sent_under_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec story.Step)
  (position : Std.Usize) («end» : Std.Usize)
  (out : Option (Array Std.U8 64#usize)) :
  Result (Option (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, end1, out1) => story.Story.sent_under_loop.body v position
      iter1 end1 out1)
    (iter, «end», out)

/-- [frazil_robust::story::{frazil_robust::story::Story}::sent_under]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.sent_under
  (self : story.Story) (position : Std.Usize) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let i := alloc.vec.Vec.len self.steps
  story.Story.sent_under_loop { start := 0#usize, «end» := i } self.steps
    position 0#usize none

/-- [frazil_robust::story::{frazil_robust::story::Open}::draw]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Open.draw
  (self : story.Open) (kind : Std.U8) (s : mldsa.keccak.Stream) :
  Result (story.Open × mldsa.keccak.Stream)
  := do
  match kind with
  | 2#uscalar =>
    let (s1, s2) ← seed_engine.large.Six.draw s
    let v ← alloc.vec.Vec.push self.p s1
    ok ({ self with p := v }, s2)
  | 4#uscalar =>
    let (i, s1) ← seed_engine.large.draw s
    let s2 ← seed_engine.large.Six.embed i
    let v ← alloc.vec.Vec.push self.p s2
    ok ({ self with p := v }, s1)
  | _ =>
    let (k, s1) ← seed_engine.k.K.draw s
    let v ← alloc.vec.Vec.push self.k k
    ok ({ self with k := v }, s1)

/-- [frazil_robust::story::{frazil_robust::story::Open}::fill]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Open.fill_loop.body
  (i : Std.U8) (iter : core.ops.range.Range Std.Usize) (self : story.Open)
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Open ×
    mldsa.keccak.Stream) story.Open)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some _ =>
    let (self1, s1) ← story.Open.draw self i s
    ok (cont (iter1, self1, s1))

/-- [frazil_robust::story::{frazil_robust::story::Open}::fill]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Open.fill_loop
  (iter : core.ops.range.Range Std.Usize) (self : story.Open) (i : Std.U8)
  (s : mldsa.keccak.Stream) :
  Result story.Open
  := do
  loop
    (fun (iter1, self1, s1) => story.Open.fill_loop.body i iter1 self1 s1)
    (iter, self, s)

/-- [frazil_robust::story::{frazil_robust::story::Open}::fill]:
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Open.fill
  (self : story.Open) (b : story.Bunch) (s : mldsa.keccak.Stream) :
  Result story.Open
  := do
  story.Open.fill_loop { start := 0#usize, «end» := b.count } self b.kind s

/-- [frazil_robust::story::pads]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.pads
  (layer : Array Std.U8 32#usize) (kid : Array Std.U8 64#usize)
  (t : ((Array Std.U8 64#usize) × Std.U8 × Std.Usize)) (j : Std.Usize)
  (l : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let (d, kind, position) := t
  let ends ←
    if j < l
    then
      do
      let i ← lift (UScalar.cast .U8 j)
      let i1 ← lift (UScalar.cast .U8 l)
      ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
    else
      do
      let i ← lift (UScalar.cast .U8 l)
      let i1 ← lift (UScalar.cast .U8 j)
      ok (Array.make 2#usize [ i, i1 ] : Array Std.U8 2#usize)
  let s ← lift (Array.to_slice kid)
  let s1 ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 position)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ kind, i ]))
  let s3 ← lift (Array.to_slice ends)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  seed_engine.hash.prf layer (Rust.toStr "frazil/pad") s4

/-- [frazil_robust::story::{frazil_robust::story::Open}::pads]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Open.pads_loop.body
  (layer : Array Std.U8 32#usize) (kid : Array Std.U8 64#usize)
  (bunches : Slice story.Bunch) (j : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : story.Open) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Open)
    story.Open)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize bunches i
    let s ← story.pads layer kid (b.d, b.kind, b.position) j l
    let out1 ← story.Open.fill out b s
    ok (cont (iter1, out1))

/-- [frazil_robust::story::{frazil_robust::story::Open}::pads]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Open.pads_loop
  (iter : core.ops.range.Range Std.Usize) (layer : Array Std.U8 32#usize)
  (kid : Array Std.U8 64#usize) (bunches : Slice story.Bunch) (j : Std.Usize)
  (l : Std.Usize) (out : story.Open) :
  Result story.Open
  := do
  loop
    (fun (iter1, out1) => story.Open.pads_loop.body layer kid bunches j l iter1
      out1)
    (iter, out)

/-- [frazil_robust::story::{frazil_robust::story::Open}::pads]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Open.pads
  (layer : Array Std.U8 32#usize) (kid : Array Std.U8 64#usize)
  (bunches : Slice story.Bunch) (j : Std.Usize) (l : Std.Usize) :
  Result story.Open
  := do
  let sizes ← story.counts bunches
  let i ← Array.index_usize sizes 0#usize
  let v := alloc.vec.Vec.with_capacity seed_engine.k.K i
  let i1 ← Array.index_usize sizes 1#usize
  let v1 := alloc.vec.Vec.with_capacity seed_engine.large.Six i1
  let i2 := Slice.len bunches
  story.Open.pads_loop { start := 0#usize, «end» := i2 } layer kid bunches j l
    { k := v, p := v1 }

/-- [frazil_robust::story::{frazil_robust::story::Story}::d]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.d (self : story.Story) : Result (Array Std.U8 64#usize) := do
  let b ← alloc.vec.Vec.is_empty Global self.steps
  if b
  then ok self.first
  else
    let i := alloc.vec.Vec.len self.steps
    let i1 ← i - 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Step)
        self.steps i1
    ok s.d

/-- [frazil_robust::story::{frazil_robust::story::Quarrel}::digest]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Quarrel.digest
  (self : story.Quarrel) (kid : Array Std.U8 64#usize)
  (p : (Std.Usize × Std.Usize)) (ring : Std.Usize) (count : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let (j, l) := p
  let i ← lift (UScalar.cast .U8 j)
  let i1 ← lift (UScalar.cast .U8 l)
  let i2 ← lift (UScalar.cast .U8 ring)
  let i3 ← lift (UScalar.cast .U8 self.height)
  let i4 ← lift (UScalar.cast .U16 count)
  let count1 ← lift (core.num.U16.to_le_bytes i4)
  let s ← lift (Array.to_slice kid)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ i, i1, i2 ]))
  let s2 ← lift (Array.to_slice self.d)
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ i3 ]))
  let s4 ← lift (Array.to_slice self.dl)
  let s5 ← lift (Array.to_slice count1)
  let s6 ← lift (Array.to_slice (Array.make 6#usize [ s, s1, s2, s3, s4, s5 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-robust/pair") s6

/-- [frazil_robust::story::RINGS]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.story.RINGS : Array seed_engine.program.Ring 2#usize :=
  Array.make 2#usize [
    seed_engine.program.Ring.K, seed_engine.program.Ring.Large6
    ]

/-- [frazil_robust::story::SKETCH_BYTES]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible]
def _root_.frazil_robust.story.SKETCH_BYTES : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 32#usize, seed_engine.large.Six.BYTES ]

/-- [frazil_robust::story::{frazil_robust::story::Story}::source]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Story.source_loop.body
  (self : story.Story) (source : items.Source) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize (Std.U32 × (alloc.vec.Vec items.Source) ×
    (Std.Usize × Std.Usize) × (alloc.vec.Vec story.Position) × (Array Std.U8
    64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec story.Step) ×
    (alloc.vec.Vec (Array Std.U8 48#usize)) × (alloc.vec.Vec Std.U64) ×
    items.Source × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.sources
  if «at» < i
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Source)
        self.sources «at»
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 s.rid
        source.rid
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else
      ok (done (self.signers, self.sources, self.coin, self.positions,
        self.first, self.shown, self.steps, self.hashes, self.numbers, source,
        «at»))
  else
    ok (done (self.signers, self.sources, self.coin, self.positions,
      self.first, self.shown, self.steps, self.hashes, self.numbers, source,
      «at»))

/-- [frazil_robust::story::{frazil_robust::story::Story}::source]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Story.source_loop
  (self : story.Story) (source : items.Source) («at» : Std.Usize) :
  Result (Std.U32 × (alloc.vec.Vec items.Source) × (Std.Usize × Std.Usize) ×
    (alloc.vec.Vec story.Position) × (Array Std.U8 64#usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec story.Step) × (alloc.vec.Vec (Array Std.U8
    48#usize)) × (alloc.vec.Vec Std.U64) × items.Source × Std.Usize)
  := do
  loop
    (fun at1 => story.Story.source_loop.body self source at1)
    «at»

/-- [frazil_robust::story::{frazil_robust::story::Story}::source]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.source
  (self : story.Story) (source : items.Source) :
  Result (Std.Usize × story.Story)
  := do
  let (i, v, p, v1, a, v2, v3, v4, v5, source1, «at») ←
    story.Story.source_loop self source 0#usize
  let i1 := alloc.vec.Vec.len v
  if «at» = i1
  then
    let s ← items.Source.Insts.CoreCloneClone.clone source1
    let v6 ← alloc.vec.Vec.push v s
    ok («at»,
      {
        signers := i,
        sources := v6,
        coin := p,
        positions := v1,
        first := a,
        shown := v2,
        steps := v3,
        hashes := v4,
        numbers := v5
      })
  else
    ok («at»,
      {
        signers := i,
        sources := v,
        coin := p,
        positions := v1,
        first := a,
        shown := v2,
        steps := v3,
        hashes := v4,
        numbers := v5
      })

/-- [frazil_robust::story::unsent]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.unsent : Result (Array story.Open 5#usize) := do
  let o ← story.Open.Insts.CoreDefaultDefault.default
  let o1 ← story.Open.Insts.CoreDefaultDefault.default
  let o2 ← story.Open.Insts.CoreDefaultDefault.default
  let o3 ← story.Open.Insts.CoreDefaultDefault.default
  let o4 ← story.Open.Insts.CoreDefaultDefault.default
  ok (Array.make 5#usize [ o, o1, o2, o3, o4 ])

/-- [frazil_robust::story::{frazil_robust::story::Open}::put]: loop body 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Open.put_loop0.body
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

/-- [frazil_robust::story::{frazil_robust::story::Open}::put]: loop 0:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Open.put_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => story.Open.put_loop0.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::story::{frazil_robust::story::Open}::put]: loop body 1:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.story.Open.put_loop1.body
  (v : alloc.vec.Vec seed_engine.large.Six)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) v i
    let out1 ← seed_engine.large.Six.encode s out
    ok (cont (iter1, out1))

/-- [frazil_robust::story::{frazil_robust::story::Open}::put]: loop 1:
    Source: 'frazil-robust/src/story.rs' -/
@[rust_loop]
def _root_.frazil_robust.story.Open.put_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec seed_engine.large.Six) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => story.Open.put_loop1.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::story::{frazil_robust::story::Open}::put]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Open.put
  (self : story.Open) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.k
  let out1 ← story.Open.put_loop0 { start := 0#usize, «end» := i } self.k out
  let i1 := alloc.vec.Vec.len self.p
  story.Open.put_loop1 { start := 0#usize, «end» := i1 } self.p out1

/-- [frazil_robust::story::{frazil_robust::story::Open}::add]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Open.add
  (self : story.Open) (sent : story.Open) (b : story.Bunch) («at» : Std.Usize)
  :
  Result story.Open
  := do
  let b1 ← story.over_p b.kind
  if b1
  then
    let i ← «at» + b.count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.large.Six) sent.p { start := «at», «end» := i }
    let v ←
      alloc.vec.Vec.extend_from_slice
        seed_engine.large.Six.Insts.CoreCloneClone self.p s
    ok { self with p := v }
  else
    let s := alloc.vec.Vec.deref sent.k
    let v ←
      alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone
        self.k s
    ok { self with k := v }

/-- [frazil_robust::story::TAG]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.story.TAG : Std.Usize := 16#usize

/-- [frazil_robust::story::tag]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.tag
  (d : Array Std.U8 64#usize) (position : Std.Usize) (j : Std.Usize)
  (kind : Std.U8) (key : Slice Std.U8) :
  Result (Array Std.U8 16#usize)
  := do
  let out := Array.repeat 16#usize 0#u8
  let s ← lift (Array.to_slice d)
  let i ← lift (UScalar.cast .U8 position)
  let i1 ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ i, i1, kind ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, key ]))
  let s3 ← seed_engine.hash.oracle (Rust.toStr "frazil-robust/tag") s2
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  ok (to_slice_mut_back s5)

/-- [frazil_robust::story::CHAIN]
    Source: 'frazil-robust/src/story.rs' -/
@[global_simps, irreducible] def _root_.frazil_robust.story.CHAIN : Std.U8 := 2#u8

/-- [frazil_robust::story::{frazil_robust::story::Quarrel}::seen]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Quarrel.seen
  (self : story.Quarrel) (count : Std.Usize) (whole : Bool) :
  Result (story.Quarrel × Std.Usize)
  := do
  if whole
  then ok (self, count)
  else
    let a := Array.repeat 64#usize 0#u8
    ok ({ self with d := a, height := 0#usize }, 0#usize)

/-- Trait implementation: [frazil_robust::story::{impl core::marker::StructuralPartialEq for frazil_robust::story::Position}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Position.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq story.Position := {
}

/-- [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Position> for frazil_robust::story::Position}::eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Position.Insts.CoreCmpPartialEqPosition.eq
  (self : story.Position) (other : story.Position) : Result Bool := do
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
      core.cmp.PartialEqUsize self.attempt other.attempt
  if b
  then
    let b1 ←
      Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
        core.cmp.PartialEqUsize self.kit other.kit
    if b1
    then
      let b2 ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 self.shown
          other.shown
      if b2
      then items.Told.Insts.CoreCmpPartialEqTold.eq self.told other.told
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Position> for frazil_robust::story::Position}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
impl_def story.Position.Insts.CoreCmpPartialEqPosition : core.cmp.PartialEq
  story.Position story.Position := {
  eq := story.Position.Insts.CoreCmpPartialEqPosition.eq
  ne := core.cmp.PartialEq.ne.trait_default
    story.Position.Insts.CoreCmpPartialEqPosition
}

/-- [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Position}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Position.Insts.CoreCmpEq.assert_fields_are_eq
  (self : story.Position) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Position}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Position.Insts.CoreCmpEq : core.cmp.Eq story.Position := {
  partialEqInst := story.Position.Insts.CoreCmpPartialEqPosition
  assert_fields_are_eq := story.Position.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_robust::story::{impl core::clone::Clone for frazil_robust::story::Step}::clone]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Step.Insts.CoreCloneClone.clone
  (self : story.Step) : Result story.Step := do
  ok self

/-- Trait implementation: [frazil_robust::story::{impl core::clone::Clone for frazil_robust::story::Step}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Step.Insts.CoreCloneClone : core.clone.Clone story.Step := {
  clone := story.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::story::{impl core::marker::Copy for frazil_robust::story::Step}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Step.Insts.CoreMarkerCopy : core.marker.Copy story.Step := {
  cloneInst := story.Step.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_robust::story::{impl core::marker::StructuralPartialEq for frazil_robust::story::Step}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq story.Step := {
}

/-- [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Step> for frazil_robust::story::Step}::eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Step.Insts.CoreCmpPartialEqStep.eq
  (self : story.Step) (other : story.Step) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.d other.d
  if b
  then
    if self.masked = other.masked
    then ok (self.released = other.released)
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Step> for frazil_robust::story::Step}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
impl_def story.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq story.Step
  story.Step := {
  eq := story.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    story.Step.Insts.CoreCmpPartialEqStep
}

/-- [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Step}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : story.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Step}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Step.Insts.CoreCmpEq : core.cmp.Eq story.Step := {
  partialEqInst := story.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := story.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [frazil_robust::story::{impl core::marker::StructuralPartialEq for frazil_robust::story::Story}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Story.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq story.Story := {
}

/-- [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Story> for frazil_robust::story::Story}::eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.Insts.CoreCmpPartialEqStory.eq
  (self : story.Story) (other : story.Story) : Result Bool := do
  if self.signers = other.signers
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq
        items.Source.Insts.CoreCmpPartialEqSource self.sources other.sources
    if b
    then
      let b1 ←
        Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
          core.cmp.PartialEqUsize self.coin other.coin
      if b1
      then
        let b2 ←
          alloc.vec.partial_eq.PartialEqVec.eq
            story.Position.Insts.CoreCmpPartialEqPosition self.positions
            other.positions
        if b2
        then
          let b3 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              self.first other.first
          if b3
          then
            let b4 ←
              alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8
                self.shown other.shown
            if b4
            then
              let b5 ←
                alloc.vec.partial_eq.PartialEqVec.eq
                  story.Step.Insts.CoreCmpPartialEqStep self.steps other.steps
              if b5
              then
                let b6 ←
                  alloc.vec.partial_eq.PartialEqVec.eq
                    (Array.Insts.CoreCmpPartialEqArray 48#usize
                    core.cmp.PartialEqU8) self.hashes other.hashes
                if b6
                then
                  alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64
                    self.numbers other.numbers
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Story> for frazil_robust::story::Story}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
impl_def story.Story.Insts.CoreCmpPartialEqStory : core.cmp.PartialEq
  story.Story story.Story := {
  eq := story.Story.Insts.CoreCmpPartialEqStory.eq
  ne := core.cmp.PartialEq.ne.trait_default
    story.Story.Insts.CoreCmpPartialEqStory
}

/-- [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Story}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Story.Insts.CoreCmpEq.assert_fields_are_eq
  (self : story.Story) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Story}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Story.Insts.CoreCmpEq : core.cmp.Eq story.Story := {
  partialEqInst := story.Story.Insts.CoreCmpPartialEqStory
  assert_fields_are_eq := story.Story.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_robust::story::{impl core::clone::Clone for frazil_robust::story::Bunch}::clone]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Bunch.Insts.CoreCloneClone.clone
  (self : story.Bunch) : Result story.Bunch := do
  ok self

/-- Trait implementation: [frazil_robust::story::{impl core::clone::Clone for frazil_robust::story::Bunch}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Bunch.Insts.CoreCloneClone : core.clone.Clone story.Bunch := {
  clone := story.Bunch.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::story::{impl core::marker::Copy for frazil_robust::story::Bunch}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Bunch.Insts.CoreMarkerCopy : core.marker.Copy story.Bunch := {
  cloneInst := story.Bunch.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_robust::story::{impl core::marker::StructuralPartialEq for frazil_robust::story::Bunch}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Bunch.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq story.Bunch := {
}

/-- [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Bunch> for frazil_robust::story::Bunch}::eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Bunch.Insts.CoreCmpPartialEqBunch.eq
  (self : story.Bunch) (other : story.Bunch) : Result Bool := do
  if self.kind = other.kind
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.d other.d
    if b
    then
      if self.position = other.position
      then
        if self.end = other.end
        then ok (self.count = other.count)
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Bunch> for frazil_robust::story::Bunch}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
impl_def story.Bunch.Insts.CoreCmpPartialEqBunch : core.cmp.PartialEq
  story.Bunch story.Bunch := {
  eq := story.Bunch.Insts.CoreCmpPartialEqBunch.eq
  ne := core.cmp.PartialEq.ne.trait_default
    story.Bunch.Insts.CoreCmpPartialEqBunch
}

/-- [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Bunch}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Bunch.Insts.CoreCmpEq.assert_fields_are_eq
  (self : story.Bunch) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Bunch}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Bunch.Insts.CoreCmpEq : core.cmp.Eq story.Bunch := {
  partialEqInst := story.Bunch.Insts.CoreCmpPartialEqBunch
  assert_fields_are_eq := story.Bunch.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_robust::story::{impl core::clone::Clone for frazil_robust::story::Open}::clone]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Open.Insts.CoreCloneClone.clone
  (self : story.Open) : Result story.Open := do
  let v ← alloc.vec.CloneVec.clone seed_engine.k.K.Insts.CoreCloneClone self.k
  let v1 ←
    alloc.vec.CloneVec.clone seed_engine.large.Six.Insts.CoreCloneClone self.p
  ok { k := v, p := v1 }

/-- Trait implementation: [frazil_robust::story::{impl core::clone::Clone for frazil_robust::story::Open}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Open.Insts.CoreCloneClone : core.clone.Clone story.Open := {
  clone := story.Open.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::story::{impl core::default::Default for frazil_robust::story::Open}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Open.Insts.CoreDefaultDefault : core.default.Default story.Open := {
  default := story.Open.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil_robust::story::{impl core::ops::drop::Drop for frazil_robust::story::Open}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Open.Insts.CoreOpsDropDrop : core.ops.drop.Drop story.Open := {
  drop := story.Open.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_robust::story::{impl core::clone::Clone for frazil_robust::story::Quarrel}::clone]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Quarrel.Insts.CoreCloneClone.clone
  (self : story.Quarrel) : Result story.Quarrel := do
  ok self

/-- Trait implementation: [frazil_robust::story::{impl core::clone::Clone for frazil_robust::story::Quarrel}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Quarrel.Insts.CoreCloneClone : core.clone.Clone story.Quarrel := {
  clone := story.Quarrel.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::story::{impl core::marker::Copy for frazil_robust::story::Quarrel}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Quarrel.Insts.CoreMarkerCopy : core.marker.Copy story.Quarrel := {
  cloneInst := story.Quarrel.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_robust::story::{impl core::marker::StructuralPartialEq for frazil_robust::story::Quarrel}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Quarrel.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq story.Quarrel := {
}

/-- [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Quarrel> for frazil_robust::story::Quarrel}::eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Quarrel.Insts.CoreCmpPartialEqQuarrel.eq
  (self : story.Quarrel) (other : story.Quarrel) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.d other.d
  if b
  then
    if self.height = other.height
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.dl
        other.dl
    else ok false
  else ok false

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::PartialEq<frazil_robust::story::Quarrel> for frazil_robust::story::Quarrel}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
impl_def story.Quarrel.Insts.CoreCmpPartialEqQuarrel : core.cmp.PartialEq
  story.Quarrel story.Quarrel := {
  eq := story.Quarrel.Insts.CoreCmpPartialEqQuarrel.eq
  ne := core.cmp.PartialEq.ne.trait_default
    story.Quarrel.Insts.CoreCmpPartialEqQuarrel
}

/-- [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Quarrel}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/story.rs' -/
def _root_.frazil_robust.story.Quarrel.Insts.CoreCmpEq.assert_fields_are_eq
  (self : story.Quarrel) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::story::{impl core::cmp::Eq for frazil_robust::story::Quarrel}]
    Source: 'frazil-robust/src/story.rs' -/
@[reducible]
def _root_.frazil_robust.story.Quarrel.Insts.CoreCmpEq : core.cmp.Eq story.Quarrel := {
  partialEqInst := story.Quarrel.Insts.CoreCmpPartialEqQuarrel
  assert_fields_are_eq := story.Quarrel.Insts.CoreCmpEq.assert_fields_are_eq
}

end frazil_robust
