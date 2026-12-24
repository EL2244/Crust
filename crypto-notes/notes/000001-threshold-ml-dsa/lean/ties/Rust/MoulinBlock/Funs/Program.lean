-- Written by code/translate.sh from the crate moulin-block. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinBlock.Types
import Rust.MoulinBlock.Funs.AllocSrcAlloc
import Rust.MoulinBlock.Funs.Maps
import Rust.MoulinBlock.Funs.Placement
import Rust.MoulinBlock.Funs.Suite
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_block

variable [X : moulin_unaided.Ext]

/-- [moulin_block::program::{moulin_block::program::Nonces}::new]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.Nonces.new
  (program1 : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (mixer : alloc.sync.Arc maps.Mixer) (toss : moulin_mpc.toss.Coin)
  (sound : Bool) :
  Result (program.Nonces × moulin_mpc.program.Program × Bool)
  := do
  let profile ← placement.Placement.impl.profile placement1
  let (sources, program2) ←
    placement.Placement.line_sources placement1 program1
  let (s, program3, sound1) ←
    moulin_mpc.gadgets.Signs.new program2 sources sound
  let (signs, program4) ← moulin_mpc.gadgets.long.Signs.values s program3
  let i ← moulin_lines.layout.Profile.lines profile
  let i1 ← 2#usize * i
  let l ← maps.Lines.new profile toss
  let a ← alloc.sync.Arc.new l
  let (sums, program5) ←
    moulin_mpc.program.outside.Program.outside
      maps.Lines.Insts.Moulin_mpcProgramOutsideLinear program4 signs i1 a
  let (entry_masks, program6) ←
    placement.Placement.entry_masks placement1 program5
  let (last, program7) ← placement.Placement.last_signs placement1 program6
  let w ← Array.index_usize last 0#usize
  let (s1, program8, sound2) ← moulin_mpc.gadgets.Signs.new program7 w sound1
  let w1 ← Array.index_usize last 1#usize
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone mixer
  ok
    ({
       sums,
       entry_masks,
       last := s1,
       last_masks := w1,
       mixer := a1,
       entries := moulin_mpc.program.Wires.NONE,
       values := moulin_mpc.program.Wires.NONE
     }, program8, sound2)

/-- [moulin_block::program::noise]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.noise_loop0.body
  (placement1 : placement.Placement) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (numbers : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, numbers))
  | some u =>
    let i ← moulin_core.dist.NUMBER_BITS * u
    let (w, program2) ←
      placement.Placement.attempt_bits placement1 program1 a i
        moulin_core.dist.NUMBER_BITS
    let numbers1 ← alloc.vec.Vec.push numbers w
    ok (cont (iter1, program2, numbers1))

/-- [moulin_block::program::noise]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.noise_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (a : Std.Usize) (numbers : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program2, numbers1) => program.noise_loop0.body placement1 a
      iter1 program2 numbers1)
    (iter, program1, numbers)

/-- [moulin_block::program::noise]: loop body 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.noise_loop1.body
  (placement1 : placement.Placement) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (candidates : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, candidates))
  | some c =>
    let i ← moulin_core.dist.NUMBERS * moulin_core.dist.NUMBER_BITS
    let i1 ← i + moulin_core.dist.NOISE_BITS
    let i2 ← moulin_core.dist.CANDIDATE_BITS * c
    let first ← i1 + i2
    let (w, program2) ←
      placement.Placement.attempt_bits placement1 program1 a first
        moulin_core.dist.CANDIDATE_BITS
    let candidates1 ← alloc.vec.Vec.push candidates w
    ok (cont (iter1, program2, candidates1))

/-- [moulin_block::program::noise]: loop 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.noise_loop1
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (a : Std.Usize) (candidates : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program2, candidates1) => program.noise_loop1.body placement1
      a iter1 program2 candidates1)
    (iter, program1, candidates)

/-- [moulin_block::program::noise]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.noise
  (program1 : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (a : Std.Usize) (sound : Bool) :
  Result (moulin_mpc.gadgets.Noise × moulin_mpc.program.Program × Bool)
  := do
  let numbers :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wires
      moulin_core.dist.NUMBERS
  let candidates :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wires
      moulin_core.dist.CANDIDATES
  let (program2, numbers1) ←
    program.noise_loop0 { start := 0#usize, «end» := moulin_core.dist.NUMBERS }
      program1 placement1 a numbers
  let i ← moulin_core.dist.NUMBERS * moulin_core.dist.NUMBER_BITS
  let (low, program3) ←
    placement.Placement.attempt_bits placement1 program2 a i
      moulin_core.dist.NOISE_BITS
  let (program4, candidates1) ←
    program.noise_loop1
      { start := 0#usize, «end» := moulin_core.dist.CANDIDATES } program3
      placement1 a candidates
  let (masks, program5) ← placement.Placement.noise_masks placement1 program4 a
  let s := alloc.vec.Vec.deref numbers1
  let s1 := alloc.vec.Vec.deref candidates1
  moulin_mpc.gadgets.Noise.new program5 s low s1 masks sound

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::new]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.new_loop0.body
  (placement1 : placement.Placement) (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program) (sound : Bool)
  (noises : alloc.vec.Vec moulin_mpc.gadgets.Noise) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × Bool × (alloc.vec.Vec
    moulin_mpc.gadgets.Noise)) (moulin_mpc.program.Program × Bool ×
    (alloc.vec.Vec moulin_mpc.gadgets.Noise)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, sound, noises))
  | some a =>
    let (n, program2, sound1) ← program.noise program1 placement1 a sound
    let noises1 ← alloc.vec.Vec.push noises n
    ok (cont (iter1, program2, sound1, noises1))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::new]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (sound : Bool) (noises : alloc.vec.Vec moulin_mpc.gadgets.Noise) :
  Result (moulin_mpc.program.Program × Bool × (alloc.vec.Vec
    moulin_mpc.gadgets.Noise))
  := do
  loop
    (fun (iter1, program2, sound1, noises1) =>
      program.BlockProgram.new_loop0.body placement1 iter1 program2 sound1
      noises1)
    (iter, program1, sound, noises)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::new]: loop body 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.new_loop1.body
  (placement1 : placement.Placement) (iter : core.ops.range.Range Std.Usize)
  (first_copies : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first_copies)
  | some aj =>
    let i ← aj / moulin_mpc.mac.MASKS
    let i1 ← aj % moulin_mpc.mac.MASKS
    let i2 ← placement.Placement.first_copy placement1 i i1
    let first_copies1 ← alloc.vec.Vec.push first_copies i2
    ok (cont (iter1, first_copies1))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::new]: loop 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.new_loop1
  (iter : core.ops.range.Range Std.Usize) (placement1 : placement.Placement)
  (first_copies : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, first_copies1) => program.BlockProgram.new_loop1.body
      placement1 iter1 first_copies1)
    (iter, first_copies)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::new]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.new
  (program1 : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (mixer : alloc.sync.Arc maps.Mixer) (toss : moulin_mpc.toss.Coin)
  (params : moulin_core.params.Params) :
  Result ((core.result.Result program.BlockProgram moulin_mpc.error.Abort) ×
    moulin_mpc.program.Program)
  := do
  let p ← placement.Placement.impl.profile placement1
  let (nonces, program2, sound) ←
    program.Nonces.new program1 placement1 mixer toss true
  let (program3, sound1, noises) ←
    program.BlockProgram.new_loop0 { start := 0#usize, «end» := p.attempts }
      program2 placement1 sound (alloc.vec.Vec.new moulin_mpc.gadgets.Noise)
  let r ← moulin_mpc.gadgets.formed sound1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← p.attempts * moulin_mpc.mac.MASKS
    let first_copies ←
      program.BlockProgram.new_loop1 { start := 0#usize, «end» := i }
        placement1 (alloc.vec.Vec.new Std.Usize)
    let (slots, met) ← placement.Placement.impl.copies placement1
    let v ← placement.Placement.rows placement1
    let i1 ← 3#usize * p.attempts
    let i2 ← 1#usize + i1
    let (w, program4) ← placement.Placement.mac_masks placement1 program3
    let l ←
      moulin_unaided.load.Loading.new moulin_unaided.placement.BATCH_KEY i2 w
    let v1 ←
      alloc.vec.from_elem core.clone.CloneUsize moulin_core.dist.CANDIDATES
        p.attempts
    let s := alloc.vec.Vec.deref slots
    let (w1, program5) ← moulin_mpc.program.Program.list program4 s
    ok (core.result.Result.Ok
      {
        params,
        round := 0#usize,
        sets := v,
        loading := l,
        nonces,
        noise := noises,
        chosen := v1,
        copies := w1,
        met,
        copied := moulin_mpc.program.Opened.NOWHERE,
        first_copies
      }, program5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        program.BlockProgram (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, program3)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::attempts]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.attempts
  (self : program.BlockProgram) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.noise)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::rows]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.rows
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program)
  (a : Std.Usize) :
  Result moulin_unaided.online.AttemptRows
  := do
  let i ← 3#usize * a
  let i1 ← 3#usize + i
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i1
  let r ← moulin_mpc.mac.Placed.keep p program1
  let i2 ← 3#usize * a
  let i3 ← 1#usize + i2
  let p1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i3
  let r1 ← moulin_mpc.mac.Placed.keep p1 program1
  let i4 ← 3#usize * a
  let i5 ← 2#usize + i4
  let p2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i5
  let r2 ← moulin_mpc.mac.Placed.keep p2 program1
  let i6 ← program.BlockProgram.attempts self
  let i7 ← 3#usize * i6
  let i8 ← 2#usize + i7
  let i9 ← i8 + a
  let p3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i9
  let r3 ← moulin_mpc.mac.Placed.keep p3 program1
  ok { digits := r, test := r1, cells := r2, cover := r3 }

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::keep]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.keep_loop.body
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Std.Usize × moulin_unaided.online.AttemptRows)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × moulin_unaided.online.AttemptRows))) (program.BlockProgram ×
    (alloc.vec.Vec (Std.Usize × moulin_unaided.online.AttemptRows))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, attempts))
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.chosen a
    if i < moulin_core.dist.CANDIDATES
    then
      let ar ← program.BlockProgram.rows self program1 a
      let attempts1 ← alloc.vec.Vec.push attempts (a, ar)
      ok (cont (iter1, attempts1))
    else ok (cont (iter1, attempts))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::keep]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.keep_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program)
  (attempts : alloc.vec.Vec (Std.Usize × moulin_unaided.online.AttemptRows)) :
  Result (program.BlockProgram × (alloc.vec.Vec (Std.Usize ×
    moulin_unaided.online.AttemptRows)))
  := do
  loop
    (fun (iter1, attempts1) => program.BlockProgram.keep_loop.body self
      program1 iter1 attempts1)
    (iter, attempts)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::keep]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.keep
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program) :
  Result moulin_unaided.batch.program.Kept
  := do
  let i ← program.BlockProgram.attempts self
  let attempts :=
    alloc.vec.Vec.with_capacity (Std.Usize × moulin_unaided.online.AttemptRows)
      i
  let i1 ← program.BlockProgram.attempts self
  let (self1, attempts1) ←
    program.BlockProgram.keep_loop { start := 0#usize, «end» := i1 } self
      program1 attempts
  let s := alloc.vec.Vec.deref self1.sets
  let k ← moulin_unaided.load.Loading.keep self1.loading program1 s
  ok { loaded := k, attempts := attempts1 }

/-- [moulin_block::program::NOISE_AT]
    Source: 'moulin/block/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.program.NOISE_AT : Result Std.Usize := do
  let i ← moulin_unaided.placement.TEST_ROW_MASKS
  i - 1#usize

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_8]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_8_loop0.body
  (program1 : moulin_mpc.program.Program)
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.BlockProgram
    × Bool) (program.BlockProgram × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sound))
  | some a =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (i, sound1) ← moulin_mpc.gadgets.Noise.candidate n program1 sound
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.chosen a
    let v := index_mut_back i
    ok (cont (iter1, { self with chosen := v }, sound1))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_8]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_8_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) (sound : Bool) :
  Result (program.BlockProgram × Bool)
  := do
  loop
    (fun (iter1, self1, sound1) => program.BlockProgram.round_8_loop0.body
      program1 iter1 self1 sound1)
    (iter, self, sound)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_8]: loop body 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_8_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.BlockProgram
    × moulin_mpc.program.Program) (program.BlockProgram ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.chosen a
    if i < moulin_core.dist.CANDIDATES
    then
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.gadgets.Noise) self.noise a
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.chosen a
      let (masked, program2) ←
        moulin_mpc.gadgets.Noise.masked_noise n program1 i1
      let i2 ← 3#usize * a
      let i3 ← 1#usize + i2
      let (p, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.mac.Placed) self.sets i3
      let w ← moulin_mpc.program.Wires.run masked 1#usize
      let i4 ← program.NOISE_AT
      let (p1, program3) ← moulin_mpc.mac.Placed.carry_in_row p program2 i4 w
      let v := index_mut_back p1
      ok (cont (iter1, { self with sets := v }, program3))
    else ok (cont (iter1, self, program1))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_8]: loop 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_8_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.BlockProgram.round_8_loop1.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_8]: loop body 2:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_8_loop2.body
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.BlockProgram
    × moulin_mpc.program.Program) (program.BlockProgram ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.chosen a
    if i < moulin_core.dist.CANDIDATES
    then
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.gadgets.Noise) self.noise a
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.chosen a
      let (bits, program2) ← moulin_mpc.gadgets.Noise.cell_bits n program1 i1
      let i2 ← 3#usize * a
      let i3 ← 2#usize + i2
      let (p, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.mac.Placed) self.sets i3
      let (p1, program3) ←
        moulin_mpc.mac.Placed.carry_in_row p program2 0#usize bits
      let v := index_mut_back p1
      ok (cont (iter1, { self with sets := v }, program3))
    else ok (cont (iter1, self, program1))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_8]: loop 2:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_8_loop2
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.BlockProgram.round_8_loop2.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_8]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.round_8
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    program.BlockProgram × moulin_mpc.program.Program)
  := do
  let i ← program.BlockProgram.attempts self
  let (self1, sound) ←
    program.BlockProgram.round_8_loop0 { start := 0#usize, «end» := i } self
      program1 true
  let r ← moulin_mpc.gadgets.formed sound
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← program.BlockProgram.attempts self1
    let (self2, program2) ←
      program.BlockProgram.round_8_loop1 { start := 0#usize, «end» := i1 }
        self1 program1
    let i2 ← program.BlockProgram.attempts self2
    let (self3, program3) ←
      program.BlockProgram.round_8_loop2 { start := 0#usize, «end» := i2 }
        self2 program2
    ok (core.result.Result.Ok (), self3, program3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self1, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_7]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_7_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.BlockProgram
    × moulin_mpc.program.Program) (program.BlockProgram ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (n1, program2) ← moulin_mpc.gadgets.Noise.open_ranges n program1
    let v := index_mut_back n1
    ok (cont (iter1, { self with noise := v }, program2))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_7]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_7_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.BlockProgram.round_7_loop.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_7]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.round_7
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  let i ← program.BlockProgram.attempts self
  program.BlockProgram.round_7_loop { start := 0#usize, «end» := i } self
    program1

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::compare]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.compare_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.BlockProgram
    × moulin_mpc.program.Program) (program.BlockProgram ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (n1, program2) ← moulin_mpc.gadgets.Noise.round n program1
    let v := index_mut_back n1
    ok (cont (iter1, { self with noise := v }, program2))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::compare]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.compare_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.BlockProgram.compare_loop.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::compare]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.compare
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  let i ← program.BlockProgram.attempts self
  program.BlockProgram.compare_loop { start := 0#usize, «end» := i } self
    program1

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::products]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.products_loop.body
  (v : alloc.vec.Vec moulin_mpc.mac.Placed) (j : Std.Usize) (row : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some p =>
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) v row
    let i ← moulin_mpc.mac.MASKS * p
    let i1 ← j + i
    let w ← moulin_mpc.mac.Placed.mask p1 0#usize i1
    let masks1 ← alloc.vec.Vec.push masks w
    ok (cont (iter1, masks1))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::products]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.products_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed) (j : Std.Usize) (row : Std.Usize)
  (masks : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, masks1) => program.BlockProgram.products_loop.body v j row
      iter1 masks1)
    (iter, masks)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::products]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.products
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program)
  (a : Std.Usize) (j : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let i ← 3#usize * a
  let row ← 1#usize + i
  let i1 ← moulin_core.dist.COORDINATES - j
  let i2 ← i1 + 2#usize
  let count ← i2 / moulin_mpc.mac.MASKS
  let i3 ← moulin_mpc.mac.MASKS * a
  let i4 ← i3 + j
  let first ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.first_copies i4
  let masks := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire count
  let masks1 ←
    program.BlockProgram.products_loop { start := 0#usize, «end» := count }
      self.sets j row masks
  let s := alloc.vec.Vec.deref masks1
  let (masks2, program2) ← moulin_mpc.program.Program.list program1 s
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets row
  let i5 ← moulin_mpc.mac.Placed.carried_at p 0#usize j
  let i6 ← self.copied.first + first
  let i7 ← first + count
  let w ← moulin_mpc.program.Wires.slice self.copies first i7
  moulin_mpc.program.Program.carried_product program2 masks2 w
    { first := i5, step := moulin_mpc.mac.MASKS }
    { first := i6, step := 1#usize }

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::masked_u]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.masked_u_loop0.body
  (program1 : moulin_mpc.program.Program)
  (products : Array moulin_mpc.program.Wires 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (ordered : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ordered)
  | some n =>
    let i ← n % moulin_mpc.mac.MASKS
    let w ← Array.index_usize products i
    let i1 ← n / moulin_mpc.mac.MASKS
    let w1 ← moulin_mpc.program.Program.at program1 w i1
    let ordered1 ← alloc.vec.Vec.push ordered w1
    ok (cont (iter1, ordered1))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::masked_u]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.masked_u_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (products : Array moulin_mpc.program.Wires 3#usize)
  (ordered : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, ordered1) => program.BlockProgram.masked_u_loop0.body program1
      products iter1 ordered1)
    (iter, ordered)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::masked_u]: loop body 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.masked_u_loop1.body
  (self : program.BlockProgram) (ordered : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Input)) (alloc.vec.Vec moulin_mpc.program.Input))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some b =>
    let i ← moulin_core.ntt.N * b
    let i1 ← b + 1#usize
    let i2 ← moulin_core.ntt.N * i1
    let w ← moulin_mpc.program.Wires.slice ordered i i2
    let i3 ← moulin_core.params.Params.scale self.params b
    let f ← moulin_core.field.Fp.from_i64 i3
    let f1 ← moulin_mpc.program.Factor.number f
    let inputs1 ←
      alloc.vec.Vec.push inputs ({ wires := w, factor := f1 } :
        moulin_mpc.program.Input)
    ok (cont (iter1, inputs1))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::masked_u]: loop 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.masked_u_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (ordered : moulin_mpc.program.Wires)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (alloc.vec.Vec moulin_mpc.program.Input)
  := do
  loop
    (fun (iter1, inputs1) => program.BlockProgram.masked_u_loop1.body self
      ordered iter1 inputs1)
    (iter, inputs)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::masked_u]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.masked_u
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program)
  (a : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let (w, program2) ← program.BlockProgram.products self program1 a 0#usize
  let (w1, program3) ← program.BlockProgram.products self program2 a 1#usize
  let (w2, program4) ← program.BlockProgram.products self program3 a 2#usize
  let ordered :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire
      moulin_core.dist.COORDINATES
  let ordered1 ←
    program.BlockProgram.masked_u_loop0
      { start := 0#usize, «end» := moulin_core.dist.COORDINATES } program4
      (Array.make 3#usize [ w, w1, w2 ]) ordered
  let s := alloc.vec.Vec.deref ordered1
  let (ordered2, program5) ← moulin_mpc.program.Program.list program4 s
  let inputs :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Input
      moulin_core.params.POLYNOMIALS
  let inputs1 ←
    program.BlockProgram.masked_u_loop1
      { start := 0#usize, «end» := moulin_core.params.POLYNOMIALS } self
      ordered2 inputs
  let s1 := alloc.vec.Vec.deref inputs1
  moulin_mpc.program.Program.lanes program5 s1

/-- [moulin_block::program::U_AT]
    Source: 'moulin/block/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.program.U_AT : Std.Usize := moulin_core.dist.COORDINATES

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_4]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_4_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.BlockProgram
    × moulin_mpc.program.Program) (program.BlockProgram ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some a =>
    let (u, program2) ← program.BlockProgram.masked_u self program1 a
    let i ← 3#usize * a
    let i1 ← 1#usize + i
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) self.sets i1
    let (p1, program3) ←
      moulin_mpc.mac.Placed.carry_in_row p program2 program.U_AT u
    let v := index_mut_back p1
    ok (cont (iter1, { self with sets := v }, program3))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_4]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_4_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.BlockProgram.round_4_loop.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_4]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.round_4
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  let i ← program.BlockProgram.attempts self
  let (self1, program2) ←
    program.BlockProgram.round_4_loop { start := 0#usize, «end» := i } self
      program1
  program.BlockProgram.compare self1 program2

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_3]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_3_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.BlockProgram
    × moulin_mpc.program.Program) (program.BlockProgram ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some a =>
    let i ← moulin_core.dist.COORDINATES * a
    let i1 ← a + 1#usize
    let i2 ← moulin_core.dist.COORDINATES * i1
    let w ← moulin_mpc.program.Wires.slice self.nonces.values i i2
    let (slots, program2) ←
      moulin_mpc.program.Program.map program1 w moulin_mpc.maps.Map.Ntt
    let i3 ← 3#usize * a
    let i4 ← 1#usize + i3
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) self.sets i4
    let (p1, program3) ←
      moulin_mpc.mac.Placed.carry_in_row p program2 0#usize slots
    let v := index_mut_back p1
    ok (cont (iter1, { self with sets := v }, program3))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_3]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_3_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.BlockProgram.round_3_loop0.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_3]: loop body 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_3_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.BlockProgram
    × moulin_mpc.program.Program) (program.BlockProgram ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (n1, program2) ← moulin_mpc.gadgets.Noise.second_joins n program1
    let v := index_mut_back n1
    ok (cont (iter1, { self with noise := v }, program2))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_3]: loop 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_3_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.BlockProgram.round_3_loop1.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_3]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.round_3
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  let i ← program.BlockProgram.attempts self
  let (self1, program2) ←
    program.BlockProgram.round_3_loop0 { start := 0#usize, «end» := i } self
      program1
  let (self2, program3) ← program.BlockProgram.compare self1 program2
  let i1 ← program.BlockProgram.attempts self2
  program.BlockProgram.round_3_loop1 { start := 0#usize, «end» := i1 } self2
    program3

/-- [moulin_block::program::{moulin_block::program::Nonces}::mix]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.Nonces.mix
  (self : program.Nonces) (program1 : moulin_mpc.program.Program) :
  Result (program.Nonces × moulin_mpc.program.Program)
  := do
  let i ← moulin_mpc.program.Wires.impl.len self.last_masks
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.mixer
  let (mixed, program2) ←
    moulin_mpc.program.outside.Program.outside
      maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear program1 self.entries i a
  let (w, program3) ←
    moulin_mpc.gadgets.long.Signs.by self.last program2 mixed self.last_masks
  ok ({ self with values := w }, program3)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_2]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_2_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.Noise)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.gadgets.Noise) × moulin_mpc.program.Program) ((alloc.vec.Vec
    moulin_mpc.gadgets.Noise) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program1))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) v a
    let a1 ← suite.NOISE
    let (n1, program2) ←
      moulin_mpc.gadgets.long.Noise.compare_under n program1 a1
    let v1 := index_mut_back n1
    ok (cont (iter1, v1, program2))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_2]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.Noise)
  (program1 : moulin_mpc.program.Program) :
  Result ((alloc.vec.Vec moulin_mpc.gadgets.Noise) ×
    moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program2) => program.BlockProgram.round_2_loop0.body iter1
      v1 program2)
    (iter, v, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_2]: loop body 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_2_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.BlockProgram
    × moulin_mpc.program.Program) (program.BlockProgram ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (n1, program2) ← moulin_mpc.gadgets.Noise.first_joins n program1
    let v := index_mut_back n1
    ok (cont (iter1, { self with noise := v }, program2))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_2]: loop 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_2_loop1
  (iter : core.ops.range.Range Std.Usize) (self : program.BlockProgram)
  (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.BlockProgram.round_2_loop1.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_2]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.round_2
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sets)
  let (program2, s1) ←
    moulin_unaided.load.Loading.second self.loading program1 s
  let (n, program3) ← program.Nonces.mix self.nonces program2
  let v := deref_mut_back s1
  let i ← program.BlockProgram.attempts { self with sets := v, nonces := n }
  let (v1, program4) ←
    program.BlockProgram.round_2_loop0 { start := 0#usize, «end» := i }
      self.noise program3
  let (self1, program5) ←
    program.BlockProgram.compare
      { self with sets := v, nonces := n, noise := v1 } program4
  let i1 ← program.BlockProgram.attempts self1
  program.BlockProgram.round_2_loop1 { start := 0#usize, «end» := i1 } self1
    program5

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::carry_copies]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.carry_copies_loop.body
  (v : alloc.vec.Vec Std.Usize) (program1 : moulin_mpc.program.Program)
  (slots : moulin_mpc.program.Wires) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← i1 / moulin_core.ntt.N
    let i3 ← moulin_core.ntt.N * i2
    let i4 ← i3 + moulin_core.ntt.N
    let i5 ← i4 - 1#usize
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i7 ← i6 % moulin_core.ntt.N
    let i8 ← i5 - i7
    let w ← moulin_mpc.program.Program.at program1 slots i8
    let values1 ← alloc.vec.Vec.push values w
    ok (cont (iter1, values1))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::carry_copies]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.carry_copies_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (program1 : moulin_mpc.program.Program) (slots : moulin_mpc.program.Wires)
  (values : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, values1) => program.BlockProgram.carry_copies_loop.body v
      program1 slots iter1 values1)
    (iter, values)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::carry_copies]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.carry_copies
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program)
  (masks_of_s : moulin_mpc.program.Wires) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  let (slots, program2) ←
    moulin_mpc.program.Program.map program1 masks_of_s moulin_mpc.maps.Map.Ntt
  let i := alloc.vec.Vec.len self.met
  let values := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire i
  let i1 := alloc.vec.Vec.len self.met
  let values1 ←
    program.BlockProgram.carry_copies_loop { start := 0#usize, «end» := i1 }
      self.met program2 slots values
  let s := alloc.vec.Vec.deref values1
  let (values2, program3) ← moulin_mpc.program.Program.list program2 s
  let (o, program4) ←
    moulin_mpc.program.Program.open_masked program3 values2 self.copies
  ok ({ self with copied := o }, program4)

/-- [moulin_block::program::{moulin_block::program::Nonces}::multiply]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.Nonces.multiply
  (self : program.Nonces) (program1 : moulin_mpc.program.Program) :
  Result (program.Nonces × moulin_mpc.program.Program)
  := do
  let i ← moulin_mpc.program.Wires.impl.len self.sums
  let lines ← i / 2#usize
  let short ← moulin_mpc.program.Wires.slice self.sums 0#usize lines
  let i1 ← 2#usize * lines
  let long ← moulin_mpc.program.Wires.slice self.sums lines i1
  let w ← Array.index_usize self.entry_masks 0#usize
  let w1 ← Array.index_usize self.entry_masks 1#usize
  let (w2, program2) ←
    moulin_mpc.program.Program.product program1 short long w w1
  ok ({ self with entries := w2 }, program2)

/-- [moulin_block::program::carry_extension]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.carry_extension_loop.body
  (phi : Array moulin_mpc.program.Wire 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (extended : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, extended))
  | some j =>
    let weights ← moulin_unaided.online.extension j
    let w ← Array.index_usize phi 0#usize
    let f ← Array.index_usize weights 0#usize
    let t ← moulin_mpc.program.Wire.times w f
    let w1 ← Array.index_usize phi 1#usize
    let f1 ← Array.index_usize weights 1#usize
    let t1 ← moulin_mpc.program.Wire.times w1 f1
    let w2 ← Array.index_usize phi 2#usize
    let f2 ← Array.index_usize weights 2#usize
    let t2 ← moulin_mpc.program.Wire.times w2 f2
    let s ← lift (Array.to_slice (Array.make 3#usize [ t, t1, t2 ]))
    let (w3, program2) ← moulin_mpc.program.Program.sum program1 s
    let extended1 ← alloc.vec.Vec.push extended w3
    ok (cont (iter1, program2, extended1))

/-- [moulin_block::program::carry_extension]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.carry_extension_loop
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (phi : Array moulin_mpc.program.Wire 3#usize)
  (extended : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, program2, extended1) => program.carry_extension_loop.body phi
      iter1 program2 extended1)
    (iter, program1, extended)

/-- [moulin_block::program::carry_extension]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.carry_extension
  (program1 : moulin_mpc.program.Program) (cover : moulin_mpc.mac.Placed) :
  Result (moulin_mpc.program.Program × moulin_mpc.mac.Placed)
  := do
  let w ← moulin_mpc.mac.Placed.mask cover 0#usize 0#usize
  let w1 ← moulin_mpc.mac.Placed.mask cover 1#usize 0#usize
  let w2 ← moulin_mpc.mac.Placed.mask cover 2#usize 0#usize
  let i ← moulin_unaided.placement.COVER_ROWS - 3#usize
  let extended := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire i
  let i1 ← moulin_unaided.placement.COVER_ROWS + 1#usize
  let (program2, extended1) ←
    program.carry_extension_loop { start := 4#usize, «end» := i1 } program1
      (Array.make 3#usize [ w, w1, w2 ]) extended
  let s := alloc.vec.Vec.deref extended1
  let (extended2, program3) ← moulin_mpc.program.Program.list program2 s
  let (cover1, program4) ←
    moulin_mpc.mac.Placed.carry_from cover program3 3#usize extended2
  ok (program4, cover1)

/-- [moulin_block::program::GRAM_AT]
    Source: 'moulin/block/src/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.program.GRAM_AT : Result Std.Usize :=
  program.U_AT + moulin_unaided.placement.SLOTS_OF_U

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_1]: loop body 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_1_loop0.body
  (m : moulin_mpc.program.Wires) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.mac.Placed) × moulin_mpc.program.Program) ((alloc.vec.Vec
    moulin_mpc.mac.Placed) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program1))
  | some a =>
    let i ← 3#usize * a
    let i1 ← 1#usize + i
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) v i1
    let i2 ← moulin_core.dist.COORDINATES + moulin_unaided.placement.GRAM
    let w ← moulin_mpc.program.Wires.slice m moulin_core.dist.COORDINATES i2
    let i3 ← program.GRAM_AT
    let (p1, program2) ← moulin_mpc.mac.Placed.carry_in_row p program1 i3 w
    let v1 := index_mut_back p1
    ok (cont (iter1, v1, program2))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_1]: loop 0:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed)
  (program1 : moulin_mpc.program.Program) (m : moulin_mpc.program.Wires) :
  Result ((alloc.vec.Vec moulin_mpc.mac.Placed) × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program2) => program.BlockProgram.round_1_loop0.body m
      iter1 v1 program2)
    (iter, v, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_1]: loop body 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_1_loop1.body
  (attempts : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.mac.Placed) × moulin_mpc.program.Program) ((alloc.vec.Vec
    moulin_mpc.mac.Placed) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program1))
  | some a =>
    let i ← 3#usize * attempts
    let i1 ← 2#usize + i
    let i2 ← i1 + a
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) v i2
    let (program2, p1) ← program.carry_extension program1 p
    let v1 := index_mut_back p1
    ok (cont (iter1, v1, program2))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_1]: loop 1:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed)
  (program1 : moulin_mpc.program.Program) (attempts : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.mac.Placed) × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program2) => program.BlockProgram.round_1_loop1.body
      attempts iter1 v1 program2)
    (iter, v, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_1]: loop body 2:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop_body]
def _root_.moulin_block.program.BlockProgram.round_1_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.Noise)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.gadgets.Noise) × moulin_mpc.program.Program) ((alloc.vec.Vec
    moulin_mpc.gadgets.Noise) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program1))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) v a
    let (n1, program2) ← moulin_mpc.gadgets.Noise.impl.pairs n program1
    let v1 := index_mut_back n1
    ok (cont (iter1, v1, program2))

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_1]: loop 2:
    Source: 'moulin/block/src/program.rs' -/
@[rust_loop]
def _root_.moulin_block.program.BlockProgram.round_1_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.Noise)
  (program1 : moulin_mpc.program.Program) :
  Result ((alloc.vec.Vec moulin_mpc.gadgets.Noise) ×
    moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program2) => program.BlockProgram.round_1_loop2.body iter1
      v1 program2)
    (iter, v, program1)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::round_1]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.round_1
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program) :
  Result (program.BlockProgram × moulin_mpc.program.Program)
  := do
  let attempts ← program.BlockProgram.attempts self
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sets)
  let (program2, s1) ← moulin_mpc.mac.link_keys program1 s
  let v := deref_mut_back s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let (program3, s3) ←
    moulin_unaided.load.Loading.first self.loading program2 s2
  let v1 := deref_mut_back1 s3
  let s4 := alloc.vec.Vec.deref v1
  let (m, program4) ← moulin_unaided.load.Loading.m self.loading program3 s4
  let w ← moulin_mpc.program.Wires.slice m 0#usize moulin_core.dist.COORDINATES
  let (self1, program5) ←
    program.BlockProgram.carry_copies { self with sets := v1 } program4 w
  let (n, program6) ← program.Nonces.multiply self1.nonces program5
  let (v2, program7) ←
    program.BlockProgram.round_1_loop0 { start := 0#usize, «end» := attempts }
      self1.sets program6 m
  let (v3, program8) ←
    program.BlockProgram.round_1_loop1 { start := 0#usize, «end» := attempts }
      v2 program7 attempts
  let (v4, program9) ←
    program.BlockProgram.round_1_loop2 { start := 0#usize, «end» := attempts }
      self1.noise program8
  ok ({ self1 with sets := v3, nonces := n, noise := v4 }, program9)

/-- [moulin_block::program::{moulin_block::program::BlockProgram}::stage]:
    Source: 'moulin/block/src/program.rs' -/
def _root_.moulin_block.program.BlockProgram.stage
  (self : program.BlockProgram) (program1 : moulin_mpc.program.Program) :
  Result ((core.result.Result Bool moulin_mpc.error.Abort) ×
    program.BlockProgram × moulin_mpc.program.Program)
  := do
  let i ← self.round + 1#usize
  match i.val with
  | 1 =>
    let (self1, program2) ←
      program.BlockProgram.round_1 { self with round := 1#usize } program1
    ok (core.result.Result.Ok true, self1, program2)
  | 2 =>
    let (self1, program2) ←
      program.BlockProgram.round_2 { self with round := 2#usize } program1
    ok (core.result.Result.Ok true, self1, program2)
  | 3 =>
    let (self1, program2) ←
      program.BlockProgram.round_3 { self with round := 3#usize } program1
    ok (core.result.Result.Ok true, self1, program2)
  | 4 =>
    let (self1, program2) ←
      program.BlockProgram.round_4 { self with round := 4#usize } program1
    ok (core.result.Result.Ok true, self1, program2)
  | 5 =>
    let (self1, program2) ←
      program.BlockProgram.compare { self with round := 5#usize } program1
    ok (core.result.Result.Ok true, self1, program2)
  | 6 =>
    let (self1, program2) ←
      program.BlockProgram.compare { self with round := 6#usize } program1
    ok (core.result.Result.Ok true, self1, program2)
  | 7 =>
    let (self1, program2) ←
      program.BlockProgram.round_7 { self with round := 7#usize } program1
    ok (core.result.Result.Ok true, self1, program2)
  | 8 =>
    let (r, self1, program2) ←
      program.BlockProgram.round_8 { self with round := 8#usize } program1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok true, self1, program2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r1, self1, program2)
  | _ => ok (core.result.Result.Ok false, { self with round := i }, program1)

end moulin_block
