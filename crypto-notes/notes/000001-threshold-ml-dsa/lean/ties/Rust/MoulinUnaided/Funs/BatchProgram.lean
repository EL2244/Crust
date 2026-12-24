-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.Load
import Rust.MoulinUnaided.Funs.Online
import Rust.MoulinUnaided.Funs.Placement
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::batch::program::U_AT]
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.batch.program.U_AT : Std.Usize := moulin_core.dist.COORDINATES

/-- [moulin_unaided::batch::program::GRAM_AT]
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.batch.program.GRAM_AT : Result Std.Usize :=
  batch.program.U_AT + placement.SLOTS_OF_U

/-- [moulin_unaided::batch::program::NOISE_AT]
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.batch.program.NOISE_AT : Result Std.Usize := do
  let i ← placement.TEST_ROW_MASKS
  i - 1#usize

/-- [moulin_unaided::batch::program::block]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.block_loop.body
  (placement1 : placement.Placement) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (runs : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, runs))
  | some j =>
    let (w, program1) ← placement.Placement.block_run placement1 program b j
    let runs1 ← alloc.vec.Vec.push runs w
    ok (cont (iter1, program1, runs1))

/-- [moulin_unaided::batch::program::block]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.block_loop
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (b : Std.Usize) (runs : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, runs1) => batch.program.block_loop.body placement1 b
      iter1 program1 runs1)
    (iter, program, runs)

/-- [moulin_unaided::batch::program::block]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.block
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (b : Std.Usize) (sound : Bool) :
  Result (moulin_mpc.gadgets.NonceBlock × moulin_mpc.program.Program × Bool)
  := do
  let i ← placement.BLOCK_RUNS
  let runs := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires i
  let i1 ← placement.BLOCK_RUNS
  let (program1, runs1) ←
    batch.program.block_loop { start := 0#usize, «end» := i1 } program
      placement1 b runs
  let (last, program2) ← placement.Placement.last_signs placement1 program1 b
  let (products, program3) ←
    placement.Placement.entry_masks placement1 program2 b
  let s := alloc.vec.Vec.deref runs1
  moulin_mpc.gadgets.NonceBlock.new program3 s last products sound

/-- [moulin_unaided::batch::program::noise]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.noise_loop0.body
  (placement1 : placement.Placement) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (numbers : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, numbers))
  | some u =>
    let i ← moulin_core.dist.NUMBER_BITS * u
    let (w, program1) ←
      placement.Placement.attempt_bits placement1 program a i
        moulin_core.dist.NUMBER_BITS
    let numbers1 ← alloc.vec.Vec.push numbers w
    ok (cont (iter1, program1, numbers1))

/-- [moulin_unaided::batch::program::noise]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.noise_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (a : Std.Usize) (numbers : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, numbers1) => batch.program.noise_loop0.body
      placement1 a iter1 program1 numbers1)
    (iter, program, numbers)

/-- [moulin_unaided::batch::program::noise]: loop body 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.noise_loop1.body
  (placement1 : placement.Placement) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (candidates : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, candidates))
  | some c =>
    let i ← moulin_core.dist.NUMBERS * moulin_core.dist.NUMBER_BITS
    let i1 ← i + moulin_core.dist.NOISE_BITS
    let i2 ← moulin_core.dist.CANDIDATE_BITS * c
    let first ← i1 + i2
    let (w, program1) ←
      placement.Placement.attempt_bits placement1 program a first
        moulin_core.dist.CANDIDATE_BITS
    let candidates1 ← alloc.vec.Vec.push candidates w
    ok (cont (iter1, program1, candidates1))

/-- [moulin_unaided::batch::program::noise]: loop 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.noise_loop1
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (a : Std.Usize) (candidates : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, candidates1) => batch.program.noise_loop1.body
      placement1 a iter1 program1 candidates1)
    (iter, program, candidates)

/-- [moulin_unaided::batch::program::noise]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.noise
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (a : Std.Usize) (sound : Bool) :
  Result (moulin_mpc.gadgets.Noise × moulin_mpc.program.Program × Bool)
  := do
  let numbers :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wires
      moulin_core.dist.NUMBERS
  let candidates :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wires
      moulin_core.dist.CANDIDATES
  let (program1, numbers1) ←
    batch.program.noise_loop0
      { start := 0#usize, «end» := moulin_core.dist.NUMBERS } program
      placement1 a numbers
  let i ← moulin_core.dist.NUMBERS * moulin_core.dist.NUMBER_BITS
  let (low, program2) ←
    placement.Placement.attempt_bits placement1 program1 a i
      moulin_core.dist.NOISE_BITS
  let (program3, candidates1) ←
    batch.program.noise_loop1
      { start := 0#usize, «end» := moulin_core.dist.CANDIDATES } program2
      placement1 a candidates
  let (masks, program4) ← placement.Placement.noise_masks placement1 program3 a
  let s := alloc.vec.Vec.deref numbers1
  let s1 := alloc.vec.Vec.deref candidates1
  moulin_mpc.gadgets.Noise.new program4 s low s1 masks sound

/-- [moulin_unaided::batch::program::carry_extension]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.carry_extension_loop.body
  (phi : Array moulin_mpc.program.Wire 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (extended : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, extended))
  | some j =>
    let weights ← online.extension j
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
    let (w3, program1) ← moulin_mpc.program.Program.sum program s
    let extended1 ← alloc.vec.Vec.push extended w3
    ok (cont (iter1, program1, extended1))

/-- [moulin_unaided::batch::program::carry_extension]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.carry_extension_loop
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (phi : Array moulin_mpc.program.Wire 3#usize)
  (extended : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, program1, extended1) =>
      batch.program.carry_extension_loop.body phi iter1 program1 extended1)
    (iter, program, extended)

/-- [moulin_unaided::batch::program::carry_extension]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.carry_extension
  (program : moulin_mpc.program.Program) (cover : moulin_mpc.mac.Placed) :
  Result (moulin_mpc.program.Program × moulin_mpc.mac.Placed)
  := do
  let w ← moulin_mpc.mac.Placed.mask cover 0#usize 0#usize
  let w1 ← moulin_mpc.mac.Placed.mask cover 1#usize 0#usize
  let w2 ← moulin_mpc.mac.Placed.mask cover 2#usize 0#usize
  let i ← placement.COVER_ROWS - 3#usize
  let extended := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire i
  let i1 ← placement.COVER_ROWS + 1#usize
  let (program1, extended1) ←
    batch.program.carry_extension_loop { start := 4#usize, «end» := i1 }
      program (Array.make 3#usize [ w, w1, w2 ]) extended
  let s := alloc.vec.Vec.deref extended1
  let (extended2, program2) ← moulin_mpc.program.Program.list program1 s
  let (cover1, program3) ←
    moulin_mpc.mac.Placed.carry_from cover program2 3#usize extended2
  ok (program3, cover1)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::new]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.new_loop0.body
  (placement1 : placement.Placement) (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (sound : Bool)
  (blocks : alloc.vec.Vec moulin_mpc.gadgets.NonceBlock) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × Bool × (alloc.vec.Vec
    moulin_mpc.gadgets.NonceBlock)) (moulin_mpc.program.Program × Bool ×
    (alloc.vec.Vec moulin_mpc.gadgets.NonceBlock)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, sound, blocks))
  | some b =>
    let (nb, program1, sound1) ← batch.program.block program placement1 b sound
    let blocks1 ← alloc.vec.Vec.push blocks nb
    ok (cont (iter1, program1, sound1, blocks1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::new]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (sound : Bool) (blocks : alloc.vec.Vec moulin_mpc.gadgets.NonceBlock) :
  Result (moulin_mpc.program.Program × Bool × (alloc.vec.Vec
    moulin_mpc.gadgets.NonceBlock))
  := do
  loop
    (fun (iter1, program1, sound1, blocks1) =>
      batch.program.BatchProgram.new_loop0.body placement1 iter1 program1
      sound1 blocks1)
    (iter, program, sound, blocks)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::new]: loop body 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.new_loop1.body
  (placement1 : placement.Placement) (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (sound : Bool)
  (noises : alloc.vec.Vec moulin_mpc.gadgets.Noise) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × Bool × (alloc.vec.Vec
    moulin_mpc.gadgets.Noise)) (moulin_mpc.program.Program × Bool ×
    (alloc.vec.Vec moulin_mpc.gadgets.Noise)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, sound, noises))
  | some a =>
    let (n, program1, sound1) ← batch.program.noise program placement1 a sound
    let noises1 ← alloc.vec.Vec.push noises n
    ok (cont (iter1, program1, sound1, noises1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::new]: loop 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (sound : Bool) (noises : alloc.vec.Vec moulin_mpc.gadgets.Noise) :
  Result (moulin_mpc.program.Program × Bool × (alloc.vec.Vec
    moulin_mpc.gadgets.Noise))
  := do
  loop
    (fun (iter1, program1, sound1, noises1) =>
      batch.program.BatchProgram.new_loop1.body placement1 iter1 program1
      sound1 noises1)
    (iter, program, sound, noises)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::new]: loop body 2:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.new_loop2.body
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

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::new]: loop 2:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.new_loop2
  (iter : core.ops.range.Range Std.Usize) (placement1 : placement.Placement)
  (first_copies : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, first_copies1) => batch.program.BatchProgram.new_loop2.body
      placement1 iter1 first_copies1)
    (iter, first_copies)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::new]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.new
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (params : moulin_core.params.Params) :
  Result ((core.result.Result batch.program.BatchProgram
    moulin_mpc.error.Abort) × moulin_mpc.program.Program)
  := do
  let attempts ← placement.Placement.attempts placement1
  let i ← moulin_core.dist.ATTEMPTS
  let i1 ← attempts / i
  let (program1, sound, blocks) ←
    batch.program.BatchProgram.new_loop0 { start := 0#usize, «end» := i1 }
      program placement1 true (alloc.vec.Vec.new moulin_mpc.gadgets.NonceBlock)
  let (program2, sound1, noises) ←
    batch.program.BatchProgram.new_loop1
      { start := 0#usize, «end» := attempts } program1 placement1 sound
      (alloc.vec.Vec.new moulin_mpc.gadgets.Noise)
  let r ← moulin_mpc.gadgets.formed sound1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 ← attempts * moulin_mpc.mac.MASKS
    let first_copies ←
      batch.program.BatchProgram.new_loop2 { start := 0#usize, «end» := i2 }
        placement1 (alloc.vec.Vec.new Std.Usize)
    let (slots, met) ← placement.Placement.impl.copies placement1
    let v ← placement.Placement.rows placement1
    let i3 ← 3#usize * attempts
    let i4 ← 1#usize + i3
    let (w, program3) ← placement.Placement.mac_masks placement1 program2
    let l ← load.Loading.new placement.BATCH_KEY i4 w
    let v1 ←
      alloc.vec.from_elem core.clone.CloneUsize moulin_core.dist.CANDIDATES
        attempts
    let s := alloc.vec.Vec.deref slots
    let (w1, program4) ← moulin_mpc.program.Program.list program3 s
    ok (core.result.Result.Ok
      {
        params,
        round := 0#usize,
        sets := v,
        loading := l,
        blocks,
        noise := noises,
        chosen := v1,
        copies := w1,
        met,
        copied := moulin_mpc.program.Opened.NOWHERE,
        first_copies
      }, program4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        batch.program.BatchProgram (core.convert.FromSame
        moulin_mpc.error.Abort) residual
    ok (r1, program2)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::attempts]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.attempts
  (self : batch.program.BatchProgram) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.noise)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::carry_copies]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.carry_copies_loop.body
  (v : alloc.vec.Vec Std.Usize) (program : moulin_mpc.program.Program)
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
    let w ← moulin_mpc.program.Program.at program slots i8
    let values1 ← alloc.vec.Vec.push values w
    ok (cont (iter1, values1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::carry_copies]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.carry_copies_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (program : moulin_mpc.program.Program) (slots : moulin_mpc.program.Wires)
  (values : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, values1) => batch.program.BatchProgram.carry_copies_loop.body
      v program slots iter1 values1)
    (iter, values)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::carry_copies]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.carry_copies
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program)
  (masks_of_s : moulin_mpc.program.Wires) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  let (slots, program1) ←
    moulin_mpc.program.Program.map program masks_of_s moulin_mpc.maps.Map.Ntt
  let i := alloc.vec.Vec.len self.met
  let values := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire i
  let i1 := alloc.vec.Vec.len self.met
  let values1 ←
    batch.program.BatchProgram.carry_copies_loop
      { start := 0#usize, «end» := i1 } self.met program1 slots values
  let s := alloc.vec.Vec.deref values1
  let (values2, program2) ← moulin_mpc.program.Program.list program1 s
  let (o, program3) ←
    moulin_mpc.program.Program.open_masked program2 values2 self.copies
  ok ({ self with copied := o }, program3)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::products]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.products_loop.body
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

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::products]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.products_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed) (j : Std.Usize) (row : Std.Usize)
  (masks : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, masks1) => batch.program.BatchProgram.products_loop.body v j
      row iter1 masks1)
    (iter, masks)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::products]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.products
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program)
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
    batch.program.BatchProgram.products_loop
      { start := 0#usize, «end» := count } self.sets j row masks
  let s := alloc.vec.Vec.deref masks1
  let (masks2, program1) ← moulin_mpc.program.Program.list program s
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets row
  let i5 ← moulin_mpc.mac.Placed.carried_at p 0#usize j
  let i6 ← self.copied.first + first
  let i7 ← first + count
  let w ← moulin_mpc.program.Wires.slice self.copies first i7
  moulin_mpc.program.Program.carried_product program1 masks2 w
    { first := i5, step := moulin_mpc.mac.MASKS }
    { first := i6, step := 1#usize }

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::masked_u]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.masked_u_loop0.body
  (program : moulin_mpc.program.Program)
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
    let w1 ← moulin_mpc.program.Program.at program w i1
    let ordered1 ← alloc.vec.Vec.push ordered w1
    ok (cont (iter1, ordered1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::masked_u]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.masked_u_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (products : Array moulin_mpc.program.Wires 3#usize)
  (ordered : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, ordered1) => batch.program.BatchProgram.masked_u_loop0.body
      program products iter1 ordered1)
    (iter, ordered)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::masked_u]: loop body 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.masked_u_loop1.body
  (self : batch.program.BatchProgram) (ordered : moulin_mpc.program.Wires)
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

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::masked_u]: loop 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.masked_u_loop1
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (ordered : moulin_mpc.program.Wires)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (alloc.vec.Vec moulin_mpc.program.Input)
  := do
  loop
    (fun (iter1, inputs1) => batch.program.BatchProgram.masked_u_loop1.body
      self ordered iter1 inputs1)
    (iter, inputs)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::masked_u]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.masked_u
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program)
  (a : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let (w, program1) ←
    batch.program.BatchProgram.products self program a 0#usize
  let (w1, program2) ←
    batch.program.BatchProgram.products self program1 a 1#usize
  let (w2, program3) ←
    batch.program.BatchProgram.products self program2 a 2#usize
  let ordered :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire
      moulin_core.dist.COORDINATES
  let ordered1 ←
    batch.program.BatchProgram.masked_u_loop0
      { start := 0#usize, «end» := moulin_core.dist.COORDINATES } program3
      (Array.make 3#usize [ w, w1, w2 ]) ordered
  let s := alloc.vec.Vec.deref ordered1
  let (ordered2, program4) ← moulin_mpc.program.Program.list program3 s
  let inputs :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Input
      moulin_core.params.POLYNOMIALS
  let inputs1 ←
    batch.program.BatchProgram.masked_u_loop1
      { start := 0#usize, «end» := moulin_core.params.POLYNOMIALS } self
      ordered2 inputs
  let s1 := alloc.vec.Vec.deref inputs1
  moulin_mpc.program.Program.lanes program4 s1

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_1]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_1_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.NonceBlock)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.gadgets.NonceBlock) × moulin_mpc.program.Program)
    ((alloc.vec.Vec moulin_mpc.gadgets.NonceBlock) ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program))
  | some b =>
    let (nb, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.NonceBlock) v b
    let (nb1, program1) ← moulin_mpc.gadgets.NonceBlock.multiply nb program
    let v1 := index_mut_back nb1
    ok (cont (iter1, v1, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_1]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.NonceBlock)
  (program : moulin_mpc.program.Program) :
  Result ((alloc.vec.Vec moulin_mpc.gadgets.NonceBlock) ×
    moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program1) => batch.program.BatchProgram.round_1_loop0.body
      iter1 v1 program1)
    (iter, v, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_1]: loop body 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_1_loop1.body
  (m : moulin_mpc.program.Wires) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.mac.Placed) × moulin_mpc.program.Program) ((alloc.vec.Vec
    moulin_mpc.mac.Placed) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program))
  | some a =>
    let i ← 3#usize * a
    let i1 ← 1#usize + i
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) v i1
    let i2 ← moulin_core.dist.COORDINATES + placement.GRAM
    let w ← moulin_mpc.program.Wires.slice m moulin_core.dist.COORDINATES i2
    let i3 ← batch.program.GRAM_AT
    let (p1, program1) ← moulin_mpc.mac.Placed.carry_in_row p program i3 w
    let v1 := index_mut_back p1
    ok (cont (iter1, v1, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_1]: loop 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed)
  (program : moulin_mpc.program.Program) (m : moulin_mpc.program.Wires) :
  Result ((alloc.vec.Vec moulin_mpc.mac.Placed) × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program1) => batch.program.BatchProgram.round_1_loop1.body
      m iter1 v1 program1)
    (iter, v, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_1]: loop body 2:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_1_loop2.body
  (attempts : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.mac.Placed) × moulin_mpc.program.Program) ((alloc.vec.Vec
    moulin_mpc.mac.Placed) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program))
  | some a =>
    let i ← 3#usize * attempts
    let i1 ← 2#usize + i
    let i2 ← i1 + a
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) v i2
    let (program1, p1) ← batch.program.carry_extension program p
    let v1 := index_mut_back p1
    ok (cont (iter1, v1, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_1]: loop 2:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_1_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed)
  (program : moulin_mpc.program.Program) (attempts : Std.Usize) :
  Result ((alloc.vec.Vec moulin_mpc.mac.Placed) × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program1) => batch.program.BatchProgram.round_1_loop2.body
      attempts iter1 v1 program1)
    (iter, v, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_1]: loop body 3:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_1_loop3.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.Noise)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.gadgets.Noise) × moulin_mpc.program.Program) ((alloc.vec.Vec
    moulin_mpc.gadgets.Noise) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) v a
    let (n1, program1) ← moulin_mpc.gadgets.Noise.impl.pairs n program
    let v1 := index_mut_back n1
    ok (cont (iter1, v1, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_1]: loop 3:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_1_loop3
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.Noise)
  (program : moulin_mpc.program.Program) :
  Result ((alloc.vec.Vec moulin_mpc.gadgets.Noise) ×
    moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program1) => batch.program.BatchProgram.round_1_loop3.body
      iter1 v1 program1)
    (iter, v, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_1]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.round_1
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  let attempts ← batch.program.BatchProgram.attempts self
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sets)
  let (program1, s1) ← moulin_mpc.mac.link_keys program s
  let v := deref_mut_back s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let (program2, s3) ← load.Loading.first self.loading program1 s2
  let v1 := deref_mut_back1 s3
  let s4 := alloc.vec.Vec.deref v1
  let (m, program3) ← load.Loading.m self.loading program2 s4
  let w ← moulin_mpc.program.Wires.slice m 0#usize moulin_core.dist.COORDINATES
  let (self1, program4) ←
    batch.program.BatchProgram.carry_copies { self with sets := v1 } program3 w
  let i := alloc.vec.Vec.len self1.blocks
  let (v2, program5) ←
    batch.program.BatchProgram.round_1_loop0 { start := 0#usize, «end» := i }
      self1.blocks program4
  let (v3, program6) ←
    batch.program.BatchProgram.round_1_loop1
      { start := 0#usize, «end» := attempts } self1.sets program5 m
  let (v4, program7) ←
    batch.program.BatchProgram.round_1_loop2
      { start := 0#usize, «end» := attempts } v3 program6 attempts
  let (v5, program8) ←
    batch.program.BatchProgram.round_1_loop3
      { start := 0#usize, «end» := attempts } self1.noise program7
  ok ({ self1 with sets := v4, blocks := v2, noise := v5 }, program8)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::compare]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.compare_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
    (batch.program.BatchProgram × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (n1, program1) ← moulin_mpc.gadgets.Noise.round n program
    let v := index_mut_back n1
    ok (cont (iter1, { self with noise := v }, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::compare]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.compare_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      batch.program.BatchProgram.compare_loop.body iter1 self1 program1)
    (iter, self, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::compare]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.compare
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  let i ← batch.program.BatchProgram.attempts self
  batch.program.BatchProgram.compare_loop { start := 0#usize, «end» := i } self
    program

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_2]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_2_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.NonceBlock)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.gadgets.NonceBlock) × moulin_mpc.program.Program)
    ((alloc.vec.Vec moulin_mpc.gadgets.NonceBlock) ×
    moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program))
  | some b =>
    let (nb, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.NonceBlock) v b
    let (nb1, program1) ← moulin_mpc.gadgets.NonceBlock.mix nb program
    let v1 := index_mut_back nb1
    ok (cont (iter1, v1, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_2]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.NonceBlock)
  (program : moulin_mpc.program.Program) :
  Result ((alloc.vec.Vec moulin_mpc.gadgets.NonceBlock) ×
    moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program1) => batch.program.BatchProgram.round_2_loop0.body
      iter1 v1 program1)
    (iter, v, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_2]: loop body 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_2_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.Noise)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.gadgets.Noise) × moulin_mpc.program.Program) ((alloc.vec.Vec
    moulin_mpc.gadgets.Noise) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) v a
    let (n1, program1) ← moulin_mpc.gadgets.Noise.compare n program
    let v1 := index_mut_back n1
    ok (cont (iter1, v1, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_2]: loop 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_2_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.gadgets.Noise)
  (program : moulin_mpc.program.Program) :
  Result ((alloc.vec.Vec moulin_mpc.gadgets.Noise) ×
    moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v1, program1) => batch.program.BatchProgram.round_2_loop1.body
      iter1 v1 program1)
    (iter, v, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_2]: loop body 2:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_2_loop2.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
    (batch.program.BatchProgram × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (n1, program1) ← moulin_mpc.gadgets.Noise.first_joins n program
    let v := index_mut_back n1
    ok (cont (iter1, { self with noise := v }, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_2]: loop 2:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_2_loop2
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      batch.program.BatchProgram.round_2_loop2.body iter1 self1 program1)
    (iter, self, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_2]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.round_2
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sets)
  let (program1, s1) ← load.Loading.second self.loading program s
  let i := alloc.vec.Vec.len self.blocks
  let v := deref_mut_back s1
  let (v1, program2) ←
    batch.program.BatchProgram.round_2_loop0 { start := 0#usize, «end» := i }
      self.blocks program1
  let i1 ←
    batch.program.BatchProgram.attempts { self with sets := v, blocks := v1 }
  let (v2, program3) ←
    batch.program.BatchProgram.round_2_loop1 { start := 0#usize, «end» := i1 }
      self.noise program2
  let (self1, program4) ←
    batch.program.BatchProgram.compare
      { self with sets := v, blocks := v1, noise := v2 } program3
  let i2 ← batch.program.BatchProgram.attempts self1
  batch.program.BatchProgram.round_2_loop2 { start := 0#usize, «end» := i2 }
    self1 program4

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_3]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_3_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
    (batch.program.BatchProgram × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
  | some a =>
    let i ← moulin_core.dist.ATTEMPTS
    let i1 ← a % i
    let «at» ← moulin_core.dist.COORDINATES * i1
    let i2 ← moulin_core.dist.ATTEMPTS
    let i3 ← a / i2
    let nb ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.NonceBlock) self.blocks i3
    let w ← moulin_mpc.gadgets.NonceBlock.impl.nonces nb
    let i4 ← «at» + moulin_core.dist.COORDINATES
    let w1 ← moulin_mpc.program.Wires.slice w «at» i4
    let (slots, program1) ←
      moulin_mpc.program.Program.map program w1 moulin_mpc.maps.Map.Ntt
    let i5 ← 3#usize * a
    let i6 ← 1#usize + i5
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) self.sets i6
    let (p1, program2) ←
      moulin_mpc.mac.Placed.carry_in_row p program1 0#usize slots
    let v := index_mut_back p1
    ok (cont (iter1, { self with sets := v }, program2))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_3]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_3_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      batch.program.BatchProgram.round_3_loop0.body iter1 self1 program1)
    (iter, self, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_3]: loop body 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_3_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
    (batch.program.BatchProgram × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (n1, program1) ← moulin_mpc.gadgets.Noise.second_joins n program
    let v := index_mut_back n1
    ok (cont (iter1, { self with noise := v }, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_3]: loop 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_3_loop1
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      batch.program.BatchProgram.round_3_loop1.body iter1 self1 program1)
    (iter, self, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_3]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.round_3
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  let i ← batch.program.BatchProgram.attempts self
  let (self1, program1) ←
    batch.program.BatchProgram.round_3_loop0 { start := 0#usize, «end» := i }
      self program
  let (self2, program2) ← batch.program.BatchProgram.compare self1 program1
  let i1 ← batch.program.BatchProgram.attempts self2
  batch.program.BatchProgram.round_3_loop1 { start := 0#usize, «end» := i1 }
    self2 program2

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_4]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_4_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
    (batch.program.BatchProgram × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
  | some a =>
    let (u, program1) ← batch.program.BatchProgram.masked_u self program a
    let i ← 3#usize * a
    let i1 ← 1#usize + i
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.mac.Placed) self.sets i1
    let (p1, program2) ←
      moulin_mpc.mac.Placed.carry_in_row p program1 batch.program.U_AT u
    let v := index_mut_back p1
    ok (cont (iter1, { self with sets := v }, program2))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_4]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_4_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      batch.program.BatchProgram.round_4_loop.body iter1 self1 program1)
    (iter, self, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_4]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.round_4
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  let i ← batch.program.BatchProgram.attempts self
  let (self1, program1) ←
    batch.program.BatchProgram.round_4_loop { start := 0#usize, «end» := i }
      self program
  batch.program.BatchProgram.compare self1 program1

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_7]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_7_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
    (batch.program.BatchProgram × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
  | some a =>
    let (n, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (n1, program1) ← moulin_mpc.gadgets.Noise.open_ranges n program
    let v := index_mut_back n1
    ok (cont (iter1, { self with noise := v }, program1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_7]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_7_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      batch.program.BatchProgram.round_7_loop.body iter1 self1 program1)
    (iter, self, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_7]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.round_7
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  let i ← batch.program.BatchProgram.attempts self
  batch.program.BatchProgram.round_7_loop { start := 0#usize, «end» := i } self
    program

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_8]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_8_loop0.body
  (program : moulin_mpc.program.Program)
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    batch.program.BatchProgram × Bool) (batch.program.BatchProgram × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sound))
  | some a =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.gadgets.Noise) self.noise a
    let (i, sound1) ← moulin_mpc.gadgets.Noise.candidate n program sound
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.chosen a
    let v := index_mut_back i
    ok (cont (iter1, { self with chosen := v }, sound1))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_8]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_8_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) (sound : Bool) :
  Result (batch.program.BatchProgram × Bool)
  := do
  loop
    (fun (iter1, self1, sound1) =>
      batch.program.BatchProgram.round_8_loop0.body program iter1 self1 sound1)
    (iter, self, sound)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_8]: loop body 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_8_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
    (batch.program.BatchProgram × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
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
      let (masked, program1) ←
        moulin_mpc.gadgets.Noise.masked_noise n program i1
      let i2 ← 3#usize * a
      let i3 ← 1#usize + i2
      let (p, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.mac.Placed) self.sets i3
      let w ← moulin_mpc.program.Wires.run masked 1#usize
      let i4 ← batch.program.NOISE_AT
      let (p1, program2) ← moulin_mpc.mac.Placed.carry_in_row p program1 i4 w
      let v := index_mut_back p1
      ok (cont (iter1, { self with sets := v }, program2))
    else ok (cont (iter1, self, program))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_8]: loop 1:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_8_loop1
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      batch.program.BatchProgram.round_8_loop1.body iter1 self1 program1)
    (iter, self, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_8]: loop body 2:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.round_8_loop2.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
    (batch.program.BatchProgram × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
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
      let (bits, program1) ← moulin_mpc.gadgets.Noise.cell_bits n program i1
      let i2 ← 3#usize * a
      let i3 ← 2#usize + i2
      let (p, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.mac.Placed) self.sets i3
      let (p1, program2) ←
        moulin_mpc.mac.Placed.carry_in_row p program1 0#usize bits
      let v := index_mut_back p1
      ok (cont (iter1, { self with sets := v }, program2))
    else ok (cont (iter1, self, program))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_8]: loop 2:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.round_8_loop2
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program) :
  Result (batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) =>
      batch.program.BatchProgram.round_8_loop2.body iter1 self1 program1)
    (iter, self, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::round_8]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.round_8
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  let i ← batch.program.BatchProgram.attempts self
  let (self1, sound) ←
    batch.program.BatchProgram.round_8_loop0 { start := 0#usize, «end» := i }
      self program true
  let r ← moulin_mpc.gadgets.formed sound
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← batch.program.BatchProgram.attempts self1
    let (self2, program1) ←
      batch.program.BatchProgram.round_8_loop1
        { start := 0#usize, «end» := i1 } self1 program
    let i2 ← batch.program.BatchProgram.attempts self2
    let (self3, program2) ←
      batch.program.BatchProgram.round_8_loop2
        { start := 0#usize, «end» := i2 } self2 program1
    ok (core.result.Result.Ok (), self3, program2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self1, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::stage]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.stage
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program) :
  Result ((core.result.Result Bool moulin_mpc.error.Abort) ×
    batch.program.BatchProgram × moulin_mpc.program.Program)
  := do
  let i ← self.round + 1#usize
  match i.val with
  | 1 =>
    let (self1, program1) ←
      batch.program.BatchProgram.round_1 { self with round := 1#usize } program
    ok (core.result.Result.Ok true, self1, program1)
  | 2 =>
    let (self1, program1) ←
      batch.program.BatchProgram.round_2 { self with round := 2#usize } program
    ok (core.result.Result.Ok true, self1, program1)
  | 3 =>
    let (self1, program1) ←
      batch.program.BatchProgram.round_3 { self with round := 3#usize } program
    ok (core.result.Result.Ok true, self1, program1)
  | 4 =>
    let (self1, program1) ←
      batch.program.BatchProgram.round_4 { self with round := 4#usize } program
    ok (core.result.Result.Ok true, self1, program1)
  | 5 =>
    let (self1, program1) ←
      batch.program.BatchProgram.compare { self with round := 5#usize } program
    ok (core.result.Result.Ok true, self1, program1)
  | 6 =>
    let (self1, program1) ←
      batch.program.BatchProgram.compare { self with round := 6#usize } program
    ok (core.result.Result.Ok true, self1, program1)
  | 7 =>
    let (self1, program1) ←
      batch.program.BatchProgram.round_7 { self with round := 7#usize } program
    ok (core.result.Result.Ok true, self1, program1)
  | 8 =>
    let (r, self1, program1) ←
      batch.program.BatchProgram.round_8 { self with round := 8#usize } program
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok true, self1, program1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r1, self1, program1)
  | _ => ok (core.result.Result.Ok false, { self with round := i }, program)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::rows]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.rows
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program)
  (a : Std.Usize) :
  Result online.AttemptRows
  := do
  let i ← 3#usize * a
  let i1 ← 3#usize + i
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i1
  let r ← moulin_mpc.mac.Placed.keep p program
  let i2 ← 3#usize * a
  let i3 ← 1#usize + i2
  let p1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i3
  let r1 ← moulin_mpc.mac.Placed.keep p1 program
  let i4 ← 3#usize * a
  let i5 ← 2#usize + i4
  let p2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i5
  let r2 ← moulin_mpc.mac.Placed.keep p2 program
  let i6 ← batch.program.BatchProgram.attempts self
  let i7 ← 3#usize * i6
  let i8 ← 2#usize + i7
  let i9 ← i8 + a
  let p3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets i9
  let r3 ← moulin_mpc.mac.Placed.keep p3 program
  ok { digits := r, test := r1, cells := r2, cover := r3 }

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::keep]: loop body 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop_body]
def _root_.moulin_unaided.batch.program.BatchProgram.keep_loop.body
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Std.Usize × online.AttemptRows)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × online.AttemptRows))) (batch.program.BatchProgram ×
    (alloc.vec.Vec (Std.Usize × online.AttemptRows))))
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
      let ar ← batch.program.BatchProgram.rows self program a
      let attempts1 ← alloc.vec.Vec.push attempts (a, ar)
      ok (cont (iter1, attempts1))
    else ok (cont (iter1, attempts))

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::keep]: loop 0:
    Source: 'moulin/unaided/src/batch/program.rs' -/
@[rust_loop]
def _root_.moulin_unaided.batch.program.BatchProgram.keep_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.program.BatchProgram)
  (program : moulin_mpc.program.Program)
  (attempts : alloc.vec.Vec (Std.Usize × online.AttemptRows)) :
  Result (batch.program.BatchProgram × (alloc.vec.Vec (Std.Usize ×
    online.AttemptRows)))
  := do
  loop
    (fun (iter1, attempts1) => batch.program.BatchProgram.keep_loop.body self
      program iter1 attempts1)
    (iter, attempts)

/-- [moulin_unaided::batch::program::{moulin_unaided::batch::program::BatchProgram}::keep]:
    Source: 'moulin/unaided/src/batch/program.rs' -/
def _root_.moulin_unaided.batch.program.BatchProgram.keep
  (self : batch.program.BatchProgram) (program : moulin_mpc.program.Program) :
  Result batch.program.Kept
  := do
  let i ← batch.program.BatchProgram.attempts self
  let attempts :=
    alloc.vec.Vec.with_capacity (Std.Usize × online.AttemptRows) i
  let i1 ← batch.program.BatchProgram.attempts self
  let (self1, attempts1) ←
    batch.program.BatchProgram.keep_loop { start := 0#usize, «end» := i1 } self
      program attempts
  let s := alloc.vec.Vec.deref self1.sets
  let k ← load.Loading.keep self1.loading program s
  ok { loaded := k, attempts := attempts1 }

end moulin_unaided
