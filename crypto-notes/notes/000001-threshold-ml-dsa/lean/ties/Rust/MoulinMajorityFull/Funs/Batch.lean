-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Audit
import Rust.MoulinMajorityFull.Funs.Circuit
import Rust.MoulinMajorityFull.Funs.CoreSrcOption
import Rust.MoulinMajorityFull.Funs.Dealt
import Rust.MoulinMajorityFull.Funs.Dist
import Rust.MoulinMajorityFull.Funs.EngineCheck
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.MoulinMajorityFull.Funs.Hadamard
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.Key
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.Link
import Rust.MoulinMajorityFull.Funs.LinkReceived
import Rust.MoulinMajorityFull.Funs.Ntt
import Rust.MoulinMajorityFull.Funs.Open
import Rust.MoulinMajorityFull.Funs.PackedBlocks
import Rust.MoulinMajorityFull.Funs.PackedCheck
import Rust.MoulinMajorityFull.Funs.PackedDeal
import Rust.MoulinMajorityFull.Funs.PackedGiven
import Rust.MoulinMajorityFull.Funs.PackedLayout
import Rust.MoulinMajorityFull.Funs.PackedProgram
import Rust.MoulinMajorityFull.Funs.PackedReveal
import Rust.MoulinMajorityFull.Funs.PackedShape
import Rust.MoulinMajorityFull.Funs.Params
import Rust.MoulinMajorityFull.Funs.Pick
import Rust.MoulinMajorityFull.Funs.Prep
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Rounds
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Signing
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Line
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Audit
import Rust.MoulinMajorityFull.Types.Batch
import Rust.MoulinMajorityFull.Types.Circuit
import Rust.MoulinMajorityFull.Types.CoordinatorRelay
import Rust.MoulinMajorityFull.Types.Dealt
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Open
import Rust.MoulinMajorityFull.Types.PackedGiven
import Rust.MoulinMajorityFull.Types.PackedProgram
import Rust.MoulinMajorityFull.Types.PackedReveal
import Rust.MoulinMajorityFull.Types.PackedShape
import Rust.MoulinMajorityFull.Types.Params
import Rust.MoulinMajorityFull.Types.Prep
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Signing
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::batch::BLOCK_RUNS]
    Source: 'moulin/majority-full/src/batch.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.batch.BLOCK_RUNS : Std.Usize := 22#usize

/-- [moulin_majority_full::batch::BLOCK_SIGNS]
    Source: 'moulin/majority-full/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.batch.BLOCK_SIGNS : Result Std.Usize := do
  let i ← dist.BLOCK
  batch.BLOCK_RUNS * i

/-- [moulin_majority_full::batch::COIN_SIGNS]
    Source: 'moulin/majority-full/src/batch.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.batch.COIN_SIGNS : Std.Usize := 764#usize

/-- [moulin_majority_full::batch::Preparing::audit]:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[trait_default]
def _root_.moulin_majority_full.batch.Preparing.audit.default
  {Self : Type} (self : Self) (d : audit.Drawn) (r : audit.Rounding)
  (r1 : link.received.Received) (s : Slice field.Fq)
  (r2 : link.received.Received) :
  Result ((core.result.Result Unit End) × Self)
  := do
  ok (core.result.Result.Ok (), self)

/-- Trait implementation: [moulin_majority_full::batch::{impl moulin_majority_full::batch::Preparing for moulin_majority_full::link::Link}]
    Source: 'moulin/majority-full/src/batch.rs' -/
@[reducible]
def _root_.moulin_majority_full.link.Link.Insts.Moulin_majority_fullBatchPreparing : batch.Preparing
  link.Link := {
  openOpenerInst := link.Link.Insts.Moulin_majority_fullOpenOpener
  audit := batch.Preparing.audit.default
}

/-- [moulin_majority_full::batch::{impl moulin_majority_full::batch::Preparing for moulin_majority_full::coordinator::Relay}::audit]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullBatchPreparing.audit
  (self : coordinator.Relay) (drawn : audit.Drawn) (on : audit.Rounding)
  (first : link.received.Received) (dy : Slice field.Fq)
  (told : link.received.Received) :
  Result ((core.result.Result Unit End) × coordinator.Relay)
  := do
  audit.Drawn.test drawn self on first dy told

/-- Trait implementation: [moulin_majority_full::batch::{impl moulin_majority_full::batch::Preparing for moulin_majority_full::coordinator::Relay}]
    Source: 'moulin/majority-full/src/batch.rs' -/
@[reducible]
def _root_.moulin_majority_full.coordinator.Relay.Insts.Moulin_majority_fullBatchPreparing :
  batch.Preparing coordinator.Relay := {
  openOpenerInst := coordinator.Relay.Insts.Moulin_majority_fullOpenOpener
  audit := coordinator.Relay.Insts.Moulin_majority_fullBatchPreparing.audit
}

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop body 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.new_loop0_loop0.body
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (runs : Array program.Wires 22#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array program.Wires
    22#usize)) (Array program.Wires 22#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some j =>
    let i ← batch.BLOCK_SIGNS
    let i1 ← i * b
    let i2 ← dist.BLOCK
    let i3 ← i2 * j
    let «at» ← i1 + i3
    let i4 ← dist.BLOCK
    let i5 ← «at» + i4
    let w ← program.Wires.dealt { start := «at», «end» := i5 }
    let a ← Array.update runs j w
    ok (cont (iter1, a))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (runs : Array program.Wires 22#usize) :
  Result (Array program.Wires 22#usize)
  := do
  loop
    (fun (iter1, runs1) => batch.Circuit.new_loop0_loop0.body b iter1 runs1)
    (iter, runs)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (blocks : alloc.vec.Vec circuit.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec circuit.Block)) (program.Program × (alloc.vec.Vec
    circuit.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, blocks))
  | some b =>
    let w ← program.Wires.dealt { start := 0#usize, «end» := 0#usize }
    let runs := Array.repeat 22#usize w
    let runs1 ←
      batch.Circuit.new_loop0_loop0
        { start := 0#usize, «end» := batch.BLOCK_RUNS } b runs
    let (b1, program2) ← circuit.Block.new program1 runs1
    let blocks1 ← alloc.vec.Vec.push blocks b1
    ok (cont (iter1, program2, blocks1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.new_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (blocks : alloc.vec.Vec circuit.Block) :
  Result (program.Program × (alloc.vec.Vec circuit.Block))
  := do
  loop
    (fun (iter1, program2, blocks1) => batch.Circuit.new_loop0.body iter1
      program2 blocks1)
    (iter, program1, blocks)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop body 2:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.new_loop1.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (coins : alloc.vec.Vec circuit.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec circuit.Coin)) (program.Program × (alloc.vec.Vec
    circuit.Coin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, coins))
  | some i =>
    let i1 ← batch.COIN_SIGNS * i
    let «at» ← first + i1
    let i2 ← «at» + batch.COIN_SIGNS
    let w ← program.Wires.dealt { start := «at», «end» := i2 }
    let (c, program2) ← circuit.Coin.new program1 w
    let coins1 ← alloc.vec.Vec.push coins c
    ok (cont (iter1, program2, coins1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop 2:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.new_loop1
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (first : Std.Usize) (coins : alloc.vec.Vec circuit.Coin) :
  Result (program.Program × (alloc.vec.Vec circuit.Coin))
  := do
  loop
    (fun (iter1, program2, coins1) => batch.Circuit.new_loop1.body first iter1
      program2 coins1)
    (iter, program1, coins)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop body 3:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.new_loop2.body
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (blocks : alloc.vec.Vec circuit.Block) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec circuit.Block)) (program.Program × (alloc.vec.Vec
    circuit.Block)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, blocks))
  | some b =>
    let (b1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        circuit.Block) blocks b
    let (b2, program2) ← circuit.Block.lb_lc b1 program1
    let blocks1 := index_mut_back b2
    ok (cont (iter1, program2, blocks1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop 3:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.new_loop2
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (blocks : alloc.vec.Vec circuit.Block) :
  Result (program.Program × (alloc.vec.Vec circuit.Block))
  := do
  loop
    (fun (iter1, program2, blocks1) => batch.Circuit.new_loop2.body iter1
      program2 blocks1)
    (iter, program1, blocks)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop body 4:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.new_loop3.body
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (coins : alloc.vec.Vec circuit.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec circuit.Coin)) (program.Program × (alloc.vec.Vec
    circuit.Coin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, coins))
  | some i =>
    let (c, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        circuit.Coin) coins i
    let (c1, program2) ← circuit.Coin.impl.pairs c program1
    let coins1 := index_mut_back c1
    ok (cont (iter1, program2, coins1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]: loop 4:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.new_loop3
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (coins : alloc.vec.Vec circuit.Coin) :
  Result (program.Program × (alloc.vec.Vec circuit.Coin))
  := do
  loop
    (fun (iter1, program2, coins1) => batch.Circuit.new_loop3.body iter1
      program2 coins1)
    (iter, program1, coins)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::new]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.Circuit.new
  (program1 : program.Program) (attempts : Std.Usize) :
  Result (batch.Circuit × program.Program)
  := do
  let i ← dist.ATTEMPTS
  let i1 ← attempts / i
  let (program2, blocks) ←
    batch.Circuit.new_loop0 { start := 0#usize, «end» := i1 } program1
      (alloc.vec.Vec.new circuit.Block)
  let i2 := alloc.vec.Vec.len blocks
  let i3 ← batch.BLOCK_SIGNS
  let first ← i3 * i2
  let (program3, coins) ←
    batch.Circuit.new_loop1 { start := 0#usize, «end» := attempts } program2
      first (alloc.vec.Vec.new circuit.Coin)
  let i4 := alloc.vec.Vec.len blocks
  let (program4, blocks1) ←
    batch.Circuit.new_loop2 { start := 0#usize, «end» := i4 } program3 blocks
  let i5 := alloc.vec.Vec.len coins
  let (program5, coins1) ←
    batch.Circuit.new_loop3 { start := 0#usize, «end» := i5 } program4 coins
  ok ({ blocks := blocks1, coins := coins1 }, program5)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::level]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.level_loop0.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec circuit.Coin) (program1 : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    circuit.Coin) × program.Program) ((alloc.vec.Vec circuit.Coin) ×
    program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program1))
  | some i =>
    let (c, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        circuit.Coin) v i
    let (c1, program2) ← circuit.Coin.level c program1 r
    let v1 := index_mut_back c1
    ok (cont (iter1, v1, program2))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::level]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.level_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Coin)
  (program1 : program.Program) (r : Std.Usize) :
  Result ((alloc.vec.Vec circuit.Coin) × program.Program)
  := do
  loop
    (fun (iter1, v1, program2) => batch.Circuit.level_loop0.body r iter1 v1
      program2)
    (iter, v, program1)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::level]: loop body 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.level_loop1.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec circuit.Coin) (program1 : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    circuit.Coin) × program.Program) ((alloc.vec.Vec circuit.Coin) ×
    program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program1))
  | some i =>
    let (c, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        circuit.Coin) v i
    let (c1, program2) ← circuit.Coin.joins c program1 r
    let v1 := index_mut_back c1
    ok (cont (iter1, v1, program2))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::level]: loop 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.level_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Coin)
  (program1 : program.Program) (r : Std.Usize) :
  Result ((alloc.vec.Vec circuit.Coin) × program.Program)
  := do
  loop
    (fun (iter1, v1, program2) => batch.Circuit.level_loop1.body r iter1 v1
      program2)
    (iter, v, program1)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::level]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.Circuit.level
  (self : batch.Circuit) (program1 : program.Program) (r : Std.Usize) :
  Result (batch.Circuit × program.Program)
  := do
  let i := alloc.vec.Vec.len self.coins
  let (v, program2) ←
    batch.Circuit.level_loop0 { start := 0#usize, «end» := i } self.coins
      program1 r
  if r < 3#usize
  then
    let i1 := alloc.vec.Vec.len v
    let (v1, program3) ←
      batch.Circuit.level_loop1 { start := 0#usize, «end» := i1 } v program2 r
    ok ({ self with coins := v1 }, program3)
  else ok ({ self with coins := v }, program2)

/-- [moulin_majority_full::batch::scaled]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.scaled
  (program1 : program.Program) (params1 : params.Params)
  (slots : program.Wires) (start : Std.Usize) («end» : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let i ← start / ntt.N
  let i1 ← params.Params.scale params1 i
  let f ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i1
  let scale ← program.By.number f
  let w ← program.Wires.slice slots { start, «end» }
  let s ← lift (Array.to_slice (Array.make 1#usize [ (w, scale) ]))
  program.Program.lanes program1 s

/-- [moulin_majority_full::batch::cross]: loop body 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.cross_loop0_loop0.body
  (program1 : program.Program) (first : program.Wires) (second : program.Wires)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some b =>
    let wire1 ←
      if b < params.PART_1
      then
        do
        let i ← ntt.N * b
        let i1 ← i + k
        program.Program.at program1 first i1
      else
        do
        let i ← b - params.PART_1
        let i1 ← ntt.N * i
        let i2 ← i1 + k
        program.Program.at program1 second i2
    let wires1 ← alloc.vec.Vec.push wires wire1
    ok (cont (iter1, wires1))

/-- [moulin_majority_full::batch::cross]: loop 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.cross_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (first : program.Wires) (second : program.Wires)
  (wires : alloc.vec.Vec program.Wire) (k : Std.Usize) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, wires1) => batch.cross_loop0_loop0.body program1 first second
      k iter1 wires1)
    (iter, wires)

/-- [moulin_majority_full::batch::cross]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.cross_loop0.body
  (program1 : program.Program) (first : program.Wires) (second : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (wires : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some k =>
    let wires1 ←
      batch.cross_loop0_loop0 { start := 0#usize, «end» := params.POLYNOMIALS }
        program1 first second wires k
    ok (cont (iter1, wires1))

/-- [moulin_majority_full::batch::cross]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.cross_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (first : program.Wires) (second : program.Wires)
  (wires : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, wires1) => batch.cross_loop0.body program1 first second iter1
      wires1)
    (iter, wires)

/-- [moulin_majority_full::batch::cross]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.cross
  (program1 : program.Program) (params1 : params.Params) (nx : program.Wires)
  (mirrored : program.Wires) :
  Result (program.Masked × program.Program)
  := do
  let (slots, program2) ← program.Program.map program1 nx program.Mapping.Slots
  let i ← ntt.N * params.PART_1
  let (first, program3) ← batch.scaled program2 params1 slots 0#usize i
  let i1 ← ntt.N * params.PART_1
  let (second, program4) ←
    batch.scaled program3 params1 slots i1 dist.COORDINATES
  let i2 ← ntt.N * params.POLYNOMIALS
  let wires := alloc.vec.Vec.with_capacity program.Wire i2
  let wires1 ←
    batch.cross_loop0 { start := 0#usize, «end» := ntt.N } program4 first
      second wires
  let s := alloc.vec.Vec.deref wires1
  let (scaled, program5) ← program.Program.list program4 s
  program.Program.masked program5 program.Dealt.Kept ntt.N
    (Array.make 2#usize [ scaled, mirrored ]) none

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.run_loop0.body
  (v : alloc.vec.Vec circuit.Block) (live : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (nonces : alloc.vec.Vec ((core.ops.range.Range Std.Usize) × program.Wires)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec ((core.ops.range.Range Std.Usize) × program.Wires)))
    (program.Program × (alloc.vec.Vec ((core.ops.range.Range Std.Usize) ×
    program.Wires))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, nonces))
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Block)
        v b
    let i ← dist.BLOCK
    let i1 ← i * b
    let i2 ← b + 1#usize
    let i3 ← dist.BLOCK
    let i4 ← i3 * i2
    let w ← program.Wires.slice live { start := i1, «end» := i4 }
    let (p, program2) ← circuit.Block.nonces b1 program1 w
    let nonces1 ← alloc.vec.Vec.push nonces p
    ok (cont (iter1, program2, nonces1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.run_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Block)
  (program1 : program.Program) (live : program.Wires)
  (nonces : alloc.vec.Vec ((core.ops.range.Range Std.Usize) × program.Wires)) :
  Result (program.Program × (alloc.vec.Vec ((core.ops.range.Range Std.Usize) ×
    program.Wires)))
  := do
  loop
    (fun (iter1, program2, nonces1) => batch.Circuit.run_loop0.body v live
      iter1 program2 nonces1)
    (iter, program1, nonces)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop body 2:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.run_loop1_loop0.body
  (program1 : program.Program) (slots : program.Wires) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (mirrored : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mirrored)
  | some b =>
    let i ← ntt.N * b
    let i1 ← i + ntt.N
    let i2 ← i1 - 1#usize
    let i3 ← i2 - k
    let w ← program.Program.at program1 slots i3
    let mirrored1 ← alloc.vec.Vec.push mirrored w
    ok (cont (iter1, mirrored1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop 2:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.run_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (slots : program.Wires) (mirrored : alloc.vec.Vec program.Wire)
  (k : Std.Usize) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, mirrored1) => batch.Circuit.run_loop1_loop0.body program1
      slots k iter1 mirrored1)
    (iter, mirrored)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop body 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.run_loop1.body
  (program1 : program.Program) (slots : program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (mirrored : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mirrored)
  | some k =>
    let mirrored1 ←
      batch.Circuit.run_loop1_loop0
        { start := 0#usize, «end» := params.POLYNOMIALS } program1 slots
        mirrored k
    ok (cont (iter1, mirrored1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.run_loop1
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (slots : program.Wires) (mirrored : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, mirrored1) => batch.Circuit.run_loop1.body program1 slots
      iter1 mirrored1)
    (iter, mirrored)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop body 3:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.run_loop2.body
  (params1 : params.Params)
  (nonces : alloc.vec.Vec ((core.ops.range.Range Std.Usize) × program.Wires))
  (mirrored : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (starts : alloc.vec.Vec Std.Usize)
  (made : alloc.vec.Vec (Option program.Masked)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Option program.Masked)))
    (program.Program × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Option
    program.Masked))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, starts, made))
  | some i =>
    let i1 ← dist.ATTEMPTS
    let i2 ← i / i1
    let (revealed, nx) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((core.ops.range.Range Std.Usize) × program.Wires)) nonces i2
    let i3 ← dist.ATTEMPTS
    let i4 ← i % i3
    let «at» ← dist.COORDINATES * i4
    let i5 ← revealed.start + «at»
    let starts1 ← alloc.vec.Vec.push starts i5
    let i6 ← «at» + dist.COORDINATES
    let w ← program.Wires.slice nx { start := «at», «end» := i6 }
    let (m, program2) ← batch.cross program1 params1 w mirrored
    let made1 ← alloc.vec.Vec.push made (some m)
    ok (cont (iter1, program2, starts1, made1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop 3:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.run_loop2
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (params1 : params.Params)
  (nonces : alloc.vec.Vec ((core.ops.range.Range Std.Usize) × program.Wires))
  (mirrored : program.Wires) (starts : alloc.vec.Vec Std.Usize)
  (made : alloc.vec.Vec (Option program.Masked)) :
  Result (program.Program × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (Option
    program.Masked)))
  := do
  loop
    (fun (iter1, program2, starts1, made1) => batch.Circuit.run_loop2.body
      params1 nonces mirrored iter1 program2 starts1 made1)
    (iter, program1, starts, made)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop body 4:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.run_loop3.body
  {P : Type} (PreparingInst : batch.Preparing P) (self : batch.Circuit)
  (role : P) (program1 : program.Program) (r : Std.Usize)
  (revealed : core.result.Result Unit End) :
  Result (ControlFlow (batch.Circuit × P × program.Program × Std.Usize ×
    (core.result.Result Unit End)) (batch.Circuit × P × program.Program ×
    (core.result.Result Unit End)))
  := do
  if r < 6#usize
  then
    let b ← core.result.Result.is_ok revealed
    if b
    then
      let (self1, program2) ← batch.Circuit.level self program1 r
      key.afresh
      let (revealed1, role1, program3) ←
        prep.reveal PreparingInst.openOpenerInst.prepRunningInst role program2
      let r1 ← r + 1#usize
      ok (cont (self1, role1, program3, r1, revealed1))
    else ok (done (self, role, program1, revealed))
  else ok (done (self, role, program1, revealed))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop 4:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.run_loop3
  {P : Type} (PreparingInst : batch.Preparing P) (self : batch.Circuit)
  (role : P) (program1 : program.Program) (r : Std.Usize)
  (revealed : core.result.Result Unit End) :
  Result (batch.Circuit × P × program.Program × (core.result.Result Unit End))
  := do
  loop
    (fun (self1, role1, program2, r1, revealed1) =>
      batch.Circuit.run_loop3.body PreparingInst self1 role1 program2 r1
      revealed1)
    (self, role, program1, r, revealed)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop body 5:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.run_loop4.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Coin)
  (program1 : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    circuit.Coin) × program.Program) ((alloc.vec.Vec circuit.Coin) ×
    program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, program1))
  | some i =>
    let (c, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        circuit.Coin) v i
    let (c1, program2) ← circuit.Coin.impl.bounds c program1
    let v1 := index_mut_back c1
    ok (cont (iter1, v1, program2))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop 5:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.run_loop4
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Coin)
  (program1 : program.Program) :
  Result ((alloc.vec.Vec circuit.Coin) × program.Program)
  := do
  loop
    (fun (iter1, v1, program2) => batch.Circuit.run_loop4.body iter1 v1
      program2)
    (iter, v, program1)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop body 7:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.run_loop5_loop0.body
  (v : alloc.vec.Vec circuit.Coin) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (tied : alloc.vec.Vec (Option program.Masked)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (Option program.Masked))) (program.Program × (alloc.vec.Vec
    (Option program.Masked))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, tied))
  | some c =>
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Coin)
        v i
    let (gn_gr, program2) ← circuit.Coin.gn_gr c1 program1 c
    let c2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Coin)
        v i
    let (hot, program3) ← circuit.Coin.hot c2 program2 c
    let w ← program.Wires.run gn_gr 1#usize
    let s ← lift (Array.to_slice (Array.make 2#usize [ w, hot ]))
    let (both, program4) ← program.Program.concat program3 s
    let (m, program5) ← program.Program.tie program4 both
    let tied1 ← alloc.vec.Vec.push tied (some m)
    ok (cont (iter1, program5, tied1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop 7:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.run_loop5_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Coin)
  (program1 : program.Program) (tied : alloc.vec.Vec (Option program.Masked))
  (i : Std.Usize) :
  Result (program.Program × (alloc.vec.Vec (Option program.Masked)))
  := do
  loop
    (fun (iter1, program2, tied1) => batch.Circuit.run_loop5_loop0.body v i
      iter1 program2 tied1)
    (iter, program1, tied)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop body 6:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.run_loop5.body
  (v : alloc.vec.Vec circuit.Coin) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (tied : alloc.vec.Vec (Option program.Masked)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (Option program.Masked))) (program.Program × (alloc.vec.Vec
    (Option program.Masked))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, tied))
  | some i =>
    let (program2, tied1) ←
      batch.Circuit.run_loop5_loop0
        { start := 0#usize, «end» := dist.CANDIDATES } v program1 tied i
    ok (cont (iter1, program2, tied1))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop 6:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.run_loop5
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Coin)
  (program1 : program.Program) (tied : alloc.vec.Vec (Option program.Masked)) :
  Result (program.Program × (alloc.vec.Vec (Option program.Masked)))
  := do
  loop
    (fun (iter1, program2, tied1) => batch.Circuit.run_loop5.body v iter1
      program2 tied1)
    (iter, program1, tied)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop body 8:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.Circuit.run_loop6.body
  (v : alloc.vec.Vec circuit.Coin) (program1 : program.Program)
  (starts : alloc.vec.Vec Std.Usize)
  (made : alloc.vec.Vec (Option program.Masked))
  (tied : alloc.vec.Vec (Option program.Masked))
  (attempts : alloc.vec.Vec batch.Revealed) (number : Std.Usize)
  (good : core.result.Result (Option Std.Usize) End) :
  Result (ControlFlow ((alloc.vec.Vec (Option program.Masked)) × (alloc.vec.Vec
    (Option program.Masked)) × (alloc.vec.Vec batch.Revealed) × Std.Usize ×
    (core.result.Result (Option Std.Usize) End)) ((alloc.vec.Vec
    batch.Revealed) × (core.result.Result (Option Std.Usize) End)))
  := do
  let i := alloc.vec.Vec.len v
  if number < i
  then
    let b ← core.result.Result.is_ok good
    if b
    then
      let c ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          circuit.Coin) v number
      let good1 ← circuit.Coin.good c program1
      let (made1, tied1, attempts1, good2) ←
        match good1 with
        | core.result.Result.Ok o =>
          do
          let (v1, v2, v3) ←
            match o with
            | none => ok (made, tied, attempts)
            | some c1 =>
              if c1 < dist.CANDIDATES
              then
                do
                let i1 ← dist.CANDIDATES * number
                let i2 ← i1 + c1
                let (o1, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice (Option
                    program.Masked)) tied i2
                let (coin, o2) := core.option.Option.take o1
                let (o3, index_mut_back1) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice (Option
                    program.Masked)) made number
                let (u, o4) := core.option.Option.take o3
                match coin with
                | none =>
                  let made2 := index_mut_back1 o4
                  let tied2 := index_mut_back o2
                  ok (made2, tied2, attempts)
                | some coin1 =>
                  match u with
                  | none =>
                    let made2 := index_mut_back1 o4
                    let tied2 := index_mut_back o2
                    ok (made2, tied2, attempts)
                  | some u1 =>
                    let start ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                        starts number
                    let attempts2 ←
                      alloc.vec.Vec.push attempts
                        ({ number, nx := start, u := u1, coin := coin1 } :
                        batch.Revealed)
                    let made2 := index_mut_back1 o4
                    let tied2 := index_mut_back o2
                    ok (made2, tied2, attempts2)
              else ok (made, tied, attempts)
          ok (v1, v2, v3, good1)
        | core.result.Result.Err _ => ok (made, tied, attempts, good1)
      let number1 ← number + 1#usize
      ok (cont (made1, tied1, attempts1, number1, good2))
    else ok (done (attempts, good))
  else ok (done (attempts, good))

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]: loop 8:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.Circuit.run_loop6
  (v : alloc.vec.Vec circuit.Coin) (program1 : program.Program)
  (starts : alloc.vec.Vec Std.Usize)
  (made : alloc.vec.Vec (Option program.Masked))
  (tied : alloc.vec.Vec (Option program.Masked))
  (attempts : alloc.vec.Vec batch.Revealed) (number : Std.Usize)
  (good : core.result.Result (Option Std.Usize) End) :
  Result ((alloc.vec.Vec batch.Revealed) × (core.result.Result (Option
    Std.Usize) End))
  := do
  loop
    (fun (made1, tied1, attempts1, number1, good1) =>
      batch.Circuit.run_loop6.body v program1 starts made1 tied1 attempts1
      number1 good1)
    (made, tied, attempts, number, good)

/-- [moulin_majority_full::batch::{moulin_majority_full::batch::Circuit}::run]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.Circuit.run
  {P : Type} (PreparingInst : batch.Preparing P) (self : batch.Circuit)
  (role : P) (program1 : program.Program) (params1 : params.Params)
  (live : program.Wires) (m : program.Wires) :
  Result ((core.result.Result (alloc.vec.Vec batch.Revealed) End) × P ×
    program.Program)
  := do
  let i := alloc.vec.Vec.len self.blocks
  let nonces :=
    alloc.vec.Vec.with_capacity ((core.ops.range.Range Std.Usize) ×
      program.Wires) i
  let i1 := alloc.vec.Vec.len self.blocks
  let (program2, nonces1) ←
    batch.Circuit.run_loop0 { start := 0#usize, «end» := i1 } self.blocks
      program1 live nonces
  let (self1, program3) ← batch.Circuit.level self program2 1#usize
  key.afresh
  let (r, role1, program4) ←
    prep.reveal PreparingInst.openOpenerInst.prepRunningInst role program3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (slots, program5) ←
      program.Program.map program4 m program.Mapping.Slots
    let i2 ← ntt.N * params.POLYNOMIALS
    let mirrored := alloc.vec.Vec.with_capacity program.Wire i2
    let mirrored1 ←
      batch.Circuit.run_loop1 { start := 0#usize, «end» := ntt.N } program5
        slots mirrored
    let s := alloc.vec.Vec.deref mirrored1
    let (mirrored2, program6) ← program.Program.list program5 s
    let i3 := alloc.vec.Vec.len self1.coins
    let starts := alloc.vec.Vec.with_capacity Std.Usize i3
    let i4 := alloc.vec.Vec.len self1.coins
    let made := alloc.vec.Vec.with_capacity (Option program.Masked) i4
    let i5 := alloc.vec.Vec.len self1.coins
    let (program7, starts1, made1) ←
      batch.Circuit.run_loop2 { start := 0#usize, «end» := i5 } program6
        params1 nonces1 mirrored2 starts made
    let (self2, role2, program8, revealed) ←
      batch.Circuit.run_loop3 PreparingInst self1 role1 program7 2#usize
        (core.result.Result.Ok ())
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch revealed
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i6 := alloc.vec.Vec.len self2.coins
      let (v, program9) ←
        batch.Circuit.run_loop4 { start := 0#usize, «end» := i6 } self2.coins
          program8
      let i7 := alloc.vec.Vec.len v
      let i8 ← dist.CANDIDATES * i7
      let tied := alloc.vec.Vec.with_capacity (Option program.Masked) i8
      let i9 := alloc.vec.Vec.len v
      let (program10, tied1) ←
        batch.Circuit.run_loop5 { start := 0#usize, «end» := i9 } v program9
          tied
      key.afresh
      let (r1, role3, program11) ←
        prep.reveal PreparingInst.openOpenerInst.prepRunningInst role2
          program10
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (attempts, good) ←
          batch.Circuit.run_loop6 v program11 starts1 made1 tied1
            (alloc.vec.Vec.new batch.Revealed) 0#usize (core.result.Result.Ok
            none)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch good
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok attempts, role3, program11)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec batch.Revealed) (core.convert.FromSame End)
              residual
          ok (r2, role3, program11)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec batch.Revealed) (core.convert.FromSame End) residual
        ok (r2, role3, program11)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec batch.Revealed) (core.convert.FromSame End) residual
      ok (r1, role2, program8)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec batch.Revealed) (core.convert.FromSame End) residual
    ok (r1, role1, program4)

/-- [moulin_majority_full::batch::candidate]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.candidate
  {T : Type} (all : Slice T) (c : Std.Usize) : Result (Slice T) := do
  let start ← dist.COORDINATES * c
  let i ← c + 1#usize
  let «end» ← dist.COORDINATES * i
  let i1 := Slice.len all
  if «end» <= i1
  then
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
      all { start, «end» }
  else
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      T) all { «end» := 0#usize }

/-- [moulin_majority_full::batch::fresh_of]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.fresh_of
  (coordinator1 : Option batch.CoordinatorPart) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match coordinator1 with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some coordinator2 =>
    let a ← Array.index_usize coordinator2.fresh k
    let s ← lift (Array.to_slice a)
    alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [moulin_majority_full::batch::{impl moulin_majority_full::packed::prepare::Images for moulin_majority_full::fips::PublicKey}::images]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images_loop.body
  (self : fips.PublicKey) (values : Slice field.Fq)
  (images : alloc.vec.Vec field.Fq) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec field.Fq) × Std.Usize) (alloc.vec.Vec
    field.Fq))
  := do
  let i ← «at» + dist.COORDINATES
  let i1 := Slice.len values
  if i <= i1
  then
    let i2 ← «at» + dist.COORDINATES
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fq) values { start := «at», «end» := i2 }
    let s1 ← signing.image self s
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v
    let images1 ←
      alloc.vec.Vec.extend_from_slice field.Fq.Insts.CoreCloneClone images s2
    let at1 ← «at» + dist.COORDINATES
    ok (cont (images1, at1))
  else ok (done images)

/-- [moulin_majority_full::batch::{impl moulin_majority_full::packed::prepare::Images for moulin_majority_full::fips::PublicKey}::images]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images_loop
  (self : fips.PublicKey) (values : Slice field.Fq)
  (images : alloc.vec.Vec field.Fq) («at» : Std.Usize) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (images1, at1) =>
      fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images_loop.body
      self values images1 at1)
    (images, «at»)

/-- [moulin_majority_full::batch::{impl moulin_majority_full::packed::prepare::Images for moulin_majority_full::fips::PublicKey}::images]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images
  (self : fips.PublicKey) (values : Slice field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  let i := Slice.len values
  let i1 ← i / dist.COORDINATES
  let i2 ← fips.LEN_K
  let i3 ← i1 * i2
  let images := alloc.vec.Vec.with_capacity field.Fq i3
  fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images_loop self
    values images 0#usize

/-- Trait implementation: [moulin_majority_full::batch::{impl moulin_majority_full::packed::prepare::Images for moulin_majority_full::fips::PublicKey}]
    Source: 'moulin/majority-full/src/batch.rs' -/
@[reducible]
def _root_.moulin_majority_full.fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages :
  packed.prepare.Images fips.PublicKey := {
  images := fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images
}

/-- [moulin_majority_full::batch::images_of]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.images_of_loop.body
  (key1 : fips.PublicKey) (dy : Slice field.Fq) (live : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (images : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done images)
  | some i =>
    let i1 ← Slice.index_usize live i
    let s ← batch.candidate dy i1
    let s1 ← signing.image key1 s
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v
    let images1 ←
      alloc.vec.Vec.extend_from_slice field.Fq.Insts.CoreCloneClone images s2
    ok (cont (iter1, images1))

/-- [moulin_majority_full::batch::images_of]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.images_of_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : fips.PublicKey)
  (dy : Slice field.Fq) (live : Slice Std.Usize)
  (images : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, images1) => batch.images_of_loop.body key1 dy live iter1
      images1)
    (iter, images)

/-- [moulin_majority_full::batch::images_of]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.images_of
  (key1 : fips.PublicKey) (dy : Slice field.Fq) (live : Slice Std.Usize) :
  Result (alloc.vec.Vec field.Fq)
  := do
  let i := Slice.len live
  batch.images_of_loop { start := 0#usize, «end» := i } key1 dy live
    (alloc.vec.Vec.new field.Fq)

/-- [moulin_majority_full::batch::entries_of]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.entries_of
  (link1 : Option link.Link) (drawn : audit.Drawn) (params1 : params.Params)
  (points : dealt.Points) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  match link1 with
  | none =>
    let data := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 3#usize
    let data1 ← alloc.vec.Vec.push data (alloc.vec.Vec.new Std.U8)
    alloc.vec.Vec.push data1 (alloc.vec.Vec.new Std.U8)
  | some link2 => audit.Drawn.entries drawn link2 params1 points

/-- [moulin_majority_full::batch::key_hashes_of]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.key_hashes_of
  (link1 : Option link.Link) : Result (alloc.vec.Vec Std.U8) := do
  match link1 with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some link2 => link.Link.key_hashes link2

/-- [moulin_majority_full::batch::field_of]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.field_of
  (link1 : Option link.Link) (on : audit.Rounding) (points : dealt.Points)
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match link1 with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some link2 =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) points.kept
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        field.Fp) v { «end» := count }
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) points.kept_q
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        field.Fq) v1 { «end» := count }
    audit.Rounding.field on link2 s s1

/-- [moulin_majority_full::batch::audited]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.audited
  {P : Type} (PreparingInst : batch.Preparing P) (role : P)
  (coordinator1 : Option batch.CoordinatorPart) (drawn : audit.Drawn)
  (on : audit.Rounding) (dy : Slice field.Fq) (told : link.received.Received) :
  Result ((core.result.Result Unit End) × P)
  := do
  match coordinator1 with
  | none => ok (core.result.Result.Ok (), role)
  | some coordinator2 =>
    PreparingInst.audit role drawn on coordinator2.first dy told

/-- [moulin_majority_full::batch::keep]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.keep
  (program1 : program.Program) (points : dealt.Points) (live : Slice Std.Usize)
  (images : Slice field.Fq) (dy : Slice field.Fq) (made : batch.Revealed) :
  Result (Std.Usize × (alloc.vec.Vec field.Fp) × signing.Attempt)
  := do
  let c ← Slice.index_usize live made.number
  let i ← made.nx + dist.COORDINATES
  let revealed ←
    program.Program.revealed program1 { start := made.nx, «end» := i }
  let coin ← dealt.Points.unmasked points program1 made.coin
  let i1 ← dist.COORDINATES * c
  let i2 ← c + 1#usize
  let i3 ← dist.COORDINATES * i2
  let nx ← dealt.Points.plus points { start := i1, «end» := i3 } revealed
  let (v, deref_mut_back) ←
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) nx
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← ntt.forward_each s
  let u ← dealt.Points.unmasked points program1 made.u
  let v1 := deref_mut_back1 s1
  let nx1 := deref_mut_back v1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) nx1
  let i4 := alloc.vec.Vec.len v2
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) u
  let i5 := alloc.vec.Vec.len v3
  let i6 ← i4 + i5
  let v4 := alloc.vec.Vec.with_capacity field.Fp i6
  let gate ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v4
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) nx1
  let s2 := alloc.vec.Vec.deref v5
  let gate1 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
      gate s2
  let v6 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) u
  let s3 := alloc.vec.Vec.deref v6
  let gate2 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
      gate1 s3
  let i7 ← fips.LEN_K
  let i8 ← i7 * made.number
  let s4 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fq) images
      { start := i8 }
  let i9 ← fips.LEN_K
  let s5 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fq) s4 { «end» := i9 }
  let image ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s5
  let z ← batch.candidate dy c
  let i10 := Slice.len z
  let i11 ← fips.LEN_L
  let i12 ← if i10 < i11
            then ok (Slice.len z)
            else fips.LEN_L
  let s6 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fq) z { «end» := i12 }
  let z1 ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s6
  let v7 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) points.kept_q
  let s7 := alloc.vec.Vec.deref v7
  let s8 ← batch.candidate s7 c
  let v8 ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s8
  let mq ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v8
  let v9 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone revealed
  ok (made.number, v9, { image, z := z1, gate := gate2, coin, mq })

/-- [moulin_majority_full::batch::outputs]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.outputs_loop.body
  (program1 : program.Program) (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp))
  (s3 : secret.Secret (alloc.vec.Vec field.Fq)) (live : Slice Std.Usize)
  (images : Slice field.Fq) (dy : Slice field.Fq)
  (revealed : Slice batch.Revealed) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
  signing.Attempt))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Std.Usize × (alloc.vec.Vec field.Fp) × signing.Attempt))))
    (alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
    signing.Attempt))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some i =>
    let r ← Slice.index_usize revealed i
    let t ←
      batch.keep program1
        { plain := s, plain_q := s1, kept := s2, kept_q := s3 } live images dy
        r
    let kept1 ← alloc.vec.Vec.push kept (some t)
    ok (cont (iter1, kept1))

/-- [moulin_majority_full::batch::outputs]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.outputs_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp))
  (s3 : secret.Secret (alloc.vec.Vec field.Fq)) (live : Slice Std.Usize)
  (images : Slice field.Fq) (dy : Slice field.Fq)
  (revealed : Slice batch.Revealed)
  (kept : alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
  signing.Attempt))) :
  Result (alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
    signing.Attempt)))
  := do
  loop
    (fun (iter1, kept1) => batch.outputs_loop.body program1 s s1 s2 s3 live
      images dy revealed iter1 kept1)
    (iter, kept)

/-- [moulin_majority_full::batch::outputs]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.outputs
  (program1 : program.Program) (points : dealt.Points) (live : Slice Std.Usize)
  (images : Slice field.Fq) (dy : Slice field.Fq)
  (revealed : Slice batch.Revealed) (attempts : Std.Usize) :
  Result batch.Outputs
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) points.kept
  let s := alloc.vec.Vec.deref v
  let i ← 2#usize * attempts
  let s1 ← batch.candidate s i
  let v1 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s1
  let m ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
  let i1 := Slice.len revealed
  let kept :=
    alloc.vec.Vec.with_capacity (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
      signing.Attempt)) i1
  let i2 := Slice.len revealed
  let kept1 ←
    batch.outputs_loop { start := 0#usize, «end» := i2 } program1 points.plain
      points.plain_q points.kept points.kept_q live images dy revealed kept
  ok { m, attempts := kept1 }

/-- [moulin_majority_full::batch::early]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.early_loop0.body
  (held : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (dy : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dy)
  | some i =>
    let v ← Slice.index_usize held i
    let s := alloc.vec.Vec.deref v
    let v1 ← wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar s
    let s1 := alloc.vec.Vec.deref v1
    let dy1 ←
      alloc.vec.Vec.extend_from_slice field.Fq.Insts.CoreCloneClone dy s1
    ok (cont (iter1, dy1))

/-- [moulin_majority_full::batch::early]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.early_loop0
  (iter : core.ops.range.Range Std.Usize) (held : Slice (alloc.vec.Vec Std.U8))
  (dy : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, dy1) => batch.early_loop0.body held iter1 dy1)
    (iter, dy)

/-- [moulin_majority_full::batch::early]: loop body 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.early_loop1.body
  (cx : program.Wires) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (live : alloc.vec.Vec program.Wires)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wires)) (alloc.vec.Vec program.Wires))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done live)
  | some i =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i1 ← dist.COORDINATES * c
    let i2 ← c + 1#usize
    let i3 ← dist.COORDINATES * i2
    let w ← program.Wires.slice cx { start := i1, «end» := i3 }
    let live1 ← alloc.vec.Vec.push live w
    ok (cont (iter1, live1))

/-- [moulin_majority_full::batch::early]: loop 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.early_loop1
  (iter : core.ops.range.Range Std.Usize) (cx : program.Wires)
  (v : alloc.vec.Vec Std.Usize) (live : alloc.vec.Vec program.Wires) :
  Result (alloc.vec.Vec program.Wires)
  := do
  loop
    (fun (iter1, live1) => batch.early_loop1.body cx v iter1 live1)
    (iter, live)

/-- [moulin_majority_full::batch::early]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.early
  {P : Type} (PreparingInst : batch.Preparing P) (role : P)
  (attempts : Std.Usize) (params1 : params.Params)
  (coordinator1 : Option batch.CoordinatorPart) (key1 : Option fips.PublicKey)
  :
  Result ((core.result.Result (program.Program × dealt.Points × batch.Outputs)
    End) × P)
  := do
  let i ← 2#usize * attempts
  let count ← i * dist.COORDINATES
  let v ← wire.Vector.bytes 64#usize
  let word ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v ])
  let a ← PreparingInst.openOpenerInst.prepRunningInst.quorum role
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let i1 ← quorum.Quorum.count q quorum.Side.Old
  let all ← link.TOLD * i1
  let a1 ← PreparingInst.openOpenerInst.prepRunningInst.quorum role
  let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a1
  let i2 ← quorum.Quorum.count q1 quorum.Side.Dealers
  let dealers ← link.TOLD * i2
  let i3 ← all - link.TOLD
  let v1 ← wire.Vector.bytes i3
  let f ← wire.Field.new wire.Route.Told (Array.make 1#usize [ v1 ])
  let v2 ← wire.Vector.bytes dealers
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array wire.Vector
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let hashes ← wire.Field.with_other_entry f ret
  let fields := alloc.vec.Vec.with_capacity wire.Field 2#usize
  let fields1 ← alloc.vec.Vec.push fields hashes
  let f1 ← wire.Field.Insts.CoreCloneClone.clone word
  let fields2 ← alloc.vec.Vec.push fields1 f1
  let data := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 2#usize
  let o ← PreparingInst.openOpenerInst.prepRunningInst.link role
  let v3 ← batch.key_hashes_of o
  let data1 ← alloc.vec.Vec.push data v3
  let v4 ← batch.fresh_of coordinator1 0#usize
  let data2 ← alloc.vec.Vec.push data1 v4
  let s ← dealt.Sizes.batch attempts
  let (r, role1) ←
    prep.deal PreparingInst.openOpenerInst.prepRunningInst role s fields2 data2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (points, program1, received) := val
    let s1 ← link.received.Received.common received 3#usize
    let r1 ←
      core.array.TryFromArrayCopySlice.try_from 64#usize core.marker.CopyU8 s1
    let first_salt ←
      core.result.Result.expect core.fmt.DebugTryFromSliceError r1 (Rust.toStr
        "a salt has 64 bytes")
    let a2 ← PreparingInst.openOpenerInst.prepRunningInst.quorum role1
    let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a2
    let a3 ← PreparingInst.openOpenerInst.prepRunningInst.rid role1
    let on ← audit.Rounding.of params1 q2 a3 first_salt
    core.mem.drop received
    let (cx, program2) ← program.Program.take program1 program.Dealt.Kept count
    let (m, program3) ←
      program.Program.take program2 program.Dealt.Kept dist.COORDINATES
    let fields3 ← rounds.empty wire.Name.Dealt
    let v5 ← wire.Vector.values_q count
    let f2 ← wire.Field.new wire.Route.Kept (Array.make 1#usize [ v5 ])
    let f3 ← wire.Field.impl.from f2 quorum.Side.Rounders
    let fields4 ← alloc.vec.Vec.push fields3 f3
    let fields5 ← alloc.vec.Vec.push fields4 word
    let data3 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 3#usize
    let data4 ← alloc.vec.Vec.push data3 (alloc.vec.Vec.new Std.U8)
    let o1 ← PreparingInst.openOpenerInst.prepRunningInst.link role1
    let v6 ← batch.field_of o1 on points count
    let data5 ← alloc.vec.Vec.push data4 v6
    let v7 ← batch.fresh_of coordinator1 1#usize
    let data6 ← alloc.vec.Vec.push data5 v7
    let (r2, role2, program4) ←
      prep.reveal_beside PreparingInst.openOpenerInst.prepRunningInst role1
        program3 fields5 data6
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r3, program5) ← program.Program.test_squares program4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 ← link.received.Received.common val1 3#usize
        let drawn ← audit.Drawn.new on.rid s2 attempts
        let held ← link.received.Received.impl.held val1 2#usize
        let i4 := Slice.len held
        let dy ←
          batch.early_loop0 { start := 0#usize, «end» := i4 } held
            (alloc.vec.Vec.new field.Fq)
        core.mem.drop val1
        let i5 := alloc.vec.Vec.len drawn.live
        let live := alloc.vec.Vec.with_capacity program.Wires i5
        let i6 := alloc.vec.Vec.len drawn.live
        let live1 ←
          batch.early_loop1 { start := 0#usize, «end» := i6 } cx drawn.live
            live
        let s3 := alloc.vec.Vec.deref live1
        let (live2, program6) ← program.Program.concat program5 s3
        let (circuit1, program7) ← batch.Circuit.new program6 attempts
        let fields6 ← audit.Drawn.fields drawn
        let i7 ← fips.LEN_K
        let i8 ← i7 * attempts
        let v8 ← wire.Vector.values_q i8
        let f4 ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v8 ])
        let fields7 ← alloc.vec.Vec.push fields6 f4
        let images ←
          match key1 with
          | none => ok (alloc.vec.Vec.new field.Fq)
          | some key2 =>
            let s4 := alloc.vec.Vec.deref dy
            let s5 := alloc.vec.Vec.deref drawn.live
            batch.images_of key2 s4 s5
        let o2 ← PreparingInst.openOpenerInst.prepRunningInst.link role2
        let data7 ← batch.entries_of o2 drawn params1 points
        let s4 := alloc.vec.Vec.deref images
        let v9 ←
          wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s4
        let data8 ← alloc.vec.Vec.push data7 v9
        let (r4, role3, program8) ←
          prep.reveal_beside PreparingInst.openOpenerInst.prepRunningInst role2
            program7 fields7 data8
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s5 := alloc.vec.Vec.deref dy
          let (r5, role4) ←
            batch.audited PreparingInst role3 coordinator1 drawn on s5 val2
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let images1 ←
              link.received.Received.values
                field.Fq.Insts.Moulin_majority_fullFieldScalar val2 3#usize
            core.mem.drop val2
            let (r6, role5, program9) ←
              batch.Circuit.run PreparingInst circuit1 role4 program8 params1
                live2 m
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let s6 := alloc.vec.Vec.deref drawn.live
              let s7 := alloc.vec.Vec.deref images1
              let s8 := alloc.vec.Vec.deref dy
              let s9 := alloc.vec.Vec.deref val3
              let outputs ← batch.outputs program9 points s6 s7 s8 s9 attempts
              ok (core.result.Result.Ok (program9, points, outputs), role5)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (program.Program × dealt.Points × batch.Outputs)
                  (core.convert.FromSame End) residual
              ok (r7, role5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (program.Program × dealt.Points × batch.Outputs)
                (core.convert.FromSame End) residual
            ok (r6, role4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (program.Program × dealt.Points × batch.Outputs)
              (core.convert.FromSame End) residual
          ok (r5, role3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (program.Program × dealt.Points × batch.Outputs)
            (core.convert.FromSame End) residual
        ok (r4, role2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (program.Program × dealt.Points × batch.Outputs)
          (core.convert.FromSame End) residual
      ok (r3, role2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (program.Program × dealt.Points × batch.Outputs) (core.convert.FromSame
        End) residual
    ok (r1, role1)

/-- [moulin_majority_full::batch::less]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.less_loop.body
  (share : Slice field.Fp) (m : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (points : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some k =>
    let f ← Slice.index_usize share k
    let f1 ← Slice.index_usize m k
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let points1 ←
      secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes points f2
    ok (cont (iter1, points1))

/-- [moulin_majority_full::batch::less]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.less_loop
  (iter : core.ops.range.Range Std.Usize) (share : Slice field.Fp)
  (m : Slice field.Fp) (points : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, points1) => batch.less_loop.body share m iter1 points1)
    (iter, points)

/-- [moulin_majority_full::batch::less]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.less
  (share : Slice field.Fp) (m : Slice field.Fp) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len share
  let i1 := Slice.len m
  let count ← if i < i1
              then ok (Slice.len share)
              else ok (Slice.len m)
  let v := alloc.vec.Vec.with_capacity field.Fp count
  let points ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  batch.less_loop { start := 0#usize, «end» := count } share m points

/-- [moulin_majority_full::batch::past]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.past
  (share : Slice field.Fp) (first : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len share
  let v ←
    if i > first
    then
      do
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) share
          { start := first }
      alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s
    else ok (alloc.vec.Vec.new field.Fp)
  secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
    field.Fp.Insts.ZeroizeDefaultIsZeroes) v

/-- [moulin_majority_full::batch::load]: loop body 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.load_loop0_loop0.body
  (number : Std.Usize) (attempts : alloc.vec.Vec (Option signing.Attempt)) :
  Result (ControlFlow (alloc.vec.Vec (Option signing.Attempt)) (alloc.vec.Vec
    (Option signing.Attempt)))
  := do
  let i := alloc.vec.Vec.len attempts
  if i < number
  then let attempts1 ← alloc.vec.Vec.push attempts none
       ok (cont attempts1)
  else ok (done attempts)

/-- [moulin_majority_full::batch::load]: loop 1:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.load_loop0_loop0
  (attempts : alloc.vec.Vec (Option signing.Attempt)) (number : Std.Usize) :
  Result (alloc.vec.Vec (Option signing.Attempt))
  := do
  loop
    (fun attempts1 => batch.load_loop0_loop0.body number attempts1)
    attempts

/-- [moulin_majority_full::batch::load]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.load_loop0.body
  (key1 : fips.PublicKey) (params1 : params.Params)
  (iter : core.ops.range.Range Std.Usize)
  (made : alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
  signing.Attempt))) (attempts : alloc.vec.Vec (Option signing.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Std.Usize × (alloc.vec.Vec field.Fp) × signing.Attempt))) ×
    (alloc.vec.Vec (Option signing.Attempt))) (alloc.vec.Vec (Option
    signing.Attempt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done attempts)
  | some i =>
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        (Std.Usize × (alloc.vec.Vec field.Fp) × signing.Attempt))) made i
    let (o2, o3) := core.option.Option.take o1
    match o2 with
    | none => let made1 := index_mut_back o3
              ok (cont (iter1, made1, attempts))
    | some t =>
      let (number, revealed, own) := t
      let s := alloc.vec.Vec.deref revealed
      let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 dist.COORDINATES
      let s1 := alloc.vec.Vec.deref v
      let y ← audit.rounded params1 s s1
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut own.image)
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) y
      let s3 := alloc.vec.Vec.deref v1
      let s4 ← signing.image key1 s3
      let v2 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) s4
      let s5 := alloc.vec.Vec.deref v2
      let s6 ← signing.add_into s2 s5
      let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut own.z)
      let v3 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) y
      let s8 := alloc.vec.Vec.deref v3
      let s9 ← signing.add_into s7 s8
      let attempts1 ← alloc.vec.Vec.truncate Global attempts number
      let v4 := deref_mut_back1 s9
      let v5 := deref_mut_back s6
      let attempts2 ← batch.load_loop0_loop0 attempts1 number
      let attempts3 ←
        alloc.vec.Vec.push attempts2 (some { own with image := v5, z := v4 })
      let made1 := index_mut_back o3
      ok (cont (iter1, made1, attempts3))

/-- [moulin_majority_full::batch::load]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.load_loop0
  (iter : core.ops.range.Range Std.Usize) (key1 : fips.PublicKey)
  (params1 : params.Params)
  (made : alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
  signing.Attempt))) (attempts : alloc.vec.Vec (Option signing.Attempt)) :
  Result (alloc.vec.Vec (Option signing.Attempt))
  := do
  loop
    (fun (iter1, made1, attempts1) => batch.load_loop0.body key1 params1 iter1
      made1 attempts1)
    (iter, made, attempts)

/-- [moulin_majority_full::batch::load]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.load
  {P : Type} (openOpenerInst : open.Opener P) (role : P)
  (key1 : fips.PublicKey) (params1 : params.Params)
  (share : secret.Secret (alloc.vec.Vec field.Fp))
  (sq : secret.Secret (alloc.vec.Vec field.Fq)) (outputs : batch.Outputs) :
  Result ((core.result.Result signing.Attempts End) × P)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) share
  let s := alloc.vec.Vec.deref v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) outputs.m
  let s1 := alloc.vec.Vec.deref v1
  let formed ← batch.less s s1
  let v2 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) share
  let s2 := alloc.vec.Vec.deref v2
  let gm ← batch.past s2 dist.COORDINATES
  core.mem.drop (share, outputs.m)
  let (r, role1) ←
    open.spread_and_list field.Fp.Insts.Moulin_majority_fullOpenOpens
      openOpenerInst role
      (Array.make 2#usize [ wire.Name.Load, wire.Name.Loaded ]) formed
      dist.COORDINATES
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
    let s4 ← ntt.forward_each s3
    let i := alloc.vec.Vec.len outputs.attempts
    let val1 := deref_mut_back s4
    let attempts ←
      batch.load_loop0 { start := 0#usize, «end» := i } key1 params1
        outputs.attempts (alloc.vec.Vec.new (Option signing.Attempt))
    let m ← fips.PublicKey.impl.matrix key1
    let ot ← pick.OffsetTable.new m
    let a ←
      signing.Attempts.new
        { key := key1, table := ot, params := params1, slots := val1, gm, sq }
        attempts
    ok (core.result.Result.Ok a, role1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signing.Attempts (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::batch::first]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.first
  (kind : task.Kind) (attempts : Std.Usize) :
  Result (alloc.vec.Vec wire.Field)
  := do
  let fields := alloc.vec.Vec.with_capacity wire.Field 2#usize
  let f ← rounds.nonces
  let fields1 ← alloc.vec.Vec.push fields f
  let i ← audit.candidates kind attempts
  let i1 ← link.TOLD * i
  let v ← wire.Vector.bytes i1
  let f1 ← wire.Field.new wire.Route.Told (Array.make 1#usize [ v ])
  let f2 ← wire.Field.impl.from f1 quorum.Side.Rounders
  alloc.vec.Vec.push fields1 f2

/-- [moulin_majority_full::batch::deal_bytes]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.deal_bytes_loop.body
  (quorum1 : quorum.Quorum) (fields : alloc.vec.Vec wire.Field)
  (iter : core.ops.range.Range Std.Usize) (bytes : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Field)
        fields i
    let v ← wire.Field.sent_in f quorum1 0#usize
    let s := alloc.vec.Vec.deref v
    let i1 ← wire.len s
    let bytes1 ← bytes + i1
    ok (cont (iter1, bytes1))

/-- [moulin_majority_full::batch::deal_bytes]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.deal_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (quorum1 : quorum.Quorum)
  (fields : alloc.vec.Vec wire.Field) (bytes : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bytes1) => batch.deal_bytes_loop.body quorum1 fields iter1
      bytes1)
    (iter, bytes)

/-- [moulin_majority_full::batch::deal_bytes]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.deal_bytes
  (quorum1 : quorum.Quorum) (attempts : Std.Usize) : Result Std.Usize := do
  let s ← dealt.Sizes.batch attempts
  let d ← dealt.Sizes.deals s
  let fields ← dealt.Deals.fields d quorum1
  let i := alloc.vec.Vec.len fields
  batch.deal_bytes_loop { start := 0#usize, «end» := i } quorum1 fields 0#usize

/-- [moulin_majority_full::batch::carried]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.carried
  (task1 : task.Task) (committee : key_share.Committee) : Result Bool := do
  let quorum1 ← quorum.Quorum.of task1 committee none
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq task1.kind task.Kind.Packed
  let bytes ←
    if b
    then
      do
      let i ← lift (UScalar.cast .Usize task1.attempts)
      packed.deal.entry_bytes quorum1 i
    else
      do
      let i ← lift (UScalar.cast .Usize task1.attempts)
      batch.deal_bytes quorum1 i
  let i ← 1#usize <<< 24#i32
  ok (bytes <= i)

/-- [moulin_majority_full::batch::seed_hashes]: loop body 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.batch.seed_hashes_loop.body
  (seeds : Slice Std.U8) (nonce : Slice Std.U8) (party : Std.U16)
  (hashes : alloc.vec.Vec Std.U8) («at» : Std.Usize) (c : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize × Std.Usize)
    (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len seeds
  if «at» < i
  then
    let i1 ← «at» + link.RUN_KEY
    let i2 := Slice.len seeds
    let «end» ← if i1 < i2
                then «at» + link.RUN_KEY
                else ok (Slice.len seeds)
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := «at», «end» }
    let a ← audit.seed_hash s nonce party c
    let s1 ← lift (Array.to_slice a)
    let hashes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 hashes s1
    let c1 ← c + 1#usize
    ok (cont (hashes1, «end», c1))
  else ok (done hashes)

/-- [moulin_majority_full::batch::seed_hashes]: loop 0:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.batch.seed_hashes_loop
  (seeds : Slice Std.U8) (nonce : Slice Std.U8) (party : Std.U16)
  (hashes : alloc.vec.Vec Std.U8) («at» : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (hashes1, at1, c1) => batch.seed_hashes_loop.body seeds nonce party
      hashes1 at1 c1)
    (hashes, «at», c)

/-- [moulin_majority_full::batch::seed_hashes]:
    Source: 'moulin/majority-full/src/batch.rs' -/
@[reducible]
def _root_.moulin_majority_full.batch.seed_hashes
  (seeds : Slice Std.U8) (nonce : Slice Std.U8) (party : Std.U16) :
  Result (alloc.vec.Vec Std.U8)
  := do
  batch.seed_hashes_loop seeds nonce party (alloc.vec.Vec.new Std.U8) 0#usize
    0#usize

/-- [moulin_majority_full::packed::prepare::first_part]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.first_part
  (values : Slice field.Fq) : Result (alloc.vec.Vec field.Fq) := do
  let i := Slice.len values
  let i1 ← fips.LEN_L
  let count ← if i < i1
              then ok (Slice.len values)
              else fips.LEN_L
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fq) values { «end» := count }
  alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s

/-- [moulin_majority_full::packed::prepare::image_of]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.image_of
  {I : Type} (ImagesInst : packed.prepare.Images I) (key1 : Option I)
  (dy : Slice field.Fq) (images : Slice field.Fq) (number : Std.Usize) :
  Result (alloc.vec.Vec field.Fq)
  := do
  match key1 with
  | none =>
    let i ← fips.LEN_K
    let i1 ← i * number
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fq) images
        { start := i1 }
    let i2 ← fips.LEN_K
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice field.Fq) s
        { «end» := i2 }
    alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s1
  | some key2 => ImagesInst.images key2 dy

/-- [moulin_majority_full::packed::prepare::forward_each]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.forward_each_loop.body
  (values : Slice field.Fp) («at» : Std.Usize) :
  Result (ControlFlow ((Slice field.Fp) × Std.Usize) (Slice field.Fp))
  := do
  let i ← «at» + ntt.N
  let i1 := Slice.len values
  if i <= i1
  then
    let i2 ← «at» + ntt.N
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) values
        { start := «at», «end» := i2 }
    let s1 ← ntt.forward s
    let at1 ← «at» + ntt.N
    let values1 := index_mut_back s1
    ok (cont (values1, at1))
  else ok (done values)

/-- [moulin_majority_full::packed::prepare::forward_each]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.forward_each_loop
  (values : Slice field.Fp) («at» : Std.Usize) : Result (Slice field.Fp) := do
  loop
    (fun (values1, at1) => packed.prepare.forward_each_loop.body values1 at1)
    (values, «at»)

/-- [moulin_majority_full::packed::prepare::forward_each]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[reducible]
def _root_.moulin_majority_full.packed.prepare.forward_each
  (values : Slice field.Fp) : Result (Slice field.Fp) := do
  packed.prepare.forward_each_loop values 0#usize

/-- [moulin_majority_full::packed::prepare::candidate]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.candidate
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (all : Slice T)
  (c : Std.Usize) :
  Result (Slice T)
  := do
  let start ← dist.COORDINATES * c
  let i ← c + 1#usize
  let «end» ← dist.COORDINATES * i
  let i1 := Slice.len all
  if «end» <= i1
  then
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
      all { start, «end» }
  else
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      T) all { «end» := 0#usize }

/-- [moulin_majority_full::packed::prepare::outputs_of]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.outputs_of_loop.body
  {I : Type} (ImagesInst : packed.prepare.Images I)
  (flow : packed.prepare.Flow) (key1 : Option I) (drawn : audit.Drawn)
  (made : Slice packed.prepare.Made) (u : Slice program.Masked)
  (images : Slice field.Fq) (good : Slice (Std.Usize × program.Wires))
  (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
  signing.Attempt))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (Std.Usize × (alloc.vec.Vec field.Fp) × signing.Attempt))))
    (packed.prepare.Flow × (alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec
    field.Fp) × signing.Attempt)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (flow, kept))
  | some i =>
    let (number, _) ← Slice.index_usize good i
    let (_, coin) ← Slice.index_usize good i
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        drawn.live number
    let i1 ← dist.ATTEMPTS
    let i2 ← number / i1
    let block ← Slice.index_usize made i2
    let i3 ← dist.ATTEMPTS
    let i4 ← number % i3
    let «at» ← dist.COORDINATES * i4
    let i5 ← «at» + dist.COORDINATES
    let w ← program.Wires.slice block.nx { start := «at», «end» := i5 }
    let gate ← program.Program.points_at flow.packed.summed w
    let (v, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) gate
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← packed.prepare.forward_each s
    let v1 := deref_mut_back1 s1
    let gate1 := deref_mut_back v1
    let m ← Slice.index_usize u number
    let s2 ← program.Program.points_at flow.packed.summed m.values
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v2
    let gate2 ←
      secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
        gate1 s3
    let s4 := alloc.vec.Vec.deref flow.dy
    let s5 ← packed.prepare.candidate field.Fq.Insts.CoreMarkerCopy s4 c
    let image ← packed.prepare.image_of ImagesInst key1 s5 images number
    let s6 := alloc.vec.Vec.deref flow.dy
    let s7 ← packed.prepare.candidate field.Fq.Insts.CoreMarkerCopy s6 c
    let z ← packed.prepare.first_part s7
    let coin1 ← program.Program.points_at flow.packed.summed coin
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) flow.mq
    let s8 := alloc.vec.Vec.deref v3
    let s9 ← packed.prepare.candidate field.Fq.Insts.CoreMarkerCopy s8 c
    let v4 ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s9
    let mq ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) v4
    let i6 ← «at» + dist.COORDINATES
    let s10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp)
        block.revealed { start := «at», «end» := i6 }
    let revealed ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s10
    let kept1 ←
      alloc.vec.Vec.push kept (some (number, revealed,
        ({ image, z, gate := gate2, coin := coin1, mq } : signing.Attempt)))
    ok (cont (iter1, kept1))

/-- [moulin_majority_full::packed::prepare::outputs_of]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.outputs_of_loop
  {I : Type} (ImagesInst : packed.prepare.Images I)
  (iter : core.ops.range.Range Std.Usize) (flow : packed.prepare.Flow)
  (key1 : Option I) (drawn : audit.Drawn) (made : Slice packed.prepare.Made)
  (u : Slice program.Masked) (images : Slice field.Fq)
  (good : Slice (Std.Usize × program.Wires))
  (kept : alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
  signing.Attempt))) :
  Result (packed.prepare.Flow × (alloc.vec.Vec (Option (Std.Usize ×
    (alloc.vec.Vec field.Fp) × signing.Attempt))))
  := do
  loop
    (fun (iter1, kept1) => packed.prepare.outputs_of_loop.body ImagesInst flow
      key1 drawn made u images good iter1 kept1)
    (iter, kept)

/-- [moulin_majority_full::packed::prepare::outputs_of]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.outputs_of
  {I : Type} (ImagesInst : packed.prepare.Images I)
  (flow : packed.prepare.Flow) (key1 : Option I) (drawn : audit.Drawn)
  (made : Slice packed.prepare.Made) (u : Slice program.Masked)
  (images : Slice field.Fq) (good : Slice (Std.Usize × program.Wires)) :
  Result batch.Outputs
  := do
  let i := Slice.len good
  let kept :=
    alloc.vec.Vec.with_capacity (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
      signing.Attempt)) i
  let i1 := Slice.len good
  let (flow1, kept1) ←
    packed.prepare.outputs_of_loop ImagesInst { start := 0#usize, «end» := i1 }
      flow key1 drawn made u images good kept
  let s ← program.Program.points_at flow1.packed.summed flow1.m
  ok { m := s, attempts := kept1 }

/-- [moulin_majority_full::packed::prepare::slot_firsts]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.slot_firsts_loop0_loop0.body
  (revealed : Slice field.Fp) (k : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (slot : Array field.Fp 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.Fp
    2#usize)) (Array field.Fp 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slot)
  | some c =>
    let i ← k * c
    let i1 ← i + s
    let f ← Slice.index_usize revealed i1
    let a ← Array.update slot c f
    ok (cont (iter1, a))

/-- [moulin_majority_full::packed::prepare::slot_firsts]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.slot_firsts_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (revealed : Slice field.Fp)
  (k : Std.Usize) (s : Std.Usize) (slot : Array field.Fp 2#usize) :
  Result (Array field.Fp 2#usize)
  := do
  loop
    (fun (iter1, slot1) => packed.prepare.slot_firsts_loop0_loop0.body revealed
      k s iter1 slot1)
    (iter, slot)

/-- [moulin_majority_full::packed::prepare::slot_firsts]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.slot_firsts_loop0.body
  (revealed : Slice field.Fp) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (firsts : alloc.vec.Vec (Option Std.Usize))
  (fault : core.result.Result Unit End) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option Std.Usize)) × (core.result.Result Unit End)) ((alloc.vec.Vec
    (Option Std.Usize)) × (core.result.Result Unit End)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (firsts, fault))
  | some s =>
    let slot := Array.repeat 2#usize field.Fp.ZERO
    let slot1 ←
      packed.prepare.slot_firsts_loop0_loop0
        { start := 0#usize, «end» := dist.CANDIDATES } revealed k s slot
    let s1 ← lift (Array.to_slice slot1)
    let r ← circuit.Coin.good_in s1
    match r with
    | core.result.Result.Ok first =>
      let firsts1 ← alloc.vec.Vec.push firsts first
      ok (cont (iter1, firsts1, fault))
    | core.result.Result.Err «end» =>
      let firsts1 ← alloc.vec.Vec.push firsts none
      ok (cont (iter1, firsts1, core.result.Result.Err «end»))

/-- [moulin_majority_full::packed::prepare::slot_firsts]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.slot_firsts_loop0
  (iter : core.ops.range.Range Std.Usize) (revealed : Slice field.Fp)
  (k : Std.Usize) (firsts : alloc.vec.Vec (Option Std.Usize))
  (fault : core.result.Result Unit End) :
  Result ((alloc.vec.Vec (Option Std.Usize)) × (core.result.Result Unit End))
  := do
  loop
    (fun (iter1, firsts1, fault1) => packed.prepare.slot_firsts_loop0.body
      revealed k iter1 firsts1 fault1)
    (iter, firsts, fault)

/-- [moulin_majority_full::packed::prepare::slot_firsts]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.slot_firsts
  (revealed : Slice field.Fp) (k : Std.Usize) :
  Result ((alloc.vec.Vec (Option Std.Usize)) × (core.result.Result Unit End))
  := do
  let firsts := alloc.vec.Vec.with_capacity (Option Std.Usize) k
  packed.prepare.slot_firsts_loop0 { start := 0#usize, «end» := k } revealed k
    firsts (core.result.Result.Ok ())

/-- [moulin_majority_full::packed::prepare::good_coins]: loop body 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.good_coins_loop0_loop0_loop0.body
  (p : program.Program) (k : Std.Usize) (s : Std.Usize) (out : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (wires : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some p1 =>
    let i ← k * p1
    let i1 ← i + s
    let w ← program.Program.at p out i1
    let wires1 ← alloc.vec.Vec.push wires w
    ok (cont (iter1, wires1))

/-- [moulin_majority_full::packed::prepare::good_coins]: loop 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.good_coins_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Program) (k : Std.Usize)
  (s : Std.Usize) (out : program.Wires) (wires : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, wires1) => packed.prepare.good_coins_loop0_loop0_loop0.body p
      k s out iter1 wires1)
    (iter, wires)

/-- [moulin_majority_full::packed::prepare::good_coins]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.good_coins_loop0_loop0.body
  (p : program.Program) (k : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i9 : Std.Usize)
  (i10 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i11 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i12 : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (tied : Slice Std.Usize) (attempts : Std.Usize) (g : Std.Usize)
  (firsts : alloc.vec.Vec (Option Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (p1 : program.Program)
  (good : alloc.vec.Vec (Std.Usize × program.Wires)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (Std.Usize × program.Wires))) (program.Program ×
    (alloc.vec.Vec (Std.Usize × program.Wires))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p1, good))
  | some s5 =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        Std.Usize)) firsts s5
    let i13 ← k * g
    let i14 ← i13 + s5
    match o1 with
    | none => ok (cont (iter1, p1, good))
    | some c =>
      if i14 < attempts
      then
        let i15 ← dist.CANDIDATES * g
        let i16 ← i15 + c
        let i17 ← Slice.index_usize tied i16
        let out ←
          packed.program.Packed.on_w
            {
              wide := p,
              summed := p1,
              layout :=
                {
                  k,
                  attempts := i,
                  width := i1,
                  mixing := i2,
                  tied := i3,
                  cx := i4,
                  covers := i5,
                  plain := i6,
                  kept := i7,
                  signs := i8
                },
              covers := s,
              kept_q := s1,
              kept := s2,
              zeros := i9,
              ties := i10,
              served := v,
              named := v1,
              next := i11,
              in_transit := v2,
              places := i12,
              reveals := v3,
              given := s3,
              given_kept := s4,
              delta := w,
              clear := v4,
              outs := v5,
              reads := v6,
              outputs := v7,
              closed := b
            } i17
        let i18 ← program.Wires.impl.len out
        let len ← i18 / k
        let wires ←
          packed.prepare.good_coins_loop0_loop0_loop0
            { start := 0#usize, «end» := len } p1 k s5 out (alloc.vec.Vec.new
            program.Wire)
        let i19 ← k * g
        let i20 ← i19 + s5
        let s6 := alloc.vec.Vec.deref wires
        let (w1, p2) ← program.Program.list p1 s6
        let good1 ← alloc.vec.Vec.push good (i20, w1)
        ok (cont (iter1, p2, good1))
      else ok (cont (iter1, p1, good))

/-- [moulin_majority_full::packed::prepare::good_coins]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.good_coins_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (p1 : program.Program) (k : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i9 : Std.Usize)
  (i10 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i11 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i12 : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (tied : Slice Std.Usize) (attempts : Std.Usize)
  (good : alloc.vec.Vec (Std.Usize × program.Wires)) (g : Std.Usize)
  (firsts : alloc.vec.Vec (Option Std.Usize)) :
  Result (program.Program × (alloc.vec.Vec (Std.Usize × program.Wires)))
  := do
  loop
    (fun (iter1, p2, good1) => packed.prepare.good_coins_loop0_loop0.body p k i
      i1 i2 i3 i4 i5 i6 i7 i8 s s1 s2 i9 i10 v v1 i11 v2 i12 v3 s3 s4 w v4 v5
      v6 v7 b tied attempts g firsts iter1 p2 good1)
    (iter, p1, good)

/-- [moulin_majority_full::packed::prepare::good_coins]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.good_coins_loop0.body
  (p : program.Program) (k : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i9 : Std.Usize)
  (i10 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i11 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i12 : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (coins : Slice circuit.Coin) (tied : Slice Std.Usize) (attempts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p1 : program.Program)
  (good : alloc.vec.Vec (Std.Usize × program.Wires))
  (fault : core.result.Result Unit End) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (Std.Usize × program.Wires)) × (core.result.Result Unit
    End)) (program.Program × (alloc.vec.Vec (Std.Usize × program.Wires)) ×
    (core.result.Result Unit End)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p1, good, fault))
  | some g =>
    let c ← Slice.index_usize coins g
    let i13 ← circuit.Coin.revealed_at c
    let s5 ←
      packed.program.Packed.clear_at
        {
          wide := p,
          summed := p1,
          layout :=
            {
              k,
              attempts := i,
              width := i1,
              mixing := i2,
              tied := i3,
              cx := i4,
              covers := i5,
              plain := i6,
              kept := i7,
              signs := i8
            },
          covers := s,
          kept_q := s1,
          kept := s2,
          zeros := i9,
          ties := i10,
          served := v,
          named := v1,
          next := i11,
          in_transit := v2,
          places := i12,
          reveals := v3,
          given := s3,
          given_kept := s4,
          delta := w,
          clear := v4,
          outs := v5,
          reads := v6,
          outputs := v7,
          closed := b
        } i13
    let (firsts, found) ← packed.prepare.slot_firsts s5 k
    let b1 ← core.result.Result.is_err found
    let fault1 ← if b1
                 then ok found
                 else ok fault
    let (p2, good1) ←
      packed.prepare.good_coins_loop0_loop0 { start := 0#usize, «end» := k } p
        p1 k i i1 i2 i3 i4 i5 i6 i7 i8 s s1 s2 i9 i10 v v1 i11 v2 i12 v3 s3 s4
        w v4 v5 v6 v7 b tied attempts good g firsts
    ok (cont (iter1, p2, good1, fault1))

/-- [moulin_majority_full::packed::prepare::good_coins]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.good_coins_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (p1 : program.Program) (k : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i9 : Std.Usize)
  (i10 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i11 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i12 : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (coins : Slice circuit.Coin) (tied : Slice Std.Usize) (attempts : Std.Usize)
  (good : alloc.vec.Vec (Std.Usize × program.Wires))
  (fault : core.result.Result Unit End) :
  Result (program.Program × (alloc.vec.Vec (Std.Usize × program.Wires)) ×
    (core.result.Result Unit End))
  := do
  loop
    (fun (iter1, p2, good1, fault1) => packed.prepare.good_coins_loop0.body p k
      i i1 i2 i3 i4 i5 i6 i7 i8 s s1 s2 i9 i10 v v1 i11 v2 i12 v3 s3 s4 w v4 v5
      v6 v7 b coins tied attempts iter1 p2 good1 fault1)
    (iter, p1, good, fault)

/-- [moulin_majority_full::packed::prepare::good_coins]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.good_coins
  (packed1 : packed.program.Packed) (coins : Slice circuit.Coin)
  (tied : Slice Std.Usize) (attempts : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Std.Usize × program.Wires)) End)
    × packed.program.Packed)
  := do
  let i := Slice.len coins
  let (p, good, fault) ←
    packed.prepare.good_coins_loop0 { start := 0#usize, «end» := i }
      packed1.wide packed1.summed packed1.layout.k packed1.layout.attempts
      packed1.layout.width packed1.layout.mixing packed1.layout.tied
      packed1.layout.cx packed1.layout.covers packed1.layout.plain
      packed1.layout.kept packed1.layout.signs packed1.covers packed1.kept_q
      packed1.kept packed1.zeros packed1.ties packed1.served packed1.named
      packed1.next packed1.in_transit packed1.places packed1.reveals
      packed1.given packed1.given_kept packed1.delta packed1.clear packed1.outs
      packed1.reads packed1.outputs packed1.closed coins tied attempts
      (alloc.vec.Vec.new (Std.Usize × program.Wires)) (core.result.Result.Ok
      ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch fault
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok good, { packed1 with summed := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Std.Usize × program.Wires)) (core.convert.FromSame End)
        residual
    ok (r, { packed1 with summed := p })

/-- [moulin_majority_full::packed::prepare::level]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.level_loop0.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (coins : Slice circuit.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (Slice circuit.Coin)) (program.Program × (Slice circuit.Coin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, coins))
  | some g =>
    let (c, index_mut_back) ← Slice.index_mut_usize coins g
    let (c1, program2) ← circuit.Coin.level c program1 r
    let s := index_mut_back c1
    ok (cont (iter1, program2, s))

/-- [moulin_majority_full::packed::prepare::level]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.level_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (coins : Slice circuit.Coin) (r : Std.Usize) :
  Result (program.Program × (Slice circuit.Coin))
  := do
  loop
    (fun (iter1, program2, coins1) => packed.prepare.level_loop0.body r iter1
      program2 coins1)
    (iter, program1, coins)

/-- [moulin_majority_full::packed::prepare::level]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.level_loop1.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (coins : Slice circuit.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (Slice circuit.Coin)) (program.Program × (Slice circuit.Coin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, coins))
  | some g =>
    let (c, index_mut_back) ← Slice.index_mut_usize coins g
    let (c1, program2) ← circuit.Coin.joins c program1 r
    let s := index_mut_back c1
    ok (cont (iter1, program2, s))

/-- [moulin_majority_full::packed::prepare::level]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.level_loop1
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (coins : Slice circuit.Coin) (r : Std.Usize) :
  Result (program.Program × (Slice circuit.Coin))
  := do
  loop
    (fun (iter1, program2, coins1) => packed.prepare.level_loop1.body r iter1
      program2 coins1)
    (iter, program1, coins)

/-- [moulin_majority_full::packed::prepare::level]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.level
  (program1 : program.Program) (coins : Slice circuit.Coin) (r : Std.Usize) :
  Result (program.Program × (Slice circuit.Coin))
  := do
  let i := Slice.len coins
  let (program2, coins1) ←
    packed.prepare.level_loop0 { start := 0#usize, «end» := i } program1 coins
      r
  if r < 3#usize
  then
    let i1 := Slice.len coins1
    packed.prepare.level_loop1 { start := 0#usize, «end» := i1 } program2
      coins1 r
  else ok (program2, coins1)

/-- [moulin_majority_full::packed::prepare::given_points]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.given_points
  (shape : packed.shape.Shape) (place : Std.Usize)
  (reveals : Slice packed.reveal.Reveal) (k : Std.Usize)
  («private» : Slice Std.U8) (to_s : secret.Secret (alloc.vec.Vec field.Fp))
  (to_w : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
    (alloc.vec.Vec field.Fp)))
  := do
  let (sides, _) ← packed.reveal.counts reveals k
  let parties ← packed.shape.Shape.impl.parties shape
  let s ← packed.shape.Shape.impl.parties shape
  let party ← Slice.index_usize s place
  let i ← Array.index_usize sides 0#usize
  let i1 ← Array.index_usize sides 1#usize
  let a ← packed.given.given_form shape party (Array.make 2#usize [ i, i1 ])
  let wide ← Array.index_usize a 0#usize
  let kept ← Array.index_usize a 1#usize
  let v ← wire.Vector.values wide
  let first ← wire.Vector.len v
  let i2 := Slice.len «private»
  let v1 ← wire.Vector.values kept
  let i3 ← wire.Vector.len v1
  let i4 ← first + i3
  massert (i2 = i4)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) «private» { «end» := first }
  let v2 ← wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar s1
  let on_s ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) «private»
      { start := first }
  let v3 ← wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar s2
  let on_w ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
  let i5 ← Array.index_usize sides 0#usize
  let i6 ← packed.shape.Shape.impl.f shape
  let i7 ← Array.index_usize sides 0#usize
  let v4 ← packed.given.given_at parties i6 party i7
  let s3 := alloc.vec.Vec.deref v4
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) on_s
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp)
      v5 { «end» := wide }
  let v6 ←
    packed.layout.filled field.Fp.Insts.Moulin_majority_fullFieldScalar i5 s3
      s4
  let to_s1 ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v6
  let b ← packed.shape.Shape.keeps shape place
  if b
  then
    let i8 ← Array.index_usize sides 1#usize
    let s5 ← packed.shape.Shape.signers shape
    let i9 ← packed.shape.Shape.impl.f shape
    let i10 ← Array.index_usize sides 1#usize
    let v7 ← packed.given.given_at s5 i9 party i10
    let s6 := alloc.vec.Vec.deref v7
    let v8 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) on_w
    let s7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        field.Fp) v8 { «end» := kept }
    let v9 ←
      packed.layout.filled field.Fp.Insts.Moulin_majority_fullFieldScalar i8 s6
        s7
    let to_w1 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) v9
    ok (to_s1, to_w1)
  else ok (to_s1, to_w)

/-- [moulin_majority_full::packed::prepare::give_field]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.give_field_loop.body
  (shape : packed.shape.Shape) (sides : Array Std.Usize 3#usize)
  (revealed : Std.Usize) (parties : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (sent : alloc.vec.Vec (alloc.vec.Vec wire.Vector))
  («private» : alloc.vec.Vec (alloc.vec.Vec wire.Vector)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec wire.Vector)) × (alloc.vec.Vec (alloc.vec.Vec wire.Vector)))
    ((alloc.vec.Vec (alloc.vec.Vec wire.Vector)) × (alloc.vec.Vec
    (alloc.vec.Vec wire.Vector))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sent, «private»))
  | some i =>
    let entry := alloc.vec.Vec.with_capacity wire.Vector 1#usize
    let v ← wire.Vector.values revealed
    let entry1 ← alloc.vec.Vec.push entry v
    let sent1 ← alloc.vec.Vec.push sent entry1
    let i1 ← Slice.index_usize parties i
    let i2 ← Array.index_usize sides 0#usize
    let i3 ← Array.index_usize sides 1#usize
    let a ← packed.given.given_form shape i1 (Array.make 2#usize [ i2, i3 ])
    let wide ← Array.index_usize a 0#usize
    let kept ← Array.index_usize a 1#usize
    let part := alloc.vec.Vec.with_capacity wire.Vector 2#usize
    let v1 ← wire.Vector.values wide
    let part1 ← alloc.vec.Vec.push part v1
    let v2 ← wire.Vector.values kept
    let part2 ← alloc.vec.Vec.push part1 v2
    let private1 ← alloc.vec.Vec.push «private» part2
    ok (cont (iter1, sent1, private1))

/-- [moulin_majority_full::packed::prepare::give_field]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.give_field_loop
  (iter : core.ops.range.Range Std.Usize) (shape : packed.shape.Shape)
  (sides : Array Std.Usize 3#usize) (revealed : Std.Usize)
  (parties : Slice Std.U8) (sent : alloc.vec.Vec (alloc.vec.Vec wire.Vector))
  («private» : alloc.vec.Vec (alloc.vec.Vec wire.Vector)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec wire.Vector)) × (alloc.vec.Vec
    (alloc.vec.Vec wire.Vector)))
  := do
  loop
    (fun (iter1, sent1, private1) => packed.prepare.give_field_loop.body shape
      sides revealed parties iter1 sent1 private1)
    (iter, sent, «private»)

/-- [moulin_majority_full::packed::prepare::give_field]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.give_field
  (shape : packed.shape.Shape) (reveals : Slice packed.reveal.Reveal)
  (k : Std.Usize) (gives : Option (alloc.sync.Arc packed.given.Gives)) :
  Result wire.Field
  := do
  let (sides, revealed) ← packed.reveal.counts reveals k
  let parties ← packed.shape.Shape.impl.parties shape
  let i := Slice.len parties
  let sent := alloc.vec.Vec.with_capacity (alloc.vec.Vec wire.Vector) i
  let i1 := Slice.len parties
  let «private» := alloc.vec.Vec.with_capacity (alloc.vec.Vec wire.Vector) i1
  let i2 := Slice.len parties
  let (sent1, private1) ←
    packed.prepare.give_field_loop { start := 0#usize, «end» := i2 } shape
      sides revealed parties sent «private»
  let common := alloc.vec.Vec.with_capacity wire.Vector 1#usize
  let i3 ← Array.index_usize sides 2#usize
  let v ← wire.Vector.values i3
  let common1 ← alloc.vec.Vec.push common v
  let p ← packed.routes.Packing.Insts.CoreDefaultDefault.default
  let v1 ←
    alloc.slice.Slice.to_vec packed.reveal.Reveal.Insts.CoreCloneClone reveals
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      (alloc.sync.Arc.Insts.CoreCloneClone packed.given.Gives
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone) gives
  wire.Field.give
    {
      p
        with
        sent := sent1,
        «private» := private1,
        common := common1,
        k,
        reveals := v1,
        gives := o
    }

/-- [moulin_majority_full::packed::prepare::exchange_packed]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.exchange_packed_loop0.body
  (held : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (reads : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reads)
  | some i =>
    let v ← Slice.index_usize held i
    let s := alloc.vec.Vec.deref v
    let v1 ← wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
    let reads1 ← alloc.vec.Vec.push reads v1
    ok (cont (iter1, reads1))

/-- [moulin_majority_full::packed::prepare::exchange_packed]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.exchange_packed_loop0
  (iter : core.ops.range.Range Std.Usize) (held : Slice (alloc.vec.Vec Std.U8))
  (reads : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, reads1) => packed.prepare.exchange_packed_loop0.body held
      iter1 reads1)
    (iter, reads)

/-- [moulin_majority_full::packed::prepare::exchange_packed]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.exchange_packed_loop1.body
  (held : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (reads : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reads)
  | some i =>
    let v ← Slice.index_usize held i
    let s := alloc.vec.Vec.deref v
    let v1 ← wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar s
    let reads1 ← alloc.vec.Vec.push reads v1
    ok (cont (iter1, reads1))

/-- [moulin_majority_full::packed::prepare::exchange_packed]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.exchange_packed_loop1
  (iter : core.ops.range.Range Std.Usize) (held : Slice (alloc.vec.Vec Std.U8))
  (reads : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, reads1) => packed.prepare.exchange_packed_loop1.body held
      iter1 reads1)
    (iter, reads)

/-- [moulin_majority_full::packed::prepare::exchange_packed]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.exchange_packed
  {P : Type} (prepRunningInst : prep.Running P) (role : P)
  (packed1 : packed.program.Packed) (ground : packed.prepare.Ground)
  (gives : Bool) (fields : alloc.vec.Vec wire.Field)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (summed : Bool) :
  Result ((core.result.Result (link.received.Received × Std.Usize) End) × P ×
    packed.program.Packed)
  := do
  let ((reveals, entry), packed2) ← packed.program.Packed.schedule packed1
  let _ ←
    if gives
    then ok true
    else
      do
      let s := alloc.vec.Vec.deref reveals
      let (sides, _) ← packed.reveal.counts s packed2.layout.k
      let i ← Array.index_usize sides 0#usize
      massert (i = 0#usize)
      let i1 ← Array.index_usize sides 1#usize
      massert (i1 = 0#usize)
      ok false
  let i := alloc.vec.Vec.len fields
  let i1 ← i + 2#usize
  let all_fields := alloc.vec.Vec.with_capacity wire.Field i1
  let i2 := alloc.vec.Vec.len data
  let i3 ← i2 + 2#usize
  let all_data := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i3
  let (all_fields1, all_data1) ←
    if summed
    then
      do
      let i4 ← program.Program.waiting packed2.summed
      let f ← wire.Field.revealed i4
      let all_fields2 ← alloc.vec.Vec.push all_fields f
      let v ← prepRunningInst.revealed role packed2.summed
      let all_data2 ← alloc.vec.Vec.push all_data v
      ok (all_fields2, all_data2)
    else ok (all_fields, all_data)
  let «at» := alloc.vec.Vec.len all_fields1
  let s := alloc.vec.Vec.deref reveals
  let f ←
    packed.prepare.give_field ground.shape s packed2.layout.k ground.tables
  let all_fields2 ← alloc.vec.Vec.push all_fields1 f
  let o ← prepRunningInst.link role
  let b := core.option.Option.is_some o
  if b
  then
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) entry
    let s1 := alloc.vec.Vec.deref v
    let v1 ←
      wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s1
    let all_data2 ← alloc.vec.Vec.push all_data1 v1
    core.mem.drop entry
    let s2 := alloc.vec.Vec.deref fields
    let all_fields3 ←
      alloc.vec.Vec.extend_from_slice wire.Field.Insts.CoreCloneClone
        all_fields2 s2
    let all_data3 ← prep.append all_data2 data
    let (r, role1) ← prepRunningInst.carry role all_fields3 all_data3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let p ←
        if summed
        then
          do
          let v2 ←
            link.received.Received.values
              field.Fp.Insts.Moulin_majority_fullFieldScalar val 0#usize
          let s3 := alloc.vec.Vec.deref v2
          program.Program.receive packed2.summed s3
        else ok packed2.summed
      let to_s ←
        secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes)
      let to_w ←
        secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes)
      let o1 ← prepRunningInst.link role1
      let (to_s1, to_w1) ←
        match o1 with
        | none => ok (to_s, to_w)
        | some link1 =>
          do
          let s3 := alloc.vec.Vec.deref reveals
          let s4 ← link.received.Received.private val «at»
          packed.prepare.given_points ground.shape link1.place s3
            packed2.layout.k s4 to_s to_w
      let held ← link.received.Received.impl.held val «at»
      let i4 := Slice.len held
      let reads := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i4
      let i5 := Slice.len held
      let reads1 ←
        packed.prepare.exchange_packed_loop0 { start := 0#usize, «end» := i5 }
          held reads
      let v2 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) to_s1
      let s3 := alloc.vec.Vec.deref v2
      let v3 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) to_w1
      let s4 := alloc.vec.Vec.deref v3
      let v4 ←
        link.received.Received.values
          field.Fp.Insts.Moulin_majority_fullFieldScalar val «at»
      let s5 := alloc.vec.Vec.deref v4
      let s6 := alloc.vec.Vec.deref reads1
      let packed3 ←
        packed.program.Packed.receive { packed2 with summed := p } s3 s4 s5 s6
      let i6 ← «at» + 1#usize
      ok (core.result.Result.Ok (val, i6), role1, packed3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (link.received.Received × Std.Usize) (core.convert.FromSame End)
          residual
      ok (r1, role1, packed2)
  else
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 ground.own
    let all_data2 ← alloc.vec.Vec.push all_data1 v
    core.mem.drop entry
    let s1 := alloc.vec.Vec.deref fields
    let all_fields3 ←
      alloc.vec.Vec.extend_from_slice wire.Field.Insts.CoreCloneClone
        all_fields2 s1
    let all_data3 ← prep.append all_data2 data
    let (r, role1) ← prepRunningInst.carry role all_fields3 all_data3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let p ←
        if summed
        then
          do
          let v1 ←
            link.received.Received.values
              field.Fp.Insts.Moulin_majority_fullFieldScalar val 0#usize
          let s2 := alloc.vec.Vec.deref v1
          program.Program.receive packed2.summed s2
        else ok packed2.summed
      let to_s ←
        secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes)
      let to_w ←
        secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes)
      let o1 ← prepRunningInst.link role1
      let (to_s1, to_w1) ←
        match o1 with
        | none => ok (to_s, to_w)
        | some link1 =>
          do
          let s2 := alloc.vec.Vec.deref reveals
          let s3 ← link.received.Received.private val «at»
          packed.prepare.given_points ground.shape link1.place s2
            packed2.layout.k s3 to_s to_w
      let held ← link.received.Received.impl.held val «at»
      let i4 := Slice.len held
      let reads := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i4
      let i5 := Slice.len held
      let reads1 ←
        packed.prepare.exchange_packed_loop1 { start := 0#usize, «end» := i5 }
          held reads
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) to_s1
      let s2 := alloc.vec.Vec.deref v1
      let v2 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) to_w1
      let s3 := alloc.vec.Vec.deref v2
      let v3 ←
        link.received.Received.values
          field.Fp.Insts.Moulin_majority_fullFieldScalar val «at»
      let s4 := alloc.vec.Vec.deref v3
      let s5 := alloc.vec.Vec.deref reads1
      let packed3 ←
        packed.program.Packed.receive { packed2 with summed := p } s2 s3 s4 s5
      let i6 ← «at» + 1#usize
      ok (core.result.Result.Ok (val, i6), role1, packed3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (link.received.Received × Std.Usize) (core.convert.FromSame End)
          residual
      ok (r1, role1, packed2)

/-- [moulin_majority_full::packed::prepare::coin_rounds]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.coin_rounds_loop0.body
  {P : Type} (batchPreparingInst : batch.Preparing P) (role : P)
  (flow : packed.prepare.Flow) (coins : Slice circuit.Coin) (r : Std.Usize)
  (exchanged : core.result.Result Unit End) :
  Result (ControlFlow (P × packed.prepare.Flow × (Slice circuit.Coin) ×
    Std.Usize × (core.result.Result Unit End)) (P × packed.prepare.Flow ×
    (Slice circuit.Coin) × (core.result.Result Unit End)))
  := do
  if r < 6#usize
  then
    let b ← core.result.Result.is_ok exchanged
    if b
    then
      let (p, coins1) ← packed.prepare.level flow.packed.wide coins r
      let (r1, role1, p1) ←
        packed.prepare.exchange_packed
          batchPreparingInst.openOpenerInst.prepRunningInst role
          { flow.packed with wide := p } flow.ground true (alloc.vec.Vec.new
          wire.Field) (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) false
      let exchanged1 ←
        match r1 with
        | core.result.Result.Ok _ => ok (core.result.Result.Ok ())
        | core.result.Result.Err «end» => ok (core.result.Result.Err «end»)
      let r2 ← r + 1#usize
      ok (cont (role1, { flow with packed := p1 }, coins1, r2, exchanged1))
    else ok (done (role, flow, coins, exchanged))
  else ok (done (role, flow, coins, exchanged))

/-- [moulin_majority_full::packed::prepare::coin_rounds]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.coin_rounds_loop0
  {P : Type} (batchPreparingInst : batch.Preparing P) (role : P)
  (flow : packed.prepare.Flow) (coins : Slice circuit.Coin) (r : Std.Usize)
  (exchanged : core.result.Result Unit End) :
  Result (P × packed.prepare.Flow × (Slice circuit.Coin) × (core.result.Result
    Unit End))
  := do
  loop
    (fun (role1, flow1, coins1, r1, exchanged1) =>
      packed.prepare.coin_rounds_loop0.body batchPreparingInst role1 flow1
      coins1 r1 exchanged1)
    (role, flow, coins, r, exchanged)

/-- [moulin_majority_full::packed::prepare::coin_rounds]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.coin_rounds_loop1.body
  (iter : core.ops.range.Range Std.Usize) (flow : packed.prepare.Flow)
  (coins : Slice circuit.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.prepare.Flow ×
    (Slice circuit.Coin)) (packed.prepare.Flow × (Slice circuit.Coin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (flow, coins))
  | some g =>
    let (c, index_mut_back) ← Slice.index_mut_usize coins g
    let (c1, p) ← circuit.Coin.impl.bounds c flow.packed.wide
    let s := index_mut_back c1
    ok (cont (iter1, { flow with packed := { flow.packed with wide := p } },
      s))

/-- [moulin_majority_full::packed::prepare::coin_rounds]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.coin_rounds_loop1
  (iter : core.ops.range.Range Std.Usize) (flow : packed.prepare.Flow)
  (coins : Slice circuit.Coin) :
  Result (packed.prepare.Flow × (Slice circuit.Coin))
  := do
  loop
    (fun (iter1, flow1, coins1) => packed.prepare.coin_rounds_loop1.body iter1
      flow1 coins1)
    (iter, flow, coins)

/-- [moulin_majority_full::packed::prepare::coin_rounds]: loop body 3:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.coin_rounds_loop2_loop0.body
  (coins : Slice circuit.Coin) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (flow : packed.prepare.Flow)
  (tied : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.prepare.Flow ×
    (alloc.vec.Vec Std.Usize)) (packed.prepare.Flow × (alloc.vec.Vec
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (flow, tied))
  | some candidate =>
    let c ← Slice.index_usize coins g
    let (gn_gr, p) ← circuit.Coin.gn_gr c flow.packed.wide candidate
    let c1 ← Slice.index_usize coins g
    let (hot, p1) ← circuit.Coin.hot c1 p candidate
    let w ← program.Wires.run gn_gr 1#usize
    let s ← lift (Array.to_slice (Array.make 2#usize [ w, hot ]))
    let (both, p2) ← program.Program.concat p1 s
    let (i, p3) ←
      packed.program.Packed.tie { flow.packed with wide := p2 } both
    let tied1 ← alloc.vec.Vec.push tied i
    ok (cont (iter1, { flow with packed := p3 }, tied1))

/-- [moulin_majority_full::packed::prepare::coin_rounds]: loop 3:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.coin_rounds_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (flow : packed.prepare.Flow)
  (coins : Slice circuit.Coin) (tied : alloc.vec.Vec Std.Usize) (g : Std.Usize)
  :
  Result (packed.prepare.Flow × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, flow1, tied1) => packed.prepare.coin_rounds_loop2_loop0.body
      coins g iter1 flow1 tied1)
    (iter, flow, tied)

/-- [moulin_majority_full::packed::prepare::coin_rounds]: loop body 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.coin_rounds_loop2.body
  (coins : Slice circuit.Coin) (iter : core.ops.range.Range Std.Usize)
  (flow : packed.prepare.Flow) (tied : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.prepare.Flow ×
    (alloc.vec.Vec Std.Usize)) (packed.prepare.Flow × (alloc.vec.Vec
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (flow, tied))
  | some g =>
    let (flow1, tied1) ←
      packed.prepare.coin_rounds_loop2_loop0
        { start := 0#usize, «end» := dist.CANDIDATES } flow coins tied g
    ok (cont (iter1, flow1, tied1))

/-- [moulin_majority_full::packed::prepare::coin_rounds]: loop 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.coin_rounds_loop2
  (iter : core.ops.range.Range Std.Usize) (flow : packed.prepare.Flow)
  (coins : Slice circuit.Coin) (tied : alloc.vec.Vec Std.Usize) :
  Result (packed.prepare.Flow × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, flow1, tied1) => packed.prepare.coin_rounds_loop2.body coins
      iter1 flow1 tied1)
    (iter, flow, tied)

/-- [moulin_majority_full::packed::prepare::coin_rounds]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.coin_rounds
  {P : Type} (batchPreparingInst : batch.Preparing P) (role : P)
  (flow : packed.prepare.Flow) (coins : Slice circuit.Coin) :
  Result ((core.result.Result (alloc.vec.Vec (Std.Usize × program.Wires)) End)
    × P × packed.prepare.Flow × (Slice circuit.Coin))
  := do
  let (role1, flow1, coins1, exchanged) ←
    packed.prepare.coin_rounds_loop0 batchPreparingInst role flow coins 3#usize
      (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch exchanged
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len coins1
    let i1 ← dist.CANDIDATES * i
    let tied := alloc.vec.Vec.with_capacity Std.Usize i1
    let i2 := Slice.len coins1
    let (flow2, coins2) ←
      packed.prepare.coin_rounds_loop1 { start := 0#usize, «end» := i2 } flow1
        coins1
    let i3 := Slice.len coins2
    let (flow3, tied1) ←
      packed.prepare.coin_rounds_loop2 { start := 0#usize, «end» := i3 } flow2
        coins2 tied
    let data ←
      alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        (alloc.vec.Vec.new Std.U8)
    let v ← rounds.empty wire.Name.Held
    let (r, role2, p) ←
      packed.prepare.exchange_packed
        batchPreparingInst.openOpenerInst.prepRunningInst role1 flow3.packed
        flow3.ground false v data false
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := alloc.vec.Vec.deref tied1
      let (r1, p1) ← packed.prepare.good_coins p coins2 s flow3.attempts
      ok (r1, role2, { flow3 with packed := p1 }, coins2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.Usize × program.Wires)) (core.convert.FromSame
          End) residual
      ok (r1, role2, { flow3 with packed := p }, coins2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Std.Usize × program.Wires)) (core.convert.FromSame End)
        residual
    ok (r, role1, flow1, coins1)

/-- [moulin_majority_full::packed::prepare::attempt_round]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.attempt_round_loop0_loop0.body
  (p : program.Program) (slots : program.Wires) (q : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (mirrored : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mirrored)
  | some b =>
    let i ← ntt.N * b
    let i1 ← i + ntt.N
    let i2 ← i1 - 1#usize
    let i3 ← i2 - q
    let w ← program.Program.at p slots i3
    let mirrored1 ← alloc.vec.Vec.push mirrored w
    ok (cont (iter1, mirrored1))

/-- [moulin_majority_full::packed::prepare::attempt_round]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.attempt_round_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (slots : program.Wires) (mirrored : alloc.vec.Vec program.Wire)
  (q : Std.Usize) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, mirrored1) => packed.prepare.attempt_round_loop0_loop0.body p
      slots q iter1 mirrored1)
    (iter, mirrored)

/-- [moulin_majority_full::packed::prepare::attempt_round]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.attempt_round_loop0.body
  (p : program.Program) (slots : program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (mirrored : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mirrored)
  | some q =>
    let mirrored1 ←
      packed.prepare.attempt_round_loop0_loop0
        { start := 0#usize, «end» := params.POLYNOMIALS } p slots mirrored q
    ok (cont (iter1, mirrored1))

/-- [moulin_majority_full::packed::prepare::attempt_round]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.attempt_round_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (slots : program.Wires) (mirrored : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, mirrored1) => packed.prepare.attempt_round_loop0.body p slots
      iter1 mirrored1)
    (iter, mirrored)

/-- [moulin_majority_full::packed::prepare::attempt_round]: loop body 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.attempt_round_loop1.body
  (params1 : params.Params) (made : Slice packed.prepare.Made)
  (mirrored : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (p : program.Program) (u : alloc.vec.Vec program.Masked) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Masked)) (program.Program × (alloc.vec.Vec
    program.Masked)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, u))
  | some i =>
    let i1 ← dist.ATTEMPTS
    let i2 ← i % i1
    let «at» ← dist.COORDINATES * i2
    let i3 ← dist.ATTEMPTS
    let i4 ← i / i3
    let m ← Slice.index_usize made i4
    let i5 ← «at» + dist.COORDINATES
    let w ← program.Wires.slice m.nx { start := «at», «end» := i5 }
    let (m1, p1) ← batch.cross p params1 w mirrored
    let u1 ← alloc.vec.Vec.push u m1
    ok (cont (iter1, p1, u1))

/-- [moulin_majority_full::packed::prepare::attempt_round]: loop 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.attempt_round_loop1
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (params1 : params.Params) (made : Slice packed.prepare.Made)
  (mirrored : program.Wires) (u : alloc.vec.Vec program.Masked) :
  Result (program.Program × (alloc.vec.Vec program.Masked))
  := do
  loop
    (fun (iter1, p1, u1) => packed.prepare.attempt_round_loop1.body params1
      made mirrored iter1 p1 u1)
    (iter, p, u)

/-- [moulin_majority_full::packed::prepare::attempt_round]: loop body 3:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.attempt_round_loop2.body
  (v : alloc.vec.Vec field.Fq) (params1 : params.Params) (drawn : audit.Drawn)
  (made : Slice packed.prepare.Made) (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some i =>
    let i1 ← dist.ATTEMPTS
    let i2 ← i / i1
    let m ← Slice.index_usize made i2
    let i3 ← dist.ATTEMPTS
    let i4 ← i % i3
    let i5 ← dist.COORDINATES * i4
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        field.Fp) m.revealed { start := i5 }
    let revealed ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp) s
        { «end» := dist.COORDINATES }
    let v1 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 dist.COORDINATES
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← audit.rounded params1 revealed s1
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v2
    let yi ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s3
    let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut yi)
    let s5 := alloc.vec.Vec.deref v
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        drawn.live i
    let s6 ← packed.prepare.candidate field.Fq.Insts.CoreMarkerCopy s5 i6
    let s7 ← signing.add_into s4 s6
    let yi1 := deref_mut_back s7
    let s8 := alloc.vec.Vec.deref yi1
    let y1 ← alloc.vec.Vec.extend_from_slice field.Fq.Insts.CoreCloneClone y s8
    ok (cont (iter1, y1))

/-- [moulin_majority_full::packed::prepare::attempt_round]: loop 3:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.attempt_round_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fq)
  (params1 : params.Params) (drawn : audit.Drawn)
  (made : Slice packed.prepare.Made) (y : alloc.vec.Vec field.Fq) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, y1) => packed.prepare.attempt_round_loop2.body v params1 drawn
      made iter1 y1)
    (iter, y)

/-- [moulin_majority_full::packed::prepare::attempt_round]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.attempt_round
  {P : Type} {I : Type} (batchPreparingInst : batch.Preparing P) (ImagesInst :
  packed.prepare.Images I) (role : P) (flow : packed.prepare.Flow)
  (params1 : params.Params) (key1 : Option I) (drawn : audit.Drawn)
  (made : Slice packed.prepare.Made) (coins : Slice circuit.Coin) :
  Result ((core.result.Result ((alloc.vec.Vec program.Masked) × (alloc.vec.Vec
    field.Fq)) End) × P × packed.prepare.Flow × (Slice circuit.Coin))
  := do
  let (slots, p) ←
    program.Program.map flow.packed.summed flow.m program.Mapping.Slots
  let i ← ntt.N * params.POLYNOMIALS
  let mirrored := alloc.vec.Vec.with_capacity program.Wire i
  let mirrored1 ←
    packed.prepare.attempt_round_loop0 { start := 0#usize, «end» := ntt.N } p
      slots mirrored
  let s := alloc.vec.Vec.deref mirrored1
  let (mirrored2, p1) ← program.Program.list p s
  let u := alloc.vec.Vec.with_capacity program.Masked flow.attempts
  let (p2, u1) ←
    packed.prepare.attempt_round_loop1
      { start := 0#usize, «end» := flow.attempts } p1 params1 made mirrored2 u
  let (p3, coins1) ← packed.prepare.level flow.packed.wide coins 2#usize
  let b := core.option.Option.is_some key1
  if b
  then
    let y ←
      packed.prepare.attempt_round_loop2
        { start := 0#usize, «end» := flow.attempts } flow.dy params1 drawn made
        (alloc.vec.Vec.new field.Fq)
    let word ←
      match key1 with
      | none => ok (alloc.vec.Vec.new Std.U8)
      | some key2 =>
        do
        let s1 := alloc.vec.Vec.deref y
        let v ← ImagesInst.images key2 s1
        let s2 := alloc.vec.Vec.deref v
        wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s2
    let data ←
      alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) word
    let fields := alloc.vec.Vec.with_capacity wire.Field 1#usize
    let i1 ← fips.LEN_K
    let i2 ← i1 * flow.attempts
    let v ← wire.Vector.values_q i2
    let f ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v ])
    let fields1 ← alloc.vec.Vec.push fields f
    let (r, role1, p4) ←
      packed.prepare.exchange_packed
        batchPreparingInst.openOpenerInst.prepRunningInst role
        { flow.packed with wide := p3, summed := p2 } flow.ground true fields1
        data true
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (received, first) := val
      let v1 ←
        link.received.Received.values
          field.Fq.Insts.Moulin_majority_fullFieldScalar received first
      ok (core.result.Result.Ok (u1, v1), role1, { flow with packed := p4 },
        coins1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec program.Masked) × (alloc.vec.Vec field.Fq))
          (core.convert.FromSame End) residual
      ok (r1, role1, { flow with packed := p4 }, coins1)
  else
    let word ←
      match key1 with
      | none => ok (alloc.vec.Vec.new Std.U8)
      | some key2 =>
        do
        let s1 := alloc.vec.Vec.deref (alloc.vec.Vec.new field.Fq)
        let v ← ImagesInst.images key2 s1
        let s2 := alloc.vec.Vec.deref v
        wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s2
    let data ←
      alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) word
    let fields := alloc.vec.Vec.with_capacity wire.Field 1#usize
    let i1 ← fips.LEN_K
    let i2 ← i1 * flow.attempts
    let v ← wire.Vector.values_q i2
    let f ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v ])
    let fields1 ← alloc.vec.Vec.push fields f
    let (r, role1, p4) ←
      packed.prepare.exchange_packed
        batchPreparingInst.openOpenerInst.prepRunningInst role
        { flow.packed with wide := p3, summed := p2 } flow.ground true fields1
        data true
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (received, first) := val
      let v1 ←
        link.received.Received.values
          field.Fq.Insts.Moulin_majority_fullFieldScalar received first
      ok (core.result.Result.Ok (u1, v1), role1, { flow with packed := p4 },
        coins1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec program.Masked) × (alloc.vec.Vec field.Fq))
          (core.convert.FromSame End) residual
      ok (r1, role1, { flow with packed := p4 }, coins1)

/-- [moulin_majority_full::packed::prepare::{moulin_majority_full::packed::prepare::Flow}::sizes]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.Flow.sizes
  (self : packed.prepare.Flow) :
  Result (Std.Usize × Std.Usize × Std.Usize)
  := do
  let i ← core.num.Usize.div_ceil ntt.N self.packed.layout.k
  let i1 ← audit.candidates task.Kind.Packed self.attempts
  ok (self.packed.layout.k, i, i1)

/-- [moulin_majority_full::packed::prepare::halves]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.halves_loop.body
  (weights : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize weights i
    let f ← field.Fp.from_i64 i1
    let f1 ← program.HALF
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::prepare::halves]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.halves_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.I64)
  (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => packed.prepare.halves_loop.body weights iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::prepare::halves]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.halves
  (weights : Slice Std.I64) : Result (alloc.vec.Vec field.Fp) := do
  let i := Slice.len weights
  let out := alloc.vec.Vec.with_capacity field.Fp i
  let i1 := Slice.len weights
  packed.prepare.halves_loop { start := 0#usize, «end» := i1 } weights out

/-- [moulin_majority_full::packed::prepare::mixing_places]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.mixing_places_loop.body
  (layout : packed.program.Layout) (c : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some v =>
    let i ← hadamard.PALEY * c
    let i1 ← i * b
    let i2 ← i1 + v
    let i3 ← packed.deal.mixing_at layout.width c i2
    let i4 ← lift (UScalar.cast .U32 i3)
    let at1 ← alloc.vec.Vec.push «at» i4
    ok (cont (iter1, at1))

/-- [moulin_majority_full::packed::prepare::mixing_places]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.mixing_places_loop
  (iter : core.ops.range.Range Std.Usize) (layout : packed.program.Layout)
  (c : Std.Usize) (b : Std.Usize) («at» : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, at1) => packed.prepare.mixing_places_loop.body layout c b
      iter1 at1)
    (iter, «at»)

/-- [moulin_majority_full::packed::prepare::mixing_places]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.mixing_places
  (layout : packed.program.Layout) (c : Std.Usize) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← hadamard.PALEY * c
  let «at» := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← hadamard.PALEY * c
  packed.prepare.mixing_places_loop { start := 0#usize, «end» := i1 } layout c
    b «at»

/-- [moulin_majority_full::packed::prepare::by_value]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.by_value_loop0_loop0.body
  (program1 : program.Program) (x : Slice program.Wires) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (wires : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some i =>
    let w ← Slice.index_usize x i
    let w1 ← program.Program.at program1 w j
    let wires1 ← alloc.vec.Vec.push wires w1
    ok (cont (iter1, wires1))

/-- [moulin_majority_full::packed::prepare::by_value]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.by_value_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (x : Slice program.Wires) (wires : alloc.vec.Vec program.Wire)
  (j : Std.Usize) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, wires1) => packed.prepare.by_value_loop0_loop0.body program1 x
      j iter1 wires1)
    (iter, wires)

/-- [moulin_majority_full::packed::prepare::by_value]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.by_value_loop0.body
  (program1 : program.Program) (x : Slice program.Wires)
  (iter : core.ops.range.Range Std.Usize) (wires : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some j =>
    let i := Slice.len x
    let wires1 ←
      packed.prepare.by_value_loop0_loop0 { start := 0#usize, «end» := i }
        program1 x wires j
    ok (cont (iter1, wires1))

/-- [moulin_majority_full::packed::prepare::by_value]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.by_value_loop0
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (x : Slice program.Wires) (wires : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, wires1) => packed.prepare.by_value_loop0.body program1 x iter1
      wires1)
    (iter, wires)

/-- [moulin_majority_full::packed::prepare::by_value]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.by_value
  (program1 : program.Program) (x : Slice program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let w ← Slice.index_usize x 0#usize
  let len ← program.Wires.impl.len w
  let i := Slice.len x
  let i1 ← len * i
  let wires := alloc.vec.Vec.with_capacity program.Wire i1
  let wires1 ←
    packed.prepare.by_value_loop0 { start := 0#usize, «end» := len } program1 x
      wires
  let s := alloc.vec.Vec.deref wires1
  program.Program.list program1 s

/-- [moulin_majority_full::packed::prepare::scaled]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.scaled_loop.body
  (x : Slice program.Wires) (factors : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (out : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec program.Wires)) ((alloc.vec.Vec program.Wires) ×
    program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, program1))
  | some i =>
    let w ← Slice.index_usize x i
    let f ← Slice.index_usize factors i
    let b ← program.By.number f
    let s ← lift (Array.to_slice (Array.make 1#usize [ (w, b) ]))
    let (w1, program2) ← program.Program.lanes program1 s
    let out1 ← alloc.vec.Vec.push out w1
    ok (cont (iter1, program2, out1))

/-- [moulin_majority_full::packed::prepare::scaled]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.scaled_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (x : Slice program.Wires) (factors : Slice field.Fp)
  (out : alloc.vec.Vec program.Wires) :
  Result ((alloc.vec.Vec program.Wires) × program.Program)
  := do
  loop
    (fun (iter1, program2, out1) => packed.prepare.scaled_loop.body x factors
      iter1 program2 out1)
    (iter, program1, out)

/-- [moulin_majority_full::packed::prepare::scaled]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.scaled
  (program1 : program.Program) (x : Slice program.Wires)
  (factors : Slice field.Fp) :
  Result ((alloc.vec.Vec program.Wires) × program.Program)
  := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity program.Wires i
  let i1 := Slice.len x
  packed.prepare.scaled_loop { start := 0#usize, «end» := i1 } program1 x
    factors out

/-- [moulin_majority_full::packed::prepare::block_mixed]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.block_mixed_loop.body
  (y : Array program.Wires 22#usize) (la_x : alloc.vec.Vec program.Wires)
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec program.Wires)
  (ys : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wires) × (alloc.vec.Vec program.Wires)) ((alloc.vec.Vec
    program.Wires) × (alloc.vec.Vec program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        la_x i
    let xs1 ← alloc.vec.Vec.push xs w
    let w1 ← Array.index_usize y i
    let ys1 ← alloc.vec.Vec.push ys w1
    ok (cont (iter1, xs1, ys1))

/-- [moulin_majority_full::packed::prepare::block_mixed]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.block_mixed_loop
  (iter : core.ops.range.Range Std.Usize) (y : Array program.Wires 22#usize)
  (la_x : alloc.vec.Vec program.Wires) (xs : alloc.vec.Vec program.Wires)
  (ys : alloc.vec.Vec program.Wires) :
  Result ((alloc.vec.Vec program.Wires) × (alloc.vec.Vec program.Wires))
  := do
  loop
    (fun (iter1, xs1, ys1) => packed.prepare.block_mixed_loop.body y la_x iter1
      xs1 ys1)
    (iter, xs, ys)

/-- [moulin_majority_full::packed::prepare::block_mixed]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.block_mixed
  (packed1 : packed.program.Packed) (x : Array program.Wires 22#usize)
  (y : Array program.Wires 22#usize) (sums : Array program.Masked 3#usize)
  (c : Std.Usize) (b : Std.Usize) :
  Result (program.Wires × packed.program.Packed)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice program.Wires)) x
      { «end» := dist.SIGNS }
  let s1 ← lift (Array.to_slice dist.M)
  let v ← packed.prepare.halves s1
  let s2 := alloc.vec.Vec.deref v
  let (la_x, p) ← packed.prepare.scaled packed1.wide s s2
  let i ← dist.SIGNS + 1#usize
  let xs := alloc.vec.Vec.with_capacity program.Wires i
  let i1 ← dist.SIGNS + 1#usize
  let ys := alloc.vec.Vec.with_capacity program.Wires i1
  let (xs1, ys1) ←
    packed.prepare.block_mixed_loop { start := 0#usize, «end» := dist.SIGNS } y
      la_x xs ys
  let m ← Array.index_usize sums 0#usize
  let xs2 ← alloc.vec.Vec.push xs1 m.values
  let m1 ← Array.index_usize sums 1#usize
  let ys2 ← alloc.vec.Vec.push ys1 m1.values
  let s3 := alloc.vec.Vec.deref xs2
  let (xs3, p1) ← packed.prepare.by_value p s3
  let s4 := alloc.vec.Vec.deref ys2
  let (ys3, p2) ← packed.prepare.by_value p1 s4
  let «at» ← packed.prepare.mixing_places packed1.layout c b
  let s5 := alloc.vec.Vec.deref «at»
  packed.program.Packed.mixed { packed1 with wide := p2 }
    (Array.make 2#usize [ xs3, ys3 ]) s5

/-- [moulin_majority_full::packed::prepare::RUNS]
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.packed.prepare.RUNS : Result Std.Usize := do
  let i ← dist.SIGNS + dist.BITS
  i + 1#usize

/-- [moulin_majority_full::packed::prepare::runs]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.runs_loop.body
  (a : program.Wires) (delta : program.Wires) (c : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Array program.Wires 22#usize)
  (y : Array program.Wires 22#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array program.Wires
    22#usize) × (Array program.Wires 22#usize)) ((Array program.Wires 22#usize)
    × (Array program.Wires 22#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some j =>
    let i ← hadamard.PALEY * c
    let i1 ← packed.prepare.RUNS
    let i2 ← i1 * b
    let i3 ← i2 + j
    let «at» ← i * i3
    let i4 ← hadamard.PALEY * c
    let i5 ← «at» + i4
    let w ← program.Wires.slice a { start := «at», «end» := i5 }
    let a1 ← Array.update x j w
    let i6 ← hadamard.PALEY * c
    let i7 ← «at» + i6
    let w1 ← program.Wires.slice delta { start := «at», «end» := i7 }
    let a2 ← Array.update y j w1
    ok (cont (iter1, a1, a2))

/-- [moulin_majority_full::packed::prepare::runs]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.runs_loop
  (iter : core.ops.range.Range Std.Usize) (a : program.Wires)
  (delta : program.Wires) (c : Std.Usize) (b : Std.Usize)
  (x : Array program.Wires 22#usize) (y : Array program.Wires 22#usize) :
  Result ((Array program.Wires 22#usize) × (Array program.Wires 22#usize))
  := do
  loop
    (fun (iter1, x1, y1) => packed.prepare.runs_loop.body a delta c b iter1 x1
      y1)
    (iter, x, y)

/-- [moulin_majority_full::packed::prepare::runs]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.runs
  (a : program.Wires) (delta : program.Wires) (c : Std.Usize) (b : Std.Usize) :
  Result ((Array program.Wires 22#usize) × (Array program.Wires 22#usize))
  := do
  let x := Array.repeat 22#usize a
  let y := Array.repeat 22#usize a
  let i ← packed.prepare.RUNS
  packed.prepare.runs_loop { start := 0#usize, «end» := i } a delta c b x y

/-- [moulin_majority_full::packed::prepare::cx_covers]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.cx_covers_loop0_loop0.body
  (layout : packed.program.Layout) (c : Std.Usize) (live : Slice Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («at» : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (packed.program.Layout × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (layout, «at»))
  | some v =>
    let i1 ← layout.width * layout.mixing
    let i2 ← 11#usize * c
    let i3 ← Slice.index_usize live i
    let i4 ← i2 * i3
    let i5 ← i1 + i4
    let i6 ← i5 + v
    let i7 ← lift (UScalar.cast .U32 i6)
    let at1 ← alloc.vec.Vec.push «at» i7
    ok (cont (iter1, at1))

/-- [moulin_majority_full::packed::prepare::cx_covers]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.cx_covers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (layout : packed.program.Layout)
  (c : Std.Usize) (live : Slice Std.Usize) («at» : alloc.vec.Vec Std.U32)
  (i : Std.Usize) :
  Result (packed.program.Layout × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, at1) => packed.prepare.cx_covers_loop0_loop0.body layout c
      live i iter1 at1)
    (iter, «at»)

/-- [moulin_majority_full::packed::prepare::cx_covers]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.cx_covers_loop0.body
  (c : Std.Usize) (live : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (layout : packed.program.Layout)
  («at» : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.program.Layout
    × (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let i1 ← 11#usize * c
    let (layout1, at1) ←
      packed.prepare.cx_covers_loop0_loop0 { start := 0#usize, «end» := i1 }
        layout c live «at» i
    ok (cont (iter1, layout1, at1))

/-- [moulin_majority_full::packed::prepare::cx_covers]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.cx_covers_loop0
  (iter : core.ops.range.Range Std.Usize) (layout : packed.program.Layout)
  (c : Std.Usize) (live : Slice Std.Usize) («at» : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, layout1, at1) => packed.prepare.cx_covers_loop0.body c live
      iter1 layout1 at1)
    (iter, layout, «at»)

/-- [moulin_majority_full::packed::prepare::cx_covers]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.cx_covers
  (layout : packed.program.Layout) (c : Std.Usize) (live : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← 11#usize * c
  let i1 := Slice.len live
  let i2 ← i * i1
  let «at» := alloc.vec.Vec.with_capacity Std.U32 i2
  let i3 := Slice.len live
  packed.prepare.cx_covers_loop0 { start := 0#usize, «end» := i3 } layout c
    live «at»

/-- [moulin_majority_full::packed::prepare::not_live]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.not_live_loop0_loop0.body
  (live : Slice Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    if found
    then ok (cont (iter1, true))
    else let i1 ← Slice.index_usize live i
         ok (cont (iter1, i1 = c))

/-- [moulin_majority_full::packed::prepare::not_live]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.not_live_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (live : Slice Std.Usize)
  (c : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => packed.prepare.not_live_loop0_loop0.body live c
      iter1 found1)
    (iter, found)

/-- [moulin_majority_full::packed::prepare::not_live]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.not_live_loop0.body
  (live : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i := Slice.len live
    let found ←
      packed.prepare.not_live_loop0_loop0 { start := 0#usize, «end» := i } live
        c false
    if found
    then ok (cont (iter1, out))
    else let out1 ← alloc.vec.Vec.push out c
         ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::prepare::not_live]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.not_live_loop0
  (iter : core.ops.range.Range Std.Usize) (live : Slice Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => packed.prepare.not_live_loop0.body live iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::prepare::not_live]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.not_live
  (live : Slice Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let out := alloc.vec.Vec.with_capacity Std.Usize count
  packed.prepare.not_live_loop0 { start := 0#usize, «end» := count } live out

/-- [moulin_majority_full::packed::prepare::COIN_SIGNS]
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.packed.prepare.COIN_SIGNS : Std.Usize := 764#usize

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop0.body
  (sums : Slice (Array program.Masked 3#usize)) (c : Std.Usize)
  (a : program.Wires) (delta : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (p : packed.program.Packed)
  (ly : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.program.Packed
    × (alloc.vec.Vec program.Wires)) (packed.program.Packed × (alloc.vec.Vec
    program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, ly))
  | some b =>
    let (x, y) ← packed.prepare.runs a delta c b
    let a1 ← Slice.index_usize sums b
    let (w, p1) ← packed.prepare.block_mixed p x y a1 c b
    let ly1 ← alloc.vec.Vec.push ly w
    ok (cont (iter1, p1, ly1))

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop0
  (iter : core.ops.range.Range Std.Usize) (p : packed.program.Packed)
  (sums : Slice (Array program.Masked 3#usize)) (c : Std.Usize)
  (a : program.Wires) (delta : program.Wires)
  (ly : alloc.vec.Vec program.Wires) :
  Result (packed.program.Packed × (alloc.vec.Vec program.Wires))
  := do
  loop
    (fun (iter1, p1, ly1) => packed.prepare.block_rounds_loop0.body sums c a
      delta iter1 p1 ly1)
    (iter, p, ly)

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop1.body
  (bits : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (p : packed.program.Packed) (coins : alloc.vec.Vec circuit.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.program.Packed
    × (alloc.vec.Vec circuit.Coin)) (packed.program.Packed × (alloc.vec.Vec
    circuit.Coin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, coins))
  | some g =>
    let i ← packed.prepare.COIN_SIGNS * g
    let i1 ← g + 1#usize
    let i2 ← packed.prepare.COIN_SIGNS * i1
    let w ← program.Wires.slice bits { start := i, «end» := i2 }
    let c ← circuit.Coin.of_bits w
    let coins1 ← alloc.vec.Vec.push coins c
    let (c1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        circuit.Coin) coins1 g
    let (c2, p1) ← circuit.Coin.impl.pairs c1 p.wide
    let coins2 := index_mut_back c2
    ok (cont (iter1, { p with wide := p1 }, coins2))

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop1
  (iter : core.ops.range.Range Std.Usize) (p : packed.program.Packed)
  (bits : program.Wires) (coins : alloc.vec.Vec circuit.Coin) :
  Result (packed.program.Packed × (alloc.vec.Vec circuit.Coin))
  := do
  loop
    (fun (iter1, p1, coins1) => packed.prepare.block_rounds_loop1.body bits
      iter1 p1 coins1)
    (iter, p, coins)

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop body 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop2.body
  (drawn : audit.Drawn) (sums : Slice (Array program.Masked 3#usize))
  (c : Std.Usize) (ly : alloc.vec.Vec program.Wires)
  (iter : core.ops.range.Range Std.Usize) (p : packed.program.Packed)
  (made : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.program.Packed
    × (alloc.vec.Vec (Std.Usize × Std.Usize))) (packed.program.Packed ×
    audit.Drawn × (alloc.vec.Vec (Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, drawn, made))
  | some b =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        ly b
    let (across, p1) ← packed.blocks.across_units p.wide w c
    let i ← dist.ATTEMPTS
    let i1 ← i * b
    let i2 ← b + 1#usize
    let i3 ← dist.ATTEMPTS
    let i4 ← i3 * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.Usize) drawn.live { start := i1, «end» := i4 }
    let «at» ← packed.prepare.cx_covers p.layout c s
    let a ← Slice.index_usize sums b
    let m ← Array.index_usize a 2#usize
    let s1 := alloc.vec.Vec.deref «at»
    let (p2, p3) ←
      packed.program.Packed.nx { p with wide := p1 }
        (Array.make 2#usize [ m.values, across ]) s1
    let made1 ← alloc.vec.Vec.push made p2
    ok (cont (iter1, p3, made1))

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop2
  (iter : core.ops.range.Range Std.Usize) (p : packed.program.Packed)
  (drawn : audit.Drawn) (sums : Slice (Array program.Masked 3#usize))
  (c : Std.Usize) (ly : alloc.vec.Vec program.Wires)
  (made : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (packed.program.Packed × audit.Drawn × (alloc.vec.Vec (Std.Usize ×
    Std.Usize)))
  := do
  loop
    (fun (iter1, p1, made1) => packed.prepare.block_rounds_loop2.body drawn
      sums c ly iter1 p1 made1)
    (iter, p, made)

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop body 3:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop3.body
  (p : program.Program) (p1 : program.Program) (l : packed.program.Layout)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i2 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i3 : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (audited : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some i4 =>
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        audited i4
    let b1 ←
      packed.program.Packed.impl.served
        {
          wide := p,
          summed := p1,
          layout := l,
          covers := s,
          kept_q := s1,
          kept := s2,
          zeros := i,
          ties := i1,
          served := v,
          named := v1,
          next := i2,
          in_transit := v2,
          places := i3,
          reveals := v3,
          given := s3,
          given_kept := s4,
          delta := w,
          clear := v4,
          outs := v5,
          reads := v6,
          outputs := v7,
          closed := b
        } i5
    massert (¬ b1)
    ok (cont iter1)

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop 3:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop3
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (p1 : program.Program) (l : packed.program.Layout)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i2 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i3 : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (audited : alloc.vec.Vec Std.U32) :
  Result Unit
  := do
  loop
    (fun iter1 => packed.prepare.block_rounds_loop3.body p p1 l s s1 s2 i i1 v
      v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b audited iter1)
    iter

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop body 4:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop4.body
  (k : Std.Usize) (c : Std.Usize)
  (made : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (p : packed.program.Packed)
  (blocks_made : alloc.vec.Vec packed.prepare.Made) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × packed.program.Packed
    × (alloc.vec.Vec packed.prepare.Made)) (packed.program.Packed ×
    (alloc.vec.Vec packed.prepare.Made)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, blocks_made))
  | some b =>
    let (number, place) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) made b
    let nx ← packed.program.Packed.on_w p number
    let (nx1, p1) ← packed.blocks.by_coefficient p.summed nx k c
    let read ← packed.program.Packed.read_at { p with summed := p1 } place
    let b1 ← alloc.vec.Vec.is_empty Global read
    let revealed ←
      if b1
      then
        do
        let i ← program.Wires.impl.len nx1
        alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i
      else
        let s := alloc.vec.Vec.deref read
        packed.layout.by_coefficient
          field.Fp.Insts.Moulin_majority_fullFieldScalar k s
    let blocks_made1 ←
      alloc.vec.Vec.push blocks_made ({ nx := nx1, revealed } :
        packed.prepare.Made)
    ok (cont (iter1, { p with summed := p1 }, blocks_made1))

/-- [moulin_majority_full::packed::prepare::block_rounds]: loop 4:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.block_rounds_loop4
  (iter : core.ops.range.Range Std.Usize) (p : packed.program.Packed)
  (k : Std.Usize) (c : Std.Usize)
  (made : alloc.vec.Vec (Std.Usize × Std.Usize))
  (blocks_made : alloc.vec.Vec packed.prepare.Made) :
  Result (packed.program.Packed × (alloc.vec.Vec packed.prepare.Made))
  := do
  loop
    (fun (iter1, p1, blocks_made1) => packed.prepare.block_rounds_loop4.body k
      c made iter1 p1 blocks_made1)
    (iter, p, blocks_made)

/-- [moulin_majority_full::packed::prepare::block_rounds]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.block_rounds
  {P : Type} (batchPreparingInst : batch.Preparing P) (role : P)
  (flow : packed.prepare.Flow) (drawn : audit.Drawn)
  (sums : Slice (Array program.Masked 3#usize)) (bits : program.Wires) :
  Result ((core.result.Result ((alloc.vec.Vec circuit.Coin) × (alloc.vec.Vec
    packed.prepare.Made)) End) × P × packed.prepare.Flow)
  := do
  let (k, c, count) ← packed.prepare.Flow.sizes flow
  let a ←
    program.Wires.dealt { start := 0#usize, «end» := flow.packed.layout.signs }
  let blocks := Slice.len sums
  let ly := alloc.vec.Vec.with_capacity program.Wires blocks
  let (p, ly1) ←
    packed.prepare.block_rounds_loop0 { start := 0#usize, «end» := blocks }
      flow.packed sums c a flow.packed.delta ly
  let groups ← core.num.Usize.div_ceil flow.attempts k
  let coins := alloc.vec.Vec.with_capacity circuit.Coin groups
  let (p1, coins1) ←
    packed.prepare.block_rounds_loop1 { start := 0#usize, «end» := groups } p
      bits coins
  let (r, role1, p2) ←
    packed.prepare.exchange_packed
      batchPreparingInst.openOpenerInst.prepRunningInst role p1 flow.ground
      true (alloc.vec.Vec.new wire.Field) (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U8)) false
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let made := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) blocks
    let (p3, drawn1, made1) ←
      packed.prepare.block_rounds_loop2 { start := 0#usize, «end» := blocks }
        p2 drawn sums c ly1 made
    let s := alloc.vec.Vec.deref drawn1.live
    let v ← packed.prepare.not_live s count
    let s1 := alloc.vec.Vec.deref v
    let audited ← packed.prepare.cx_covers p3.layout c s1
    let i := alloc.vec.Vec.len audited
    packed.prepare.block_rounds_loop3 { start := 0#usize, «end» := i } 
      p3.wide p3.summed p3.layout p3.covers p3.kept_q p3.kept p3.zeros 
      p3.ties p3.served p3.named p3.next p3.in_transit p3.places p3.reveals
      p3.given p3.given_kept p3.delta p3.clear p3.outs p3.reads p3.outputs
      p3.closed audited
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut coins1)
    let (p4, s3) ← packed.prepare.level p3.wide s2 1#usize
    let (r1, role2, p5) ←
      packed.prepare.exchange_packed
        batchPreparingInst.openOpenerInst.prepRunningInst role1
        { p3 with wide := p4 } flow.ground true (alloc.vec.Vec.new wire.Field)
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) false
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let blocks_made := alloc.vec.Vec.with_capacity packed.prepare.Made blocks
      let coins2 := deref_mut_back s3
      let (p6, blocks_made1) ←
        packed.prepare.block_rounds_loop4 { start := 0#usize, «end» := blocks }
          p5 k c made1 blocks_made
      ok (core.result.Result.Ok (coins2, blocks_made1), role2,
        { flow with packed := p6 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec circuit.Coin) × (alloc.vec.Vec packed.prepare.Made))
          (core.convert.FromSame End) residual
      ok (r2, role2, { flow with packed := p5 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec circuit.Coin) × (alloc.vec.Vec packed.prepare.Made))
        (core.convert.FromSame End) residual
    ok (r1, role1, { flow with packed := p2 })

/-- [moulin_majority_full::packed::prepare::block_sums]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.block_sums
  (program1 : program.Program) (x : Array program.Wires 22#usize)
  (y : Array program.Wires 22#usize) :
  Result ((Array program.Masked 3#usize) × program.Program)
  := do
  let w ← Array.index_usize x 0#usize
  let len ← program.Wires.impl.len w
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice program.Wires)) x
      { «end» := dist.SIGNS }
  let s1 ← lift (Array.to_slice dist.V)
  let v ← packed.prepare.halves s1
  let s2 := alloc.vec.Vec.deref v
  let (lb_x, program2) ← packed.prepare.scaled program1 s s2
  let s3 := alloc.vec.Vec.deref lb_x
  let (lb_x1, program3) ← packed.prepare.by_value program2 s3
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice program.Wires)) y
      { «end» := dist.SIGNS }
  let (lb_y, program4) ← packed.prepare.by_value program3 s4
  let (lb, program5) ←
    program.Program.masked program4 program.Dealt.Plain len
      (Array.make 2#usize [ lb_x1, lb_y ]) none
  let i ← dist.SIGNS + dist.BITS
  let s5 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice program.Wires)) x
      { start := dist.SIGNS, «end» := i }
  let f ← program.HALF
  let a := Array.repeat 7#usize f
  let s6 ← lift (Array.to_slice a)
  let (lc_x, program6) ← packed.prepare.scaled program5 s5 s6
  let s7 := alloc.vec.Vec.deref lc_x
  let (lc_x1, program7) ← packed.prepare.by_value program6 s7
  let i1 ← dist.SIGNS + dist.BITS
  let s8 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice program.Wires)) y
      { start := dist.SIGNS, «end» := i1 }
  let (lc_y, program8) ← packed.prepare.by_value program7 s8
  let w1 ← program.Program.one program8
  let w2 ← program.Wires.repeat w1 len
  let i2 ← lift (UScalar.hcast .I64 dist.BITS)
  let f1 ← field.Fp.from_i64 i2
  let f2 ← program.HALF
  let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
  let b ← program.By.number f3
  let s9 ← lift (Array.to_slice (Array.make 1#usize [ (w2, b) ]))
  let (seven, program9) ← program.Program.lanes program8 s9
  let (lc, program10) ←
    program.Program.masked program9 program.Dealt.Plain len
      (Array.make 2#usize [ lc_x1, lc_y ]) (some seven)
  let i3 ← packed.prepare.RUNS
  let i4 ← i3 - 1#usize
  let w3 ← Array.index_usize x i4
  let i5 ← packed.prepare.RUNS
  let i6 ← i5 - 1#usize
  let w4 ← Array.index_usize y i6
  let (sg, program11) ←
    program.Program.masked program10 program.Dealt.Plain len
      (Array.make 2#usize [ w3, w4 ]) none
  ok (Array.make 3#usize [ lb, lc, sg ], program11)

/-- [moulin_majority_full::packed::prepare::signer_link]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.signer_link
  (shape : packed.shape.Shape) (link1 : Option link.Link) :
  Result (Option link.Link)
  := do
  match link1 with
  | none => ok none
  | some link2 =>
    let b ← packed.shape.Shape.keeps shape link2.place
    if b
    then ok link1
    else ok none

/-- [moulin_majority_full::packed::prepare::audit_rounds]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.audit_rounds_loop0.body
  (held : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let v1 ← Slice.index_usize held i
    let s := alloc.vec.Vec.deref v1
    let v2 ← wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar s
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← alloc.vec.Vec.extend_from_slice field.Fq.Insts.CoreCloneClone v s1
    ok (cont (iter1, v3))

/-- [moulin_majority_full::packed::prepare::audit_rounds]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.audit_rounds_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fq)
  (held : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, v1) => packed.prepare.audit_rounds_loop0.body held iter1 v1)
    (iter, v)

/-- [moulin_majority_full::packed::prepare::audit_rounds]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.audit_rounds_loop1.body
  (delta : program.Wires) (c : Std.Usize) (a : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (sums : alloc.vec.Vec (Array program.Masked 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (Array program.Masked 3#usize))) (program.Program ×
    (alloc.vec.Vec (Array program.Masked 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, sums))
  | some b =>
    let (x, y) ← packed.prepare.runs a delta c b
    let (a1, p1) ← packed.prepare.block_sums p x y
    let sums1 ← alloc.vec.Vec.push sums a1
    ok (cont (iter1, p1, sums1))

/-- [moulin_majority_full::packed::prepare::audit_rounds]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.audit_rounds_loop1
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (delta : program.Wires) (c : Std.Usize) (a : program.Wires)
  (sums : alloc.vec.Vec (Array program.Masked 3#usize)) :
  Result (program.Program × (alloc.vec.Vec (Array program.Masked 3#usize)))
  := do
  loop
    (fun (iter1, p1, sums1) => packed.prepare.audit_rounds_loop1.body delta c a
      iter1 p1 sums1)
    (iter, p, sums)

/-- [moulin_majority_full::packed::prepare::audit_rounds]: loop body 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.audit_rounds_loop2.body
  (held : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec field.Fq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq)) (alloc.vec.Vec field.Fq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let v1 ← Slice.index_usize held i
    let s := alloc.vec.Vec.deref v1
    let v2 ← wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar s
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← alloc.vec.Vec.extend_from_slice field.Fq.Insts.CoreCloneClone v s1
    ok (cont (iter1, v3))

/-- [moulin_majority_full::packed::prepare::audit_rounds]: loop 2:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.audit_rounds_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fq)
  (held : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec field.Fq)
  := do
  loop
    (fun (iter1, v1) => packed.prepare.audit_rounds_loop2.body held iter1 v1)
    (iter, v)

/-- [moulin_majority_full::packed::prepare::audit_rounds]: loop body 3:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.audit_rounds_loop3.body
  (delta : program.Wires) (c : Std.Usize) (a : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (sums : alloc.vec.Vec (Array program.Masked 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (Array program.Masked 3#usize))) (program.Program ×
    (alloc.vec.Vec (Array program.Masked 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, sums))
  | some b =>
    let (x, y) ← packed.prepare.runs a delta c b
    let (a1, p1) ← packed.prepare.block_sums p x y
    let sums1 ← alloc.vec.Vec.push sums a1
    ok (cont (iter1, p1, sums1))

/-- [moulin_majority_full::packed::prepare::audit_rounds]: loop 3:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.audit_rounds_loop3
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (delta : program.Wires) (c : Std.Usize) (a : program.Wires)
  (sums : alloc.vec.Vec (Array program.Masked 3#usize)) :
  Result (program.Program × (alloc.vec.Vec (Array program.Masked 3#usize)))
  := do
  loop
    (fun (iter1, p1, sums1) => packed.prepare.audit_rounds_loop3.body delta c a
      iter1 p1 sums1)
    (iter, p, sums)

/-- [moulin_majority_full::packed::prepare::audit_rounds]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.audit_rounds
  {P : Type} (batchPreparingInst : batch.Preparing P) (role : P)
  (flow : packed.prepare.Flow) (params1 : params.Params)
  (coordinator1 : Option batch.CoordinatorPart) :
  Result ((core.result.Result (audit.Drawn × (alloc.vec.Vec (Array
    program.Masked 3#usize)) × program.Wires) End) × P × packed.prepare.Flow)
  := do
  let (_, c, count) ← packed.prepare.Flow.sizes flow
  let fields ← rounds.empty wire.Name.Dealt
  let i ← dist.COORDINATES * count
  let v ← wire.Vector.values_q i
  let f ← wire.Field.new wire.Route.Kept (Array.make 1#usize [ v ])
  let f1 ← wire.Field.impl.from f quorum.Side.Rounders
  let fields1 ← alloc.vec.Vec.push fields f1
  let v1 ← wire.Vector.bytes 64#usize
  let f2 ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v1 ])
  let fields2 ← alloc.vec.Vec.push fields1 f2
  let data := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 3#usize
  let data1 ← alloc.vec.Vec.push data (alloc.vec.Vec.new Std.U8)
  let o ← batchPreparingInst.openOpenerInst.prepRunningInst.link role
  match o with
  | none =>
    let data2 ← alloc.vec.Vec.push data1 (alloc.vec.Vec.new Std.U8)
    let v2 ← batch.fresh_of coordinator1 1#usize
    let data3 ← alloc.vec.Vec.push data2 v2
    let (r, role1, p) ←
      packed.prepare.exchange_packed
        batchPreparingInst.openOpenerInst.prepRunningInst role flow.packed
        flow.ground true fields2 data3 false
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (received, first) := val
      let i1 ← first + 2#usize
      let s ← link.received.Received.common received i1
      let drawn ← audit.Drawn.packed flow.on.rid s flow.attempts
      let i2 ← first + 1#usize
      let held ← link.received.Received.impl.held received i2
      let i3 := Slice.len held
      let v3 ←
        packed.prepare.audit_rounds_loop0 { start := 0#usize, «end» := i3 }
          flow.dy held
      core.mem.drop received
      let a ← program.Wires.dealt { start := 0#usize, «end» := p.layout.signs }
      let i4 ← dist.ATTEMPTS
      let blocks ← flow.attempts / i4
      let sums :=
        alloc.vec.Vec.with_capacity (Array program.Masked 3#usize) blocks
      let (p1, sums1) ←
        packed.prepare.audit_rounds_loop1 { start := 0#usize, «end» := blocks }
          p.wide p.delta c a sums
      let i5 ← packed.prepare.RUNS
      let i6 ← i5 * hadamard.PALEY
      let i7 ← i6 * c
      let first_coin ← i7 * blocks
      let coin_a ←
        program.Wires.slice a { start := first_coin, «end» := p.layout.signs }
      let coin_d ←
        program.Wires.slice p.delta
          { start := first_coin, «end» := p.layout.signs }
      let f3 ← program.HALF
      let b ← program.By.number f3
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ (coin_a, b) ]))
      let (half_a, p2) ← program.Program.lanes p1 s1
      let w ← program.Program.one p2
      let i8 ← program.Wires.impl.len coin_a
      let w1 ← program.Wires.repeat w i8
      let f4 ← program.HALF
      let b1 ← program.By.number f4
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ (w1, b1) ]))
      let (half, p3) ← program.Program.lanes p2 s2
      let i9 ← program.Wires.impl.len coin_a
      let (m, p4) ←
        program.Program.masked p3 program.Dealt.Plain i9
          (Array.make 2#usize [ half_a, coin_d ]) (some half)
      let fields3 ← audit.Drawn.fields drawn
      let values ← dealt.Points.Insts.CoreDefaultDefault.default
      let v4 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) flow.cx
      let s3 := alloc.vec.Vec.deref v4
      let v5 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s3
      let s4 ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) v5
      let v6 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) flow.mq
      let s5 := alloc.vec.Vec.deref v6
      let v7 ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s5
      let s6 ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) v7
      let o1 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
      let signer1 ← packed.prepare.signer_link flow.ground.shape o1
      let data4 ←
        batch.entries_of signer1 drawn params1
          { values with kept := s4, kept_q := s6 }
      let (r1, role2, p5) ←
        packed.prepare.exchange_packed
          batchPreparingInst.openOpenerInst.prepRunningInst role1
          { p with wide := p4 } flow.ground true fields3 data4 false
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (received1, first1) := val1
        massert (first1 = 1#usize)
        match coordinator1 with
        | none =>
          ok (core.result.Result.Ok (drawn, sums1, m.values), role2,
            { flow with packed := p5, dy := v3 })
        | some coordinator2 =>
          let s7 := alloc.vec.Vec.deref v3
          let (r2, role3) ←
            batchPreparingInst.audit role2 drawn flow.on coordinator2.first s7
              received1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (drawn, sums1, m.values), role3,
              { flow with packed := p5, dy := v3 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (audit.Drawn × (alloc.vec.Vec (Array program.Masked 3#usize)) ×
                program.Wires) (core.convert.FromSame End) residual
            ok (r3, role3, { flow with packed := p5, dy := v3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (audit.Drawn × (alloc.vec.Vec (Array program.Masked 3#usize)) ×
            program.Wires) (core.convert.FromSame End) residual
        ok (r2, role2, { flow with packed := p5, dy := v3 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (audit.Drawn × (alloc.vec.Vec (Array program.Masked 3#usize)) ×
          program.Wires) (core.convert.FromSame End) residual
      ok (r1, role1, { flow with packed := p })
  | some link1 =>
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) flow.cx
    let s := alloc.vec.Vec.deref v2
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) flow.mq
    let s1 := alloc.vec.Vec.deref v3
    let v4 ← audit.Rounding.field flow.on link1 s s1
    let data2 ← alloc.vec.Vec.push data1 v4
    let v5 ← batch.fresh_of coordinator1 1#usize
    let data3 ← alloc.vec.Vec.push data2 v5
    let (r, role1, p) ←
      packed.prepare.exchange_packed
        batchPreparingInst.openOpenerInst.prepRunningInst role flow.packed
        flow.ground true fields2 data3 false
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (received, first) := val
      let i1 ← first + 2#usize
      let s2 ← link.received.Received.common received i1
      let drawn ← audit.Drawn.packed flow.on.rid s2 flow.attempts
      let i2 ← first + 1#usize
      let held ← link.received.Received.impl.held received i2
      let i3 := Slice.len held
      let v6 ←
        packed.prepare.audit_rounds_loop2 { start := 0#usize, «end» := i3 }
          flow.dy held
      core.mem.drop received
      let a ← program.Wires.dealt { start := 0#usize, «end» := p.layout.signs }
      let i4 ← dist.ATTEMPTS
      let blocks ← flow.attempts / i4
      let sums :=
        alloc.vec.Vec.with_capacity (Array program.Masked 3#usize) blocks
      let (p1, sums1) ←
        packed.prepare.audit_rounds_loop3 { start := 0#usize, «end» := blocks }
          p.wide p.delta c a sums
      let i5 ← packed.prepare.RUNS
      let i6 ← i5 * hadamard.PALEY
      let i7 ← i6 * c
      let first_coin ← i7 * blocks
      let coin_a ←
        program.Wires.slice a { start := first_coin, «end» := p.layout.signs }
      let coin_d ←
        program.Wires.slice p.delta
          { start := first_coin, «end» := p.layout.signs }
      let f3 ← program.HALF
      let b ← program.By.number f3
      let s3 ← lift (Array.to_slice (Array.make 1#usize [ (coin_a, b) ]))
      let (half_a, p2) ← program.Program.lanes p1 s3
      let w ← program.Program.one p2
      let i8 ← program.Wires.impl.len coin_a
      let w1 ← program.Wires.repeat w i8
      let f4 ← program.HALF
      let b1 ← program.By.number f4
      let s4 ← lift (Array.to_slice (Array.make 1#usize [ (w1, b1) ]))
      let (half, p3) ← program.Program.lanes p2 s4
      let i9 ← program.Wires.impl.len coin_a
      let (m, p4) ←
        program.Program.masked p3 program.Dealt.Plain i9
          (Array.make 2#usize [ half_a, coin_d ]) (some half)
      let fields3 ← audit.Drawn.fields drawn
      let values ← dealt.Points.Insts.CoreDefaultDefault.default
      let v7 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) flow.cx
      let s5 := alloc.vec.Vec.deref v7
      let v8 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s5
      let s6 ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) v8
      let v9 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) flow.mq
      let s7 := alloc.vec.Vec.deref v9
      let v10 ← alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s7
      let s8 ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) v10
      let o1 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
      let signer1 ← packed.prepare.signer_link flow.ground.shape o1
      let data4 ←
        batch.entries_of signer1 drawn params1
          { values with kept := s6, kept_q := s8 }
      let (r1, role2, p5) ←
        packed.prepare.exchange_packed
          batchPreparingInst.openOpenerInst.prepRunningInst role1
          { p with wide := p4 } flow.ground true fields3 data4 false
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (received1, first1) := val1
        massert (first1 = 1#usize)
        match coordinator1 with
        | none =>
          ok (core.result.Result.Ok (drawn, sums1, m.values), role2,
            { flow with packed := p5, dy := v6 })
        | some coordinator2 =>
          let s9 := alloc.vec.Vec.deref v6
          let (r2, role3) ←
            batchPreparingInst.audit role2 drawn flow.on coordinator2.first s9
              received1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (drawn, sums1, m.values), role3,
              { flow with packed := p5, dy := v6 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (audit.Drawn × (alloc.vec.Vec (Array program.Masked 3#usize)) ×
                program.Wires) (core.convert.FromSame End) residual
            ok (r3, role3, { flow with packed := p5, dy := v6 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (audit.Drawn × (alloc.vec.Vec (Array program.Masked 3#usize)) ×
            program.Wires) (core.convert.FromSame End) residual
        ok (r2, role2, { flow with packed := p5, dy := v6 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (audit.Drawn × (alloc.vec.Vec (Array program.Masked 3#usize)) ×
          program.Wires) (core.convert.FromSame End) residual
      ok (r1, role1, { flow with packed := p })

/-- [moulin_majority_full::packed::prepare::helps]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.helps
  (shape : packed.shape.Shape) (link1 : Option link.Link) : Result Bool := do
  match link1 with
  | none => ok false
  | some link2 => let b ← packed.shape.Shape.keeps shape link2.place
                  ok (¬ b)

/-- [moulin_majority_full::packed::prepare::upto]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.upto_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i => let out1 ← alloc.vec.Vec.push out i
              ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::prepare::upto]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.upto_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => packed.prepare.upto_loop.body iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::prepare::upto]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.upto
  (count : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let out := alloc.vec.Vec.with_capacity Std.Usize count
  packed.prepare.upto_loop { start := 0#usize, «end» := count } out

/-- [moulin_majority_full::packed::prepare::CHECK_Q]
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.packed.prepare.CHECK_Q : Std.Usize := 32#usize

/-- [moulin_majority_full::packed::prepare::deal_round]: loop body 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.deal_round_loop0.body
  (told : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some i =>
    let v ← Slice.index_usize told i
    let s := alloc.vec.Vec.deref v
    let own1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 own s
    ok (cont (iter1, own1))

/-- [moulin_majority_full::packed::prepare::deal_round]: loop 0:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.deal_round_loop0
  (iter : core.ops.range.Range Std.Usize) (own : alloc.vec.Vec Std.U8)
  (told : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, own1) => packed.prepare.deal_round_loop0.body told iter1 own1)
    (iter, own)

/-- [moulin_majority_full::packed::prepare::deal_round]: loop body 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.prepare.deal_round_loop1.body
  (told : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some i =>
    let v ← Slice.index_usize told i
    let s := alloc.vec.Vec.deref v
    let own1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 own s
    ok (cont (iter1, own1))

/-- [moulin_majority_full::packed::prepare::deal_round]: loop 1:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.prepare.deal_round_loop1
  (iter : core.ops.range.Range Std.Usize) (own : alloc.vec.Vec Std.U8)
  (told : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, own1) => packed.prepare.deal_round_loop1.body told iter1 own1)
    (iter, own)

/-- [moulin_majority_full::packed::prepare::deal_round]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.deal_round
  {P : Type} (batchPreparingInst : batch.Preparing P) (role : P)
  (attempts : Std.Usize) (params1 : params.Params)
  (coordinator1 : Option batch.CoordinatorPart) :
  Result ((core.result.Result packed.prepare.Flow End) × P)
  := do
  let a ← batchPreparingInst.openOpenerInst.prepRunningInst.quorum role
  let quorum1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  let fields := alloc.vec.Vec.with_capacity wire.Field 2#usize
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
  let i ← quorum.Quorum.count q quorum.Side.Old
  let i1 ← i - 1#usize
  let i2 ← link.TOLD * i1
  let v ← wire.Vector.bytes i2
  let f ← wire.Field.new wire.Route.Told (Array.make 1#usize [ v ])
  let fields1 ← alloc.vec.Vec.push fields f
  let v1 ← wire.Vector.bytes 64#usize
  let f1 ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v1 ])
  let fields2 ← alloc.vec.Vec.push fields1 f1
  let data := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 2#usize
  let o ← batchPreparingInst.openOpenerInst.prepRunningInst.link role
  match o with
  | none =>
    let data1 ← alloc.vec.Vec.push data (alloc.vec.Vec.new Std.U8)
    let v2 ← batch.fresh_of coordinator1 0#usize
    let data2 ← alloc.vec.Vec.push data1 v2
    let (r, role1) ←
      packed.deal.exchange_packed_deal
        batchPreparingInst.openOpenerInst.prepRunningInst role attempts fields2
        data2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (points, received) := val
      let s ← link.received.Received.common received 2#usize
      let r1 ←
        core.array.TryFromArrayCopySlice.try_from 64#usize core.marker.CopyU8 s
      let first_salt ←
        core.result.Result.expect core.fmt.DebugTryFromSliceError r1 (Rust.toStr
          "a salt has 64 bytes")
      let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
      let a1 ← batchPreparingInst.openOpenerInst.prepRunningInst.rid role1
      let on ← audit.Rounding.of params1 q1 a1 first_salt
      let o1 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
      let b := core.option.Option.is_none o1
      if b
      then
        let told ← link.received.Received.impl.held received 0#usize
        let i3 := Slice.len told
        let own ←
          packed.prepare.deal_round_loop0 { start := 0#usize, «end» := i3 }
            (alloc.vec.Vec.new Std.U8) told
        core.mem.drop received
        let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
        let shape ← packed.shape.Shape.of q2
        let o2 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
        let b1 := core.option.Option.is_none o2
        let tables ←
          if b1
          then
            do
            let g ← packed.given.Gives.new shape
            let a2 ← alloc.sync.Arc.new g
            ok (some a2)
          else ok none
        let o3 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
        let b2 ← packed.prepare.helps shape o3
        let (kept, kept_q) ←
          if b2
          then
            do
            let kept1 ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fp.Insts.ZeroizeDefaultIsZeroes)
            let kept_q1 ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fq.Insts.ZeroizeDefaultIsZeroes)
            ok (kept1, kept_q1)
          else ok (points.kept, points.kept_q)
        let i4 ← 2#usize * points.layout.signs
        let packed1 ←
          packed.program.Packed.new points.layout points.plain kept kept_q
            points.covers i4
        let c ← core.num.Usize.div_ceil ntt.N points.layout.k
        let count ← audit.candidates task.Kind.Packed attempts
        let v3 ← packed.prepare.upto count
        let s1 := alloc.vec.Vec.deref v3
        let cx ← packed.prepare.cx_covers points.layout c s1
        let s2 := alloc.vec.Vec.deref cx
        let (cx1, packed2) ← packed.program.Packed.hidden packed1 s2
        let (cx2, p) ←
          packed.blocks.by_coefficient packed2.summed cx1 points.layout.k c
        let cx3 ← program.Program.points_at p cx2
        let v4 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
        let q3 := alloc.vec.Vec.len v4
        let v5 ←
          if q3 < packed.prepare.CHECK_Q
          then ok (alloc.vec.Vec.new field.Fq)
          else
            do
            let v6 ←
              secret.Secret.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
            let i5 ← q3 - packed.prepare.CHECK_Q
            let s3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                field.Fq) v6 { «end» := i5 }
            alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s3
        let mq ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) v5
        let (m, p1) ←
          program.Program.take p program.Dealt.Kept dist.COORDINATES
        ok (core.result.Result.Ok
          {
            packed := { packed2 with summed := p1 },
            ground := { shape, own, tables },
            on,
            attempts,
            cx := cx3,
            mq,
            m,
            dy := (alloc.vec.Vec.new field.Fq)
          }, role1)
      else
        core.mem.drop received
        let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
        let shape ← packed.shape.Shape.of q2
        let o2 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
        let b1 := core.option.Option.is_none o2
        let tables ←
          if b1
          then
            do
            let g ← packed.given.Gives.new shape
            let a2 ← alloc.sync.Arc.new g
            ok (some a2)
          else ok none
        let o3 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
        let b2 ← packed.prepare.helps shape o3
        let (kept, kept_q) ←
          if b2
          then
            do
            let kept1 ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fp.Insts.ZeroizeDefaultIsZeroes)
            let kept_q1 ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fq.Insts.ZeroizeDefaultIsZeroes)
            ok (kept1, kept_q1)
          else ok (points.kept, points.kept_q)
        let i3 ← 2#usize * points.layout.signs
        let packed1 ←
          packed.program.Packed.new points.layout points.plain kept kept_q
            points.covers i3
        let c ← core.num.Usize.div_ceil ntt.N points.layout.k
        let count ← audit.candidates task.Kind.Packed attempts
        let v3 ← packed.prepare.upto count
        let s1 := alloc.vec.Vec.deref v3
        let cx ← packed.prepare.cx_covers points.layout c s1
        let s2 := alloc.vec.Vec.deref cx
        let (cx1, packed2) ← packed.program.Packed.hidden packed1 s2
        let (cx2, p) ←
          packed.blocks.by_coefficient packed2.summed cx1 points.layout.k c
        let cx3 ← program.Program.points_at p cx2
        let v4 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
        let q3 := alloc.vec.Vec.len v4
        let v5 ←
          if q3 < packed.prepare.CHECK_Q
          then ok (alloc.vec.Vec.new field.Fq)
          else
            do
            let v6 ←
              secret.Secret.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
            let i4 ← q3 - packed.prepare.CHECK_Q
            let s3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                field.Fq) v6 { «end» := i4 }
            alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s3
        let mq ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) v5
        let (m, p1) ←
          program.Program.take p program.Dealt.Kept dist.COORDINATES
        ok (core.result.Result.Ok
          {
            packed := { packed2 with summed := p1 },
            ground := { shape, own := (alloc.vec.Vec.new Std.U8), tables },
            on,
            attempts,
            cx := cx3,
            mq,
            m,
            dy := (alloc.vec.Vec.new field.Fq)
          }, role1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          packed.prepare.Flow (core.convert.FromSame End) residual
      ok (r1, role1)
  | some link1 =>
    let v2 ← link.Link.key_hashes link1
    let data1 ← alloc.vec.Vec.push data v2
    let v3 ← batch.fresh_of coordinator1 0#usize
    let data2 ← alloc.vec.Vec.push data1 v3
    let (r, role1) ←
      packed.deal.exchange_packed_deal
        batchPreparingInst.openOpenerInst.prepRunningInst role attempts fields2
        data2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (points, received) := val
      let s ← link.received.Received.common received 2#usize
      let r1 ←
        core.array.TryFromArrayCopySlice.try_from 64#usize core.marker.CopyU8 s
      let first_salt ←
        core.result.Result.expect core.fmt.DebugTryFromSliceError r1 (Rust.toStr
          "a salt has 64 bytes")
      let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
      let a1 ← batchPreparingInst.openOpenerInst.prepRunningInst.rid role1
      let on ← audit.Rounding.of params1 q1 a1 first_salt
      let o1 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
      let b := core.option.Option.is_none o1
      if b
      then
        let told ← link.received.Received.impl.held received 0#usize
        let i3 := Slice.len told
        let own ←
          packed.prepare.deal_round_loop1 { start := 0#usize, «end» := i3 }
            (alloc.vec.Vec.new Std.U8) told
        core.mem.drop received
        let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
        let shape ← packed.shape.Shape.of q2
        let o2 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
        let b1 := core.option.Option.is_none o2
        let tables ←
          if b1
          then
            do
            let g ← packed.given.Gives.new shape
            let a2 ← alloc.sync.Arc.new g
            ok (some a2)
          else ok none
        let o3 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
        let b2 ← packed.prepare.helps shape o3
        let (kept, kept_q) ←
          if b2
          then
            do
            let kept1 ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fp.Insts.ZeroizeDefaultIsZeroes)
            let kept_q1 ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fq.Insts.ZeroizeDefaultIsZeroes)
            ok (kept1, kept_q1)
          else ok (points.kept, points.kept_q)
        let i4 ← 2#usize * points.layout.signs
        let packed1 ←
          packed.program.Packed.new points.layout points.plain kept kept_q
            points.covers i4
        let c ← core.num.Usize.div_ceil ntt.N points.layout.k
        let count ← audit.candidates task.Kind.Packed attempts
        let v4 ← packed.prepare.upto count
        let s1 := alloc.vec.Vec.deref v4
        let cx ← packed.prepare.cx_covers points.layout c s1
        let s2 := alloc.vec.Vec.deref cx
        let (cx1, packed2) ← packed.program.Packed.hidden packed1 s2
        let (cx2, p) ←
          packed.blocks.by_coefficient packed2.summed cx1 points.layout.k c
        let cx3 ← program.Program.points_at p cx2
        let v5 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
        let q3 := alloc.vec.Vec.len v5
        let v6 ←
          if q3 < packed.prepare.CHECK_Q
          then ok (alloc.vec.Vec.new field.Fq)
          else
            do
            let v7 ←
              secret.Secret.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
            let i5 ← q3 - packed.prepare.CHECK_Q
            let s3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                field.Fq) v7 { «end» := i5 }
            alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s3
        let mq ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
        let (m, p1) ←
          program.Program.take p program.Dealt.Kept dist.COORDINATES
        ok (core.result.Result.Ok
          {
            packed := { packed2 with summed := p1 },
            ground := { shape, own, tables },
            on,
            attempts,
            cx := cx3,
            mq,
            m,
            dy := (alloc.vec.Vec.new field.Fq)
          }, role1)
      else
        core.mem.drop received
        let q2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global quorum1
        let shape ← packed.shape.Shape.of q2
        let o2 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
        let b1 := core.option.Option.is_none o2
        let tables ←
          if b1
          then
            do
            let g ← packed.given.Gives.new shape
            let a2 ← alloc.sync.Arc.new g
            ok (some a2)
          else ok none
        let o3 ← batchPreparingInst.openOpenerInst.prepRunningInst.link role1
        let b2 ← packed.prepare.helps shape o3
        let (kept, kept_q) ←
          if b2
          then
            do
            let kept1 ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fp.Insts.ZeroizeDefaultIsZeroes)
            let kept_q1 ←
              secret.Secret.Insts.CoreDefaultDefault.default
                (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fq)
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fq.Insts.ZeroizeDefaultIsZeroes)
            ok (kept1, kept_q1)
          else ok (points.kept, points.kept_q)
        let i3 ← 2#usize * points.layout.signs
        let packed1 ←
          packed.program.Packed.new points.layout points.plain kept kept_q
            points.covers i3
        let c ← core.num.Usize.div_ceil ntt.N points.layout.k
        let count ← audit.candidates task.Kind.Packed attempts
        let v4 ← packed.prepare.upto count
        let s1 := alloc.vec.Vec.deref v4
        let cx ← packed.prepare.cx_covers points.layout c s1
        let s2 := alloc.vec.Vec.deref cx
        let (cx1, packed2) ← packed.program.Packed.hidden packed1 s2
        let (cx2, p) ←
          packed.blocks.by_coefficient packed2.summed cx1 points.layout.k c
        let cx3 ← program.Program.points_at p cx2
        let v5 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
        let q3 := alloc.vec.Vec.len v5
        let v6 ←
          if q3 < packed.prepare.CHECK_Q
          then ok (alloc.vec.Vec.new field.Fq)
          else
            do
            let v7 ←
              secret.Secret.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
                field.Fq.Insts.ZeroizeDefaultIsZeroes) packed2.kept_q
            let i4 ← q3 - packed.prepare.CHECK_Q
            let s3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                field.Fq) v7 { «end» := i4 }
            alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s3
        let mq ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fq.Insts.ZeroizeDefaultIsZeroes) v6
        let (m, p1) ←
          program.Program.take p program.Dealt.Kept dist.COORDINATES
        ok (core.result.Result.Ok
          {
            packed := { packed2 with summed := p1 },
            ground := { shape, own := (alloc.vec.Vec.new Std.U8), tables },
            on,
            attempts,
            cx := cx3,
            mq,
            m,
            dy := (alloc.vec.Vec.new field.Fq)
          }, role1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          packed.prepare.Flow (core.convert.FromSame End) residual
      ok (r1, role1)

/-- [moulin_majority_full::packed::prepare::prepare_packed]:
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
def _root_.moulin_majority_full.packed.prepare.prepare_packed
  {P : Type} {I : Type} (batchPreparingInst : batch.Preparing P) (ImagesInst :
  packed.prepare.Images I) (role : P) (attempts : Std.Usize)
  (params1 : params.Params) (coordinator1 : Option batch.CoordinatorPart)
  (key1 : Option I) :
  Result ((core.result.Result batch.Outputs End) × P)
  := do
  let (r, role1) ←
    packed.prepare.deal_round batchPreparingInst role attempts params1
      coordinator1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, role2, val1) ←
      packed.prepare.audit_rounds batchPreparingInst role1 val params1
        coordinator1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let (drawn, sums, bits) := val2
      let s := alloc.vec.Vec.deref sums
      let (r2, role3, val3) ←
        packed.prepare.block_rounds batchPreparingInst role2 val1 drawn s bits
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val4 =>
        let (coins, made) := val4
        let s1 := alloc.vec.Vec.deref made
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut coins)
        let (r3, role4, val5, s3) ←
          packed.prepare.attempt_round batchPreparingInst ImagesInst role3 val3
            params1 key1 drawn s1 s2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val6 =>
          let (u, images) := val6
          let coins1 := deref_mut_back s3
          let (s4, _) ← lift (alloc.vec.Vec.deref_mut coins1)
          let (r4, role5, val7, _) ←
            packed.prepare.coin_rounds batchPreparingInst role4 val5 s4
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val8 =>
            let s5 := alloc.vec.Vec.deref made
            let s6 := alloc.vec.Vec.deref u
            let s7 := alloc.vec.Vec.deref images
            let s8 := alloc.vec.Vec.deref val8
            let outputs ←
              packed.prepare.outputs_of ImagesInst val7 key1 drawn s5 s6 s7 s8
            let (r5, role6, _) ←
              packed.check.check_packed
                batchPreparingInst.openOpenerInst.prepRunningInst role5
                val7.packed
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok outputs, role6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  batch.Outputs (core.convert.FromSame End) residual
              ok (r6, role6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                batch.Outputs (core.convert.FromSame End) residual
            ok (r5, role5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              batch.Outputs (core.convert.FromSame End) residual
          ok (r4, role4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            batch.Outputs (core.convert.FromSame End) residual
        ok (r3, role3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          batch.Outputs (core.convert.FromSame End) residual
      ok (r2, role2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        batch.Outputs (core.convert.FromSame End) residual
    ok (r1, role1)

/-- [moulin_majority_full::batch::checked]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.checked
  (link1 : link.Link) (task1 : task.Task) (params1 : params.Params)
  (nonce : alloc.vec.Vec Std.U8) (seeds : secret.Secret (alloc.vec.Vec Std.U8))
  :
  Result ((core.result.Result batch.Outputs End) × link.Link)
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) seeds
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref nonce
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
  let i ← quorum.Quorum.number q link1.place
  let hashes ← batch.seed_hashes s s1 i
  let data := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 2#usize
  let data1 ← alloc.vec.Vec.push data nonce
  let data2 ← alloc.vec.Vec.push data1 hashes
  let i1 ← lift (UScalar.cast .Usize task1.attempts)
  let v1 ← batch.first task1.kind i1
  let (r, link2) ← link.Link.open link1 task1 v1 data2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let link3 ← link.Link.key_run link2
    let link4 ← link.Link.may_disclose link3 seeds
    let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq task1.kind task.Kind.Packed
    if b
    then
      let i2 ← lift (UScalar.cast .Usize task1.attempts)
      packed.prepare.prepare_packed
        link.Link.Insts.Moulin_majority_fullBatchPreparing
        fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages link4 i2
        params1 none none
    else
      let i2 ← lift (UScalar.cast .Usize task1.attempts)
      let (r1, link5) ←
        batch.early link.Link.Insts.Moulin_majority_fullBatchPreparing link4 i2
          params1 none none
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (program1, points, outputs) := val
        let (r2, link6) ← engine.check.run link5 program1 points
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok outputs, link6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              batch.Outputs (core.convert.FromSame End) residual
          ok (r3, link6)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            batch.Outputs (core.convert.FromSame End) residual
        ok (r2, link5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        batch.Outputs (core.convert.FromSame End) residual
    ok (r1, link2)

/-- [moulin_majority_full::batch::prepare_on]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.prepare_on
  (link1 : link.Link) (task1 : task.Task) (key_share1 : key_share.KeyShare) :
  Result ((core.result.Result batch.Prepared End) × link.Link)
  := do
  let (a, a1) ←
    core.mem.take (alloc.sync.Arc.Insts.CoreDefaultDefault
      (secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes))) key_share1.keys
  core.mem.drop a
  let i ← key_share.Committee.params key_share1.committee
  let o ← params.named i
  let r ← core.option.Option.ok_or o End.NoRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, l) ← link.line.Line.fresh link1.line hash.FOR_BATCH
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (nonce, val2) ← prep.nonce val1
      let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link1.quorum
      let i1 ← lift (UScalar.cast .Usize task1.attempts)
      let i2 ← audit.seeds_of q link1.place i1
      let i3 ← link.RUN_KEY * i2
      let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
      let seeds ←
        secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) v
      let (v1, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) seeds
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let (val3, s1) ← hash.Stream.fill val2 s
      core.mem.drop val3
      let v2 := deref_mut_back1 s1
      let seeds1 := deref_mut_back v2
      let (r2, link2) ←
        batch.checked { link1 with line := l } task1 val nonce seeds1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val4 =>
        let q1 ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global link2.quorum
        let b ← quorum.Quorum.is_helper q1 link2.place
        if b
        then
          core.mem.drop (val4, { key_share1 with keys := a1 })
          let (r3, link3) ← link.Link.commit_last link2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            ok (core.result.Result.Ok (batch.Prepared.Helped val5), link3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                batch.Prepared (core.convert.FromSame End) residual
            ok (r4, link3)
        else
          let (r3, link3) ← link.Link.commit link2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r4, link4) ←
              batch.load link.Link.Insts.Moulin_majority_fullOpenOpener link3
                key_share1.key val key_share1.share key_share1.share_q val4
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let b1 ← link.Link.base link4
              ok (core.result.Result.Ok (batch.Prepared.Ready
                { base := b1, key_share := key_share1.name, attempts := val5 }),
                link4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  batch.Prepared (core.convert.FromSame End) residual
              ok (r5, link4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                batch.Prepared (core.convert.FromSame End) residual
            ok (r4, link3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            batch.Prepared (core.convert.FromSame End) residual
        ok (r3, link2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          batch.Prepared (core.convert.FromSame End) residual
      ok (r2, { link1 with line := l })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        batch.Prepared (core.convert.FromSame End) residual
    ok (r1, link1)

/-- [moulin_majority_full::batch::replayed_on]:
    Source: 'moulin/majority-full/src/batch.rs' -/
def _root_.moulin_majority_full.batch.replayed_on
  (link1 : link.Link) (task1 : task.Task) (params1 : Std.Usize)
  (nonce : alloc.vec.Vec Std.U8) (seeds : secret.Secret (alloc.vec.Vec Std.U8))
  :
  Result ((core.result.Result Unit End) × link.Link)
  := do
  let o ← params.named params1
  let r ← core.option.Option.ok_or o End.NoRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, link2) ← batch.checked link1 task1 val nonce seeds
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), link2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (r2, link2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, link1)

end moulin_majority_full
