-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::cleared]: loop body 0:
    Source: 'seed-engine/src/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.cleared_loop.body
  (count : Std.Usize) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← count % 64#usize
    let i1 ← 1#u64 <<< i
    let i2 ← i1 - 1#u64
    let i3 ← c + 1#usize
    let i4 ← i3 * words
    let i5 ← i4 - 1#usize
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        planes i5
    let i7 ← lift (i6 &&& i2)
    let planes1 := index_mut_back i7
    ok (cont (iter1, planes1))

/-- [seed_engine::firm::cleared]: loop 0:
    Source: 'seed-engine/src/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.cleared_loop
  (iter : core.ops.range.Range Std.Usize) (planes : alloc.vec.Vec Std.U64)
  (count : Std.Usize) (words : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, planes1) => firm.cleared_loop.body count words iter1 planes1)
    (iter, planes)

/-- [seed_engine::firm::cleared]:
    Source: 'seed-engine/src/firm.rs' -/
def _root_.seed_engine.firm.cleared
  (planes : alloc.vec.Vec Std.U64) (count : Std.Usize) :
  Result store.Data
  := do
  let words ← core.num.Usize.div_ceil count 64#usize
  let b ← core.num.Usize.is_multiple_of count 64#usize
  let i ←
    if b
    then ok 0#usize
    else let i1 := alloc.vec.Vec.len planes
         i1 / words
  let planes1 ←
    firm.cleared_loop { start := 0#usize, «end» := i } planes count words
  ok (store.Data.Words planes1)

/-- [seed_engine::firm::{impl core::clone::Clone for seed_engine::firm::Fault}::clone]:
    Source: 'seed-engine/src/firm.rs' -/
def _root_.seed_engine.firm.Fault.Insts.CoreCloneClone.clone
  (self : firm.Fault) : Result firm.Fault := do
  ok self

/-- Trait implementation: [seed_engine::firm::{impl core::clone::Clone for seed_engine::firm::Fault}]
    Source: 'seed-engine/src/firm.rs' -/
@[reducible]
def _root_.seed_engine.firm.Fault.Insts.CoreCloneClone : core.clone.Clone firm.Fault := {
  clone := firm.Fault.Insts.CoreCloneClone.clone
}

/-- [seed_engine::firm::rule::COMMIT]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.COMMIT : Result Std.U64 := 1#u64 <<< 52#i32

/-- [seed_engine::firm::rule::SALT]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.SALT : Result Std.U64 := 1#u64 <<< 53#i32

/-- [seed_engine::firm::rule::WORD_VIEW]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.WORD_VIEW : Result Std.U64 := 1#u64 <<< 54#i32

/-- [seed_engine::firm::rule::LOCK]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.LOCK : Result Std.U64 := 1#u64 <<< 55#i32

/-- [seed_engine::firm::rule::SPAN]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.SPAN : Result Std.U64 := 1#u64 <<< 56#i32

/-- [seed_engine::firm::rule::TWO_SIGNATURES]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.TWO_SIGNATURES : Result Std.U64 := 1#u64 <<< 41#i32

/-- [seed_engine::firm::rule::FIT_ALL]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.FIT_ALL : Result Std.U64 := 1#u64 <<< 42#i32

/-- [seed_engine::firm::rule::AUDIT_LABELS]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.AUDIT_LABELS : Result Std.U64 := 1#u64 <<< 43#i32

/-- [seed_engine::firm::rule::POWER]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.POWER : Result Std.U64 := 1#u64 <<< 51#i32

/-- [seed_engine::firm::rule::JOIN_WORD]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.JOIN_WORD : Result Std.U64 := 1#u64 <<< 57#i32

/-- [seed_engine::firm::rule::ONE_PANEL]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.ONE_PANEL : Result Std.U64 := 1#u64 <<< 58#i32

/-- [seed_engine::firm::rule::TRUE_ROWS]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.TRUE_ROWS : Result Std.U64 := 1#u64 <<< 59#i32

/-- [seed_engine::firm::rule::SIGNED]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.SIGNED : Result Std.U64 := 1#u64 <<< 60#i32

/-- [seed_engine::firm::rule::VEIL]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.VEIL : Result Std.U64 := 1#u64 <<< 61#i32

/-- [seed_engine::firm::rule::THETA]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.THETA : Result Std.U64 := 1#u64 <<< 62#i32

/-- [seed_engine::firm::rule::TALLY_ROWS]
    Source: 'seed-engine/src/firm.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.rule.TALLY_ROWS : Result Std.U64 := 1#u64 <<< 63#i32

end seed_engine
