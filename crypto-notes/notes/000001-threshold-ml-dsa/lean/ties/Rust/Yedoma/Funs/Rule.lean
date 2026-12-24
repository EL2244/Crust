-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::rule::{yedoma::rule::Limits}::holds]:
    Source: 'yedoma/src/rule.rs' -/
def _root_.yedoma.rule.Limits.holds
  (self : rule.Limits) (rule1 : Std.U64) : Result Bool := do
  ok true

/-- [yedoma::rule::SETS]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible] def _root_.yedoma.rule.SETS : Result Std.U64 := 1#u64 <<< 2#i32

/-- [yedoma::rule::LOCK]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible] def _root_.yedoma.rule.LOCK : Result Std.U64 := 1#u64 <<< 3#i32

/-- [yedoma::rule::DROP_AT_FAIL]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.DROP_AT_FAIL : Result Std.U64 := 1#u64 <<< 4#i32

/-- [yedoma::rule::SPEND_KEPT]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible] def _root_.yedoma.rule.SPEND_KEPT : Std.U64 := 1#u64

/-- [yedoma::rule::SPEND_GATE]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.SPEND_GATE : Result Std.U64 := 1#u64 <<< 1#i32

/-- [yedoma::rule::APPROVES]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.APPROVES : Result Std.U64 := 1#u64 <<< 5#i32

/-- [yedoma::rule::MACS]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible] def _root_.yedoma.rule.MACS : Result Std.U64 := 1#u64 <<< 6#i32

/-- [yedoma::rule::TOP_FROM_ALL]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.TOP_FROM_ALL : Result Std.U64 := 1#u64 <<< 7#i32

/-- [yedoma::rule::TWICE]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible] def _root_.yedoma.rule.TWICE : Result Std.U64 := 1#u64 <<< 8#i32

/-- [yedoma::rule::NEXT_GATE]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.NEXT_GATE : Result Std.U64 := 1#u64 <<< 9#i32

/-- [yedoma::rule::KEPT_APPROVAL]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.KEPT_APPROVAL : Result Std.U64 := 1#u64 <<< 10#i32

/-- [yedoma::rule::LABELS]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.LABELS : Result Std.U64 := 1#u64 <<< 11#i32

/-- [yedoma::rule::INSIDE]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.INSIDE : Result Std.U64 := 1#u64 <<< 12#i32

/-- [yedoma::rule::FETCH_ROWS]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.FETCH_ROWS : Result Std.U64 := 1#u64 <<< 44#i32

/-- [yedoma::rule::SHIFT_ROWS]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.SHIFT_ROWS : Result Std.U64 := 1#u64 <<< 45#i32

/-- [yedoma::rule::MARK_ROWS]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.MARK_ROWS : Result Std.U64 := 1#u64 <<< 46#i32

/-- [yedoma::rule::TOP_ROWS]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.TOP_ROWS : Result Std.U64 := 1#u64 <<< 47#i32

/-- [yedoma::rule::CHECKS]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.CHECKS : Result (Array Std.U64 3#usize) := do
  let i ← 1#u64 <<< 48#i32
  let i1 ← 1#u64 <<< 49#i32
  let i2 ← 1#u64 <<< 50#i32
  ok (Array.make 3#usize [ i, i1, i2 ])

/-- [yedoma::rule::POOLS]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.POOLS : Result (Array Std.U64 2#usize) := do
  let i ← 1#u64 <<< 55#i32
  let i1 ← 1#u64 <<< 56#i32
  ok (Array.make 2#usize [ i, i1 ])

/-- [yedoma::rule::LACKING]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.LACKING : Result Std.U64 := 1#u64 <<< 57#i32

/-- [yedoma::rule::{impl core::clone::Clone for yedoma::rule::Limits}::clone]:
    Source: 'yedoma/src/rule.rs' -/
def _root_.yedoma.rule.Limits.Insts.CoreCloneClone.clone
  (self : rule.Limits) : Result rule.Limits := do
  ok self

/-- Trait implementation: [yedoma::rule::{impl core::clone::Clone for yedoma::rule::Limits}]
    Source: 'yedoma/src/rule.rs' -/
@[reducible]
def _root_.yedoma.rule.Limits.Insts.CoreCloneClone : core.clone.Clone rule.Limits := {
  clone := rule.Limits.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::rule::{impl core::marker::Copy for yedoma::rule::Limits}]
    Source: 'yedoma/src/rule.rs' -/
@[reducible]
def _root_.yedoma.rule.Limits.Insts.CoreMarkerCopy : core.marker.Copy rule.Limits := {
  cloneInst := rule.Limits.Insts.CoreCloneClone
}

/-- [yedoma::rule::{yedoma::rule::Limits}::ALL]
    Source: 'yedoma/src/rule.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.rule.Limits.ALL : rule.Limits :=
  { without := 0#u64, engine := 0#u64, hints := 55#usize }

end yedoma
