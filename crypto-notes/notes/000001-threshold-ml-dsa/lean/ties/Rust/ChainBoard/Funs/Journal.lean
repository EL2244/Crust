-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoard.Types
import Rust.ChainBoard.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : Ext]

/-- [chain_prepared::journal::{chain_prepared::journal::Journal}::new]:
    Source: 'prepared/src/journal.rs' -/
def _root_.chain_prepared.journal.Journal.new
  («at» : Std.U64) (board1 : alloc.vec.Vec Std.U8) (seen : Std.U64) :
  Result journal.Journal
  := do
  ok { «at», board := board1, seen }

/-- [chain_prepared::journal::{chain_prepared::journal::Journal}::finalized]:
    Source: 'prepared/src/journal.rs' -/
def _root_.chain_prepared.journal.Journal.finalized
  (self : journal.Journal) (height : Std.U64) (board1 : alloc.vec.Vec Std.U8) :
  Result ((Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))) ×
    journal.Journal)
  := do
  if height <= self.at
  then ok (none, { self with board := board1 })
  else
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 board1
        self.board
    if b
    then ok (none, self)
    else
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 board1
      let (before, v1) := core.mem.replace self.board v
      ok (some (before, board1), { self with «at» := height, board := v1 })

/-- [chain_prepared::journal::{chain_prepared::journal::Journal}::joins]:
    Source: 'prepared/src/journal.rs' -/
def _root_.chain_prepared.journal.Journal.joins
  (self : journal.Journal) (height : Std.U64) : Result Bool := do
  ok (height > self.seen)

/-- [chain_prepared::journal::{chain_prepared::journal::Journal}::mark]:
    Source: 'prepared/src/journal.rs' -/
def _root_.chain_prepared.journal.Journal.mark (self : journal.Journal) : Result Std.U64 := do
  if self.at > self.seen
  then ok self.at
  else ok self.seen

/-- [chain_prepared::journal::pick]:
    Source: 'prepared/src/journal.rs' -/
def _root_.chain_prepared.journal.pick
  («at» : Option Std.U64) (tip : Std.U64) (start : Std.U64) :
  Result journal.Pick
  := do
  if tip <= start
  then ok journal.Pick.First
  else
    match «at» with
    | none => ok journal.Pick.Lost
    | some at1 =>
      let i ← tip + 1#u64
      if at1 > i
      then ok journal.Pick.Lost
      else
        if at1 < start
        then ok journal.Pick.Lost
        else
          if at1 > tip
          then ok journal.Pick.Before
          else ok journal.Pick.After

end chain_prepared
