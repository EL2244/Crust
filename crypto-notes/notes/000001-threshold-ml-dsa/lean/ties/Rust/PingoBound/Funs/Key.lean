-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::key::{pingo::key::Store}::group]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.impl.group
  (self : key.Store) : Result (alloc.sync.Arc key.Group) := do
  ok self.group

/-- [pingo::key::{pingo::key::Store}::party]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.impl.party (self : key.Store) : Result Std.Usize := do
  ok self.party

/-- [pingo::key::{pingo::key::Key}::group]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Key.impl.group
  (self : key.Key) : Result (alloc.sync.Arc key.Group) := do
  ok self.group

/-- [pingo::key::{pingo::key::Key}::set]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Key.impl.set (self : key.Key) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.set)

/-- [pingo::key::{pingo::key::Key}::place]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Key.impl.place (self : key.Key) : Result Std.Usize := do
  ok self.place

end pingo
