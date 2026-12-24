-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::link::{aggregate_flat_verify_registered::registered::link::Tree}::log_places]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.Tree.log_places
  (self : registered.link.Tree) : Result Std.Usize := do
  let i ← self.n + registered.LOG_PLACES
  i - self.r

/-- [aggregate_flat_verify_registered::registered::link::LOG_NODE_ENTRIES]
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.link.LOG_NODE_ENTRIES : Std.Usize := 4#usize

/-- [aggregate_flat_verify_registered::registered::link::{aggregate_flat_verify_registered::registered::link::Tree}::log_nodes]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.Tree.log_nodes
  (self : registered.link.Tree) : Result Std.Usize := do
  let i ← registered.link.Tree.log_places self
  i - registered.link.LOG_NODE_ENTRIES

/-- [aggregate_flat_verify_registered::registered::link::LOG_SIDES]
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.link.LOG_SIDES : Std.Usize := 2#usize

/-- [aggregate_flat_verify_registered::registered::link::LOG_NODE_WORDS]
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.link.LOG_NODE_WORDS : Std.Usize := 8#usize

/-- [aggregate_flat_verify_registered::registered::link::{aggregate_flat_verify_registered::registered::link::Tree}::block]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.Tree.block
  (self : registered.link.Tree) : Result link.Shape := do
  let i ← registered.link.Tree.log_nodes self
  let i1 ← self.r + i
  ok { n := self.n, r := i1, slots := self.slots }

/-- [aggregate_flat_verify_registered::registered::link::{aggregate_flat_verify_registered::registered::link::Tree}::new]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.Tree.new
  (pin : pins.registered.RegisteredPin) (slots : Std.Usize) :
  Result registered.link.Tree
  := do
  ok { n := pin.base.n, r := pin.base.row_bits, top := pin.top, slots }

/-- [aggregate_flat_verify_registered::registered::link::{aggregate_flat_verify_registered::registered::link::Tree}::high_bits]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.Tree.high_bits
  (self : registered.link.Tree) : Result Std.Usize := do
  self.top - 64#usize

/-- [aggregate_flat_verify_registered::registered::link::{aggregate_flat_verify_registered::registered::link::Tree}::high_words]:
    Source: 'aggregate/flat-verify/src/registered/link.rs' -/
def _root_.aggregate_flat_verify_registered.registered.link.Tree.high_words
  (self : registered.link.Tree) : Result Std.Usize := do
  let i ← registered.link.Tree.high_bits self
  let i1 ← fp.DEGREE * i
  let i2 ← i1 <<< self.r
  core.num.Usize.div_ceil i2 64#usize

end aggregate_flat_verify_registered
