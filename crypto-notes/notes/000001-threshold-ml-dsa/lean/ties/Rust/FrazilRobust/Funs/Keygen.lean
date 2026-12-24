-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::keygen::{frazil_robust::keygen::Keygen}::step]:
    Source: 'frazil-robust/src/keygen.rs' -/
def _root_.frazil_robust.keygen.Keygen.step
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (r, k) ← frazil.keygen.Keygen.step self keys message
  ok (r, k)

/-- [frazil_robust::keygen::{frazil_robust::keygen::Keygen}::waits_for_verdict]:
    Source: 'frazil-robust/src/keygen.rs' -/
def _root_.frazil_robust.keygen.Keygen.waits_for_verdict (self : keygen.Keygen) : Result Bool := do
  frazil.keygen.Keygen.waits_for_verdict self

/-- [frazil_robust::keygen::{frazil_robust::keygen::Keygen}::finish]:
    Source: 'frazil-robust/src/keygen.rs' -/
def _root_.frazil_robust.keygen.Keygen.finish
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys) (reply : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result frazil.key.Share seed_engine.Abort)
  := do
  frazil.keygen.Keygen.finish self keys reply fresh

end frazil_robust
