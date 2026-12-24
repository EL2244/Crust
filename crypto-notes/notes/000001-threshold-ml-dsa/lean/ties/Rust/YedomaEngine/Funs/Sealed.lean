-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::sealed::{yedoma::profile::Profile}::guard]:
    Source: 'yedoma/src/sealed.rs' -/
def _root_.yedoma.sealed.Profile.guard
  (self : profile.Profile) (c : gates.Builder) (guards : Std.U32) :
  Result gates.Builder
  := do
  let b ← sealed.Profile.sealed self
  if b
  then
    let b1 ←
      sealed.Seals.Insts.CoreCmpPartialEqSeals.eq self.seals sealed.Seals.Lean
    let p ← seed_engine.program.sealed.Program.guard c.program guards b1
    if self.slots = 1#usize
    then ok { c with program := p, guards }
    else ok { c with program := p, guards := 0#u32 }
  else ok c

end yedoma
