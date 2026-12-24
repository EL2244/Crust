-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRun.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : frazil.Ext]

/-- [frazil::profile::{frazil::profile::Profile}::program]:
    Source: 'frazil/src/profile.rs' -/
def _root_.frazil.profile.Profile.program
  (self : profile.Profile) (terms : seed_engine.keys.Terms)
  (parties : seed_engine.program.Parties) :
  Result seed_engine.program.Program
  := do
  let out ← seed_engine.program.Program.new terms parties
  let b ←
    core.cmp.PartialEq.ne.trait_default
      profile.Seeds.Insts.CoreCmpPartialEqSeeds self.seeds profile.Seeds.All
  if b
  then seed_engine.program.covering.Program.on_covering out
  else ok out

end frazil
