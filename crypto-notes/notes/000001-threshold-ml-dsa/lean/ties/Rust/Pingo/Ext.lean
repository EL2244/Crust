-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

/-- The calls that leave the translated code. -/
class Ext extends toGlaze : glaze.Ext where
  /-- pingo::latent::rotation::propose -/
  latent_rotation_propose : Std.U64 → Std.U64 → Result (Std.I64 × Std.I64 × Bool)
  /-- pingo::latent::{pingo::latent::Twist}::matrix -/
  latent_Twist_matrix : latent.Twist → Result (alloc.vec.Vec Std.I32)

variable [X : Ext]

def _root_.pingo.latent.rotation.propose := @X.latent_rotation_propose

def _root_.pingo.latent.Twist.matrix := @X.latent_Twist_matrix

end pingo
