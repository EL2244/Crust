-- Written by code/translate.sh from the crate chain-handshake. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.MldsaListed.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_handshake

/-- [chain_handshake::composite::Secret]
    Source: 'handshake/src/composite.rs' -/
structure composite.Secret where
  mlkem : Array Std.U8 64#usize
  scalar : Array Std.U8 98#usize
  point : Array Std.U8 133#usize

/-- [chain_handshake::forms::Stock]
    Source: 'handshake/src/forms.rs' -/
structure forms.Stock where
  digest : Bool
  key : mldsa.sign.SigningKey
  expanded : mldsa.verify.PublicKey
  «public» : alloc.vec.Vec Std.U8

/-- Trait declaration: [chain_handshake::steps::Identity]
    Source: 'handshake/src/steps.rs' -/
structure steps.Identity (Self : Type) where
  «name» : Self → Result (alloc.vec.Vec Std.U8)
  signature_len : Self → Result Std.Usize
  sign : Self → Slice Std.U8 → Slice Std.U8 → Result (alloc.vec.Vec Std.U8)
  verify : Self → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
    Result Bool

/-- [chain_handshake::steps::Refusal]
    Source: 'handshake/src/steps.rs' -/
@[discriminant isize]
inductive steps.Refusal where
| Length : steps.Refusal
| EncapsulationKey : steps.Refusal
| Signature : steps.Refusal
| Ciphertext : steps.Refusal
| Confirmation : steps.Refusal

/-- [chain_handshake::steps::SessionKey]
    Source: 'handshake/src/steps.rs' -/
@[reducible]
def _root_.chain_handshake.steps.SessionKey := Array Std.U8 32#usize

/-- [chain_handshake::steps::Keys]
    Source: 'handshake/src/steps.rs' -/
structure steps.Keys where
  confirm_listener : Array Std.U8 32#usize
  confirm_dialer : Array Std.U8 32#usize
  session : steps.SessionKey

/-- [chain_handshake::steps::Draw]
    Source: 'handshake/src/steps.rs' -/
structure steps.Draw where
  entropy : Array Std.U8 32#usize
  hedge : Array Std.U8 32#usize
  time : Std.U64

/-- [chain_handshake::steps::Dialer]
    Source: 'handshake/src/steps.rs' -/
structure steps.Dialer where
  secret : composite.Secret
  ek : Array Std.U8 1701#usize
  «namespace» : alloc.vec.Vec Std.U8
  listener : alloc.vec.Vec Std.U8

/-- [chain_handshake::steps::Listener]
    Source: 'handshake/src/steps.rs' -/
structure steps.Listener where
  keys : steps.Keys
  body : alloc.vec.Vec Std.U8
  «namespace» : alloc.vec.Vec Std.U8
  dialer : alloc.vec.Vec Std.U8

end chain_handshake
