-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

/-- [gyre_helped::circuit::Ready]
    Source: 'gyre-helped/src/circuit.rs' -/
structure circuit.Ready where
  xi : alloc.vec.Vec Std.U32
  x : alloc.vec.Vec Std.U32
  e : alloc.vec.Vec Std.U32
  m : alloc.vec.Vec Std.U32
  d : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  void : alloc.vec.Vec Bool
  kid : Array Std.U8 64#usize

/-- [gyre_helped::extension::Ext]
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext (D : Std.Usize) := Array Std.U32 D

/-- [gyre_helped::finish::Session]
    Source: 'gyre-helped/src/finish.rs' -/
structure finish.Session where
  label : Array Std.U8 64#usize
  group : Std.U32
  lane : Std.U32
  signers : alloc.vec.Vec Std.U32
  mu : Array Std.U8 64#usize
  d_low : alloc.vec.Vec Std.U32
  share : alloc.vec.Vec Std.U32
  chain : Array Std.U8 64#usize
  e : alloc.vec.Vec Std.U32
  w1 : alloc.vec.Vec Std.U32
  c_tilde : Array Std.U8 64#usize
  c_hat : Array Std.U32 256#usize
  psi : alloc.vec.Vec Std.U32
  psi2 : alloc.vec.Vec Std.U32

/-- [gyre_helped::wire::Reader]
    Source: 'gyre-helped/src/wire.rs' -/
structure wire.Reader where
  bytes : Slice Std.U8
  «at» : Std.Usize

/-- [gyre_helped::wire::Abort]
    Source: 'gyre-helped/src/wire.rs' -/
@[discriminant isize]
inductive wire.Abort where
| Malformed : wire.Abort
| Step : wire.Abort
| Echo : wire.Abort
| Fit : wire.Abort
| Check : wire.Abort
| Rule : wire.Abort
| Coin : wire.Abort
| Nonce : wire.Abort
| Message : wire.Abort
| Failed : wire.Abort
| Signature : wire.Abort

/-- [gyre_helped::wire::Writer]
    Source: 'gyre-helped/src/wire.rs' -/
structure wire.Writer where
  out : alloc.vec.Vec Std.U8

/-- [gyre_helped::key::Public]
    Source: 'gyre-helped/src/key.rs' -/
structure key.Public where
  rho : Array Std.U8 32#usize
  t : alloc.vec.Vec Std.U32
  t1 : Array (Array Std.U32 256#usize) 6#usize
  pk : alloc.vec.Vec Std.U8
  stock : mldsa.verify.PublicKey
  kid : Array Std.U8 64#usize
  holders : Std.Usize
  threshold : Std.Usize
  helpers : Std.Usize
  corrupt : Std.Usize
  lanes : Std.Usize
  level : Std.Usize
  t_hat : Array (Array Std.U32 256#usize) 6#usize
  t0_hat : Array (Array Std.U32 256#usize) 6#usize

/-- [gyre_helped::hand_off::Request]
    Source: 'gyre-helped/src/hand_off.rs' -/
structure hand_off.Request where
  groups : alloc.vec.Vec Std.U32
  signers : alloc.vec.Vec Std.U32
  nonces : alloc.vec.Vec (Array Std.U8 64#usize)
  level : Std.U32
  senders : alloc.vec.Vec Std.U32

/-- [gyre_helped::hand_off::Handed]
    Source: 'gyre-helped/src/hand_off.rs' -/
structure hand_off.Handed where
  label : Array Std.U8 64#usize
  request : hand_off.Request
  shares : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  d_low : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  void : alloc.vec.Vec (alloc.vec.Vec Bool)
  takes : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [gyre_helped::hand_off::Shown]
    Source: 'gyre-helped/src/hand_off.rs' -/
structure hand_off.Shown where
  d_low : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  void : alloc.vec.Vec (alloc.vec.Vec Bool)

/-- [gyre_helped::key::Pin]
    Source: 'gyre-helped/src/key.rs' -/
structure key.Pin where
  rho : Array Std.U8 32#usize
  t : alloc.vec.Vec Std.U32
  shape : Array Std.Usize 6#usize

/-- [gyre_helped::key::HelperKey]
    Source: 'gyre-helped/src/key.rs' -/
structure key.HelperKey where
  me : Std.Usize
  kid : Array Std.U8 64#usize
  k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))
  holders : alloc.vec.Vec (Array Std.U8 32#usize)
  peers : alloc.vec.Vec (Array Std.U8 32#usize)
  pin : key.Pin

/-- [gyre_helped::hand_off::Sender]
    Source: 'gyre-helped/src/hand_off.rs' -/
structure hand_off.Sender where
  key : gyre_helped.key.HelperKey
  kid : Array Std.U8 64#usize
  rid : Array Std.U8 64#usize
  groups : alloc.vec.Vec circuit.Ready
  spent : alloc.vec.Vec Bool

/-- [gyre_helped::hand_off::Share]
    Source: 'gyre-helped/src/hand_off.rs' -/
structure hand_off.Share where
  label : Array Std.U8 64#usize
  group : Std.U32
  lane : Std.U32
  signers : alloc.vec.Vec Std.U32
  d_low : alloc.vec.Vec Std.U32
  values : alloc.vec.Vec Std.U32

/-- [gyre_helped::key::HolderKey]
    Source: 'gyre-helped/src/key.rs' -/
structure key.HolderKey where
  me : Std.Usize
  kid : Array Std.U8 64#usize
  s1 : alloc.vec.Vec Std.U32
  sigma : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))
  k : alloc.vec.Vec (extension.Ext 11#usize)
  holders : alloc.vec.Vec (Array Std.U8 32#usize)
  helpers : alloc.vec.Vec (Array Std.U8 32#usize)
  pin : key.Pin

/-- [gyre_helped::sign::Stage]
    Source: 'gyre-helped/src/sign.rs' -/
@[discriminant isize]
inductive sign.Stage where
| Held : sign.Stage
| First : sign.Stage
| Second : sign.Stage

/-- [gyre_helped::sign::Attempt]
    Source: 'gyre-helped/src/sign.rs' -/
structure sign.Attempt where
  share : hand_off.Share
  stage : sign.Stage
  mu : Array Std.U8 64#usize
  chain : Array Std.U8 64#usize
  e : alloc.vec.Vec Std.U32
  w1 : alloc.vec.Vec Std.U32
  c_tilde : Array Std.U8 64#usize
  c_hat : Array Std.U32 256#usize

/-- [gyre_helped::sign::Signer]
    Source: 'gyre-helped/src/sign.rs' -/
structure sign.Signer where
  key : gyre_helped.key.HolderKey
  nonces : alloc.vec.Vec (Array Std.U8 64#usize)
  issued : Std.U64
  attempts : alloc.vec.Vec sign.Attempt

end gyre_helped
