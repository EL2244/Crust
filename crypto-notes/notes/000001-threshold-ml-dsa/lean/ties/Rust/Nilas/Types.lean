-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

/-- [nilas::params::Row]
    Source: 'nilas/src/params.rs' -/
structure params.Row where
  t_max : Std.Usize
  s1 : Array Std.I32 6#usize
  s2 : Array Std.I32 6#usize
  y1 : Array Std.I32 6#usize
  y2 : Array Std.I32 6#usize
  w_bits : Std.U32
  z_bits : Std.U32
  budget : Std.U32
  cap : Std.U32
  radius : Std.U32
  z_sup : Std.U32
  z_poly : Std.U32
  e_sup : Std.U32
  e_norm : Std.U32
  v0 : Std.U32
  vs : Std.U32

/-- [nilas::certificate::Terms]
    Source: 'nilas/src/certificate.rs' -/
structure certificate.Terms where
  not_before : Std.U64
  not_after : Std.U64
  note : alloc.vec.Vec Std.U8

/-- [nilas::Abort]
    Source: 'nilas/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| List : Abort
| SignerSet : Abort
| Terms : Abort
| Disagreement : Abort
| OwnCommitment : Abort
| Opening : Abort
| Identity : Abort
| Vouch : Abort
| Budget : Abort
| Response : Abort

/-- [nilas::list::List]
    Source: 'nilas/src/list.rs' -/
structure list.List where
  set : mldsa.params.Set
  t : Std.Usize
  n : Std.Usize
  not_after : Std.U64
  hash : Array Std.U8 64#usize
  bytes : alloc.vec.Vec Std.U8

/-- [nilas::certificate::Identity]
    Source: 'nilas/src/certificate.rs' -/
structure certificate.Identity where
  set : mldsa.params.Set
  «public» : alloc.vec.Vec Std.U8
  secret : alloc.vec.Vec Std.U8

/-- [nilas::certificate::Certified]
    Source: 'nilas/src/certificate.rs' -/
structure certificate.Certified where
  list : Array Std.U8 64#usize
  signers : alloc.vec.Vec Std.U8
  pk : alloc.vec.Vec Std.U8
  terms : certificate.Terms

/-- [nilas::challenge::Challenge]
    Source: 'nilas/src/challenge.rs' -/
structure challenge.Challenge where
  kappa : Std.U16
  w1 : Array (Array Std.U32 256#usize) 6#usize
  c_tilde : Array Std.U8 48#usize
  c : Array Std.U32 256#usize

/-- [nilas::coordinator::Fault]
    Source: 'nilas/src/coordinator.rs' -/
structure coordinator.Fault where
  party : Option Std.U8
  why : Abort

/-- [nilas::coordinator::Origin]
    Source: 'nilas/src/coordinator.rs' -/
structure coordinator.Origin where
  list : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize

/-- [nilas::list::Basis]
    Source: 'nilas/src/list.rs' -/
structure list.Basis where
  rho : Array Std.U8 32#usize
  a : mldsa.ring.Matrix
  column : Array (Array Std.U32 256#usize) 6#usize

/-- [nilas::list::Group]
    Source: 'nilas/src/list.rs' -/
structure list.Group where
  list : nilas.list.List
  row : params.Row
  basis : nilas.list.Basis

/-- [nilas::coordinator::Opening]
    Source: 'nilas/src/coordinator.rs' -/
structure coordinator.Opening where
  origin : coordinator.Origin
  signers : alloc.vec.Vec Std.U8
  terms : certificate.Terms
  kid : Array Std.U8 64#usize
  digests : alloc.vec.Vec Std.U8
  bodies : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)

/-- [nilas::ledger::Ledger]
    Source: 'nilas/src/ledger.rs' -/
structure ledger.Ledger where
  sums : Array Std.U64 128#usize

/-- [nilas::coordinator::Key]
    Source: 'nilas/src/coordinator.rs' -/
structure coordinator.Key where
  origin : coordinator.Origin
  signers : alloc.vec.Vec Std.U8
  terms : certificate.Terms
  kid : Array Std.U8 64#usize
  shares : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)
  pk : alloc.vec.Vec Std.U8
  expanded : mldsa.verify.PublicKey
  ledger : nilas.ledger.Ledger

/-- [nilas::coordinator::Session]
    Source: 'nilas/src/coordinator.rs' -/
structure coordinator.Session where
  kid : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  digests : alloc.vec.Vec Std.U8
  bodies : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)
  spins : alloc.vec.Vec Std.U16
  sum : Array (Array Std.U32 256#usize) 6#usize

/-- [nilas::coordinator::Asked]
    Source: 'nilas/src/coordinator.rs' -/
structure coordinator.Asked where
  kid : Array Std.U8 64#usize
  opened : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)
  spins : alloc.vec.Vec Std.U16
  challenge : nilas.challenge.Challenge

/-- [nilas::party::Secret]
    Source: 'nilas/src/party.rs' -/
structure party.Secret where
  s1 : Array (Array Std.I32 256#usize) 5#usize
  hedge : Array Std.U8 64#usize

/-- [nilas::party::Hidden]
    Source: 'nilas/src/party.rs' -/
@[reducible]
def _root_.nilas.party.Hidden := Array Std.U8 48#usize

/-- [nilas::party::Offer]
    Source: 'nilas/src/party.rs' -/
structure party.Offer where
  list : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  party : Std.U8
  secret : nilas.party.Secret
  opening : nilas.party.Hidden
  digest : Array Std.U8 64#usize

/-- [nilas::party::Share]
    Source: 'nilas/src/party.rs' -/
structure party.Share where
  list : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  signers : alloc.vec.Vec Std.U8
  place : Std.Usize
  kid : Array Std.U8 64#usize
  secret : party.Secret
  made : Std.U32

/-- [nilas::party::Opened]
    Source: 'nilas/src/party.rs' -/
structure party.Opened where
  share : party.Share
  digests : alloc.vec.Vec Std.U8
  sum : Array (Array Std.U32 256#usize) 6#usize
  terms : certificate.Terms

/-- [nilas::party::Statement]
    Source: 'nilas/src/party.rs' -/
structure party.Statement where
  party : Std.U8
  bytes : alloc.vec.Vec Std.U8

/-- [nilas::party::Signer]
    Source: 'nilas/src/party.rs' -/
structure party.Signer where
  share : party.Share
  tr : Array Std.U8 64#usize
  revealed : Std.U32
  answered : Std.U32
  ledger : nilas.ledger.Ledger

/-- [nilas::party::Mask]
    Source: 'nilas/src/party.rs' -/
@[reducible]
def _root_.nilas.party.Mask := Array (Array Std.I32 256#usize) 5#usize

/-- [nilas::party::Nonce]
    Source: 'nilas/src/party.rs' -/
structure party.Nonce where
  kid : Array Std.U8 64#usize
  place : Std.Usize
  y : party.Mask
  opening : party.Hidden
  digest : Array Std.U8 64#usize

/-- [nilas::party::Bound]
    Source: 'nilas/src/party.rs' -/
structure party.Bound where
  kid : Array Std.U8 64#usize
  place : Std.Usize
  y : party.Mask
  mu : Array Std.U8 64#usize
  salt : Array Std.U8 32#usize
  digests : alloc.vec.Vec Std.U8
  sum : Array (Array Std.U32 256#usize) 6#usize

end nilas
