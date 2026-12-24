-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHeld.Types
import Rust.RimeEarnedHeld.Funs.FixedSetRecover
import Rust.RimeEarnedHeld.Funs.GroupsStore
import Rust.RimeEarnedHeld.Funs.PiecesShares
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::signer::{rime_earned::signer::Formed}::copy]:
    Source: 'rime-earned/src/signer.rs' -/
def _root_.rime_earned.signer.Formed.copy (self : signer.Formed) : Result signer.Formed := do
  let v := self.rest
  let s := alloc.vec.Vec.deref v
  let v1 ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI64) s
  let w ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v1
  let v2 := self.answer
  let s1 := alloc.vec.Vec.deref v2
  let v3 ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI32) s1
  let w1 ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v3
  ok { rest := w, answer := w1 }

/-- [rime_earned::signer::{rime_earned::signer::Signer}::group]:
    Source: 'rime-earned/src/signer.rs' -/
def _root_.rime_earned.signer.Signer.group (self : signer.Signer) : Result group.Group := do
  ok self.g

/-- [rime_earned::signer::{rime_earned::signer::Signer}::party]:
    Source: 'rime-earned/src/signer.rs' -/
def _root_.rime_earned.signer.Signer.party (self : signer.Signer) : Result Std.U16 := do
  ok self.i

/-- [rime_earned::signer::{rime_earned::signer::Signer}::own]:
    Source: 'rime-earned/src/signer.rs' -/
def _root_.rime_earned.signer.Signer.own
  (self : signer.Signer) : Result (Array Std.U8 32#usize) := do
  match self.secret with
  | signer.Secret.Fixed x => fixed_set.recover.Piece.own x
  | signer.Secret.Pieces x => pieces.shares.Shares.impl.own x
  | signer.Secret.Groups x => groups.store.Store.impl.own x

/-- [rime_earned::signer::{rime_earned::signer::Signer}::pair]:
    Source: 'rime-earned/src/signer.rs' -/
def _root_.rime_earned.signer.Signer.pair
  (self : signer.Signer) (l : Std.U16) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  match self.secret with
  | signer.Secret.Fixed _ =>
    let a := Array.repeat 32#usize 0#u8
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  | signer.Secret.Pieces x => pieces.shares.Shares.pair x l
  | signer.Secret.Groups x => groups.store.Store.pair x l

/-- [rime_earned::signer::{rime_earned::signer::Signer}::sound]:
    Source: 'rime-earned/src/signer.rs' -/
def _root_.rime_earned.signer.Signer.sound (self : signer.Signer) : Result Bool := do
  match self.secret with
  | signer.Secret.Fixed x =>
    let b ←
      params.Kind.Insts.CoreCmpPartialEqKind.eq self.g.row.kind
        params.Kind.Fixed
    if b
    then fixed_set.recover.Piece.paired x self.g self.i
    else ok false
  | signer.Secret.Pieces x => pieces.shares.Shares.paired x self.g self.i
  | signer.Secret.Groups x => groups.store.Store.paired x self.g self.i

/-- [rime_earned::signer::{rime_earned::signer::Signer}::form]:
    Source: 'rime-earned/src/signer.rs' -/
def _root_.rime_earned.signer.Signer.form
  (self : signer.Signer) (set : Std.U64) :
  Result (core.result.Result signer.Formed Abort)
  := do
  match self.secret with
  | signer.Secret.Fixed x => fixed_set.recover.Piece.form x self.g self.i
  | signer.Secret.Pieces x => pieces.shares.Shares.form x self.g self.i set
  | signer.Secret.Groups x => groups.store.Store.form x self.g self.i set

end rime_earned
