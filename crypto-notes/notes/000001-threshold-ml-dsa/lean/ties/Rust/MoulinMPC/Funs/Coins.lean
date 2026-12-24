-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.EngineSample
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Labels
import Rust.MoulinMPC.Funs.Task
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::check]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.impl.check
  (self : coins.Coins) (digest : Array Std.U8 64#usize) (value : Slice Std.U8)
  :
  Result (core.result.Result moulin_core.hash.Stream error.Abort)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.check
  let i := alloc.vec.Vec.len v
  let r ← error.check error.Abort.OutOfTurn (i = 64#usize)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.check
    let s := alloc.vec.Vec.deref v1
    let a := Array.repeat 2#usize 0#u8
    let s1 ←
      lift (Array.to_slice
        (Array.make 9#usize [
          99#u8, 104#u8, 101#u8, 99#u8, 107#u8, 45#u8, 114#u8, 110#u8, 100#u8
          ]))
    let s2 ← lift (Array.to_slice a)
    let s3 ← lift (Array.to_slice digest)
    let s4 ← lift (Array.to_slice (Array.make 4#usize [ s1, s2, s3, value ]))
    let s5 ← moulin_core.hash.prf s labels.DRAW s4
    ok (core.result.Result.Ok s5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_core.hash.Stream (core.convert.FromSame error.Abort) residual

/-- [moulin_mpc::coins::{impl core::clone::Clone for moulin_mpc::coins::Key}::clone]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Key.Insts.CoreCloneClone.clone
  (self : coins.Key) : Result coins.Key := do
  ok self

/-- Trait implementation: [moulin_mpc::coins::{impl core::clone::Clone for moulin_mpc::coins::Key}]
    Source: 'moulin/mpc/src/coins.rs' -/
@[reducible]
def _root_.moulin_mpc.coins.Key.Insts.CoreCloneClone : core.clone.Clone coins.Key := {
  clone := coins.Key.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::coins::{impl core::marker::Copy for moulin_mpc::coins::Key}]
    Source: 'moulin/mpc/src/coins.rs' -/
@[reducible]
def _root_.moulin_mpc.coins.Key.Insts.CoreMarkerCopy : core.marker.Copy coins.Key := {
  cloneInst := coins.Key.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::coins::{impl core::marker::StructuralPartialEq for moulin_mpc::coins::Key}]
    Source: 'moulin/mpc/src/coins.rs' -/
@[reducible]
def _root_.moulin_mpc.coins.Key.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coins.Key := {
}

/-- [moulin_mpc::coins::{impl core::cmp::PartialEq<moulin_mpc::coins::Key> for moulin_mpc::coins::Key}::eq]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Key.Insts.CoreCmpPartialEqKey.eq
  (self : coins.Key) (other : coins.Key) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [moulin_mpc::coins::{impl core::cmp::PartialEq<moulin_mpc::coins::Key> for moulin_mpc::coins::Key}]
    Source: 'moulin/mpc/src/coins.rs' -/
@[reducible]
impl_def coins.Key.Insts.CoreCmpPartialEqKey : core.cmp.PartialEq coins.Key
  coins.Key := {
  eq := coins.Key.Insts.CoreCmpPartialEqKey.eq
  ne := core.cmp.PartialEq.ne.trait_default coins.Key.Insts.CoreCmpPartialEqKey
}

/-- [moulin_mpc::coins::{impl core::cmp::Eq for moulin_mpc::coins::Key}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Key.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coins.Key) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::coins::{impl core::cmp::Eq for moulin_mpc::coins::Key}]
    Source: 'moulin/mpc/src/coins.rs' -/
@[reducible]
def _root_.moulin_mpc.coins.Key.Insts.CoreCmpEq : core.cmp.Eq coins.Key := {
  partialEqInst := coins.Key.Insts.CoreCmpPartialEqKey
  assert_fields_are_eq := coins.Key.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_mpc::coins::erased]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.erased
  : Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) := do
  moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
    U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::new]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.new
  (secret : Slice Std.U8) (fresh : Array Std.U8 64#usize) :
  Result coins.Coins
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 secret
  let secret1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let s ← lift (Array.to_slice fresh)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let string ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v1
  let s1 ← coins.erased
  let s2 ← coins.erased
  let s3 ← coins.erased
  ok { secret := secret1, string, early := s1, dither := s2, check := s3 }

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::none]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.none : Result coins.Coins := do
  let s ← coins.erased
  let s1 ← coins.erased
  let s2 ← coins.erased
  let s3 ← coins.erased
  let s4 ← coins.erased
  ok { secret := s, string := s1, early := s2, dither := s3, check := s4 }

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::nonce_stream]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.nonce_stream
  (self : coins.Coins) (p : Slice (alloc.vec.Vec Std.U8)) :
  Result moulin_core.hash.Stream
  := do
  let i := Slice.len p
  if i = 6#usize
  then
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.secret
    let s := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.string
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← Slice.index_usize p 0#usize
    let s2 := alloc.vec.Vec.deref v2
    let v3 ← Slice.index_usize p 1#usize
    let s3 := alloc.vec.Vec.deref v3
    let v4 ← Slice.index_usize p 2#usize
    let s4 := alloc.vec.Vec.deref v4
    let v5 ← Slice.index_usize p 3#usize
    let s5 := alloc.vec.Vec.deref v5
    let v6 ← Slice.index_usize p 4#usize
    let s6 := alloc.vec.Vec.deref v6
    let v7 ← Slice.index_usize p 5#usize
    let s7 := alloc.vec.Vec.deref v7
    let s8 ←
      lift (Array.to_slice (Array.make 7#usize [ s1, s2, s3, s4, s5, s6, s7 ]))
    moulin_core.hash.prf s labels.NONCE s8
  else
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.secret
    let s := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.string
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← Slice.index_usize p 0#usize
    let s2 := alloc.vec.Vec.deref v2
    let v3 ← Slice.index_usize p 1#usize
    let s3 := alloc.vec.Vec.deref v3
    let v4 ← Slice.index_usize p 2#usize
    let s4 := alloc.vec.Vec.deref v4
    let v5 ← Slice.index_usize p 3#usize
    let s5 := alloc.vec.Vec.deref v5
    let v6 ← Slice.index_usize p 4#usize
    let s6 := alloc.vec.Vec.deref v6
    let v7 ← Slice.index_usize p 5#usize
    let s7 := alloc.vec.Vec.deref v7
    let v8 ← Slice.index_usize p 6#usize
    let s8 := alloc.vec.Vec.deref v8
    let v9 ← Slice.index_usize p 7#usize
    let s9 := alloc.vec.Vec.deref v9
    let s10 ←
      lift (Array.to_slice
        (Array.make 9#usize [ s1, s2, s3, s4, s5, s6, s7, s8, s9 ]))
    moulin_core.hash.prf s labels.NONCE s10

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::nonce]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.nonce
  (self : coins.Coins) (task1 : task.Task) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ← task.Task.parts task1
  let s := alloc.vec.Vec.deref v
  let s1 ← coins.Coins.nonce_stream self s
  let (a, _) ← moulin_core.hash.Stream.bytes 64#usize s1
  let s2 ← lift (Array.to_slice a)
  alloc.slice.Slice.to_vec core.clone.CloneU8 s2

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::derived]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.derived
  (self : coins.Coins) (sid : Array Std.U8 64#usize) («name» : Slice Std.U8) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
  let key ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.secret
  let s := alloc.vec.Vec.deref v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.string
  let s1 := alloc.vec.Vec.deref v2
  let s2 ← lift (Array.to_slice sid)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, «name» ]))
  let s4 ← moulin_core.hash.prf s labels.COINS s3
  let (v3, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) key
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let (_, s6) ← moulin_core.hash.Stream.fill s4 s5
  let v4 := deref_mut_back1 s6
  ok (deref_mut_back v4)

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::derive]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.derive
  (self : coins.Coins) (sid : Array Std.U8 64#usize) : Result coins.Coins := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 101#u8, 97#u8, 114#u8, 108#u8, 121#u8 ]))
  let s1 ← coins.Coins.derived self sid s
  let s2 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 100#u8, 105#u8, 116#u8, 104#u8, 101#u8, 114#u8 ]))
  let s3 ← coins.Coins.derived { self with early := s1 } sid s2
  let s4 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 99#u8, 104#u8, 101#u8, 99#u8, 107#u8 ]))
  let s5 ← coins.Coins.derived { self with early := s1, dither := s3 } sid s4
  let s6 ← coins.erased
  let s7 ← coins.erased
  ok { secret := s6, string := s7, early := s1, dither := s3, check := s5 }

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::erase]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.erase
  (self : coins.Coins) (key : coins.Key) : Result coins.Coins := do
  match key with
  | coins.Key.Early => let s ← coins.erased
                       ok { self with early := s }
  | coins.Key.Dither => let s ← coins.erased
                        ok { self with dither := s }
  | coins.Key.Check => let s ← coins.erased
                       ok { self with check := s }

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::early]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.impl.early
  (self : coins.Coins) (step : Slice Std.U8) (number : Std.U16) :
  Result (core.result.Result moulin_core.hash.Stream error.Abort)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.early
  let i := alloc.vec.Vec.len v
  let r ← error.check error.Abort.OutOfTurn (i = 64#usize)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) self.early
    let s := alloc.vec.Vec.deref v1
    let a ← lift (core.num.U16.to_le_bytes number)
    let s1 ← lift (Array.to_slice a)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ step, s1 ]))
    let s3 ← moulin_core.hash.prf s labels.DRAW s2
    ok (core.result.Result.Ok s3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_core.hash.Stream (core.convert.FromSame error.Abort) residual

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::engine]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.engine
  (self : coins.Coins) (round : Std.U16) :
  Result (core.result.Result engine.sample.Draws error.Abort)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 101#u8, 110#u8, 103#u8, 105#u8, 110#u8, 101#u8 ]))
  let r ← coins.Coins.impl.early self s round
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let d ← engine.sample.Draws.fresh val
    ok (core.result.Result.Ok d)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      engine.sample.Draws (core.convert.FromSame error.Abort) residual

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::dither_stream]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.dither_stream
  (self : coins.Coins) (number : Std.U16) (digest : Array Std.U8 64#usize) :
  Result moulin_core.hash.Stream
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.dither
  let s := alloc.vec.Vec.deref v
  let s1 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 100#u8, 105#u8, 116#u8, 104#u8, 101#u8, 114#u8 ]))
  let a ← lift (core.num.U16.to_le_bytes number)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice digest)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  moulin_core.hash.prf s labels.DRAW s4

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::dither]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.impl.dither
  (self : coins.Coins) (d : Std.U16) (digest : Array Std.U8 64#usize) :
  Result (core.result.Result (Array moulin_core.hash.Stream 4#usize)
    error.Abort)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) self.dither
  let i := alloc.vec.Vec.len v
  let r ← error.check error.Abort.OutOfTurn (i = 64#usize)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← 4#u16 * d
    let first ← coins.Coins.dither_stream self i1 digest
    let i2 ← 4#u16 * d
    let i3 ← i2 + 1#u16
    let second ← coins.Coins.dither_stream self i3 digest
    let i4 ← 4#u16 * d
    let i5 ← i4 + 2#u16
    let s ← coins.Coins.dither_stream self i5 digest
    let i6 ← 4#u16 * d
    let i7 ← i6 + 3#u16
    let s1 ← coins.Coins.dither_stream self i7 digest
    ok (core.result.Result.Ok (Array.make 4#usize [ first, second, s, s1 ]))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array moulin_core.hash.Stream 4#usize) (core.convert.FromSame
      error.Abort) residual

/-- [moulin_mpc::coins::{moulin_mpc::coins::Coins}::nonce_of]:
    Source: 'moulin/mpc/src/coins.rs' -/
def _root_.moulin_mpc.coins.Coins.nonce_of
  (self : coins.Coins) (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← coins.Coins.nonce_stream self parts
  let (a, _) ← moulin_core.hash.Stream.bytes 64#usize s
  let s1 ← lift (Array.to_slice a)
  alloc.slice.Slice.to_vec core.clone.CloneU8 s1

end moulin_mpc
