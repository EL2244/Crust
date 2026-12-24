-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
import Rust.Nunatak.Funs.Engine
import Rust.Nunatak.Funs.Keygen
import Rust.Nunatak.Funs.Lib
import Rust.Nunatak.Funs.Online
import Rust.Nunatak.Funs.Params
import Rust.Nunatak.Funs.Pieces
import Rust.Nunatak.Funs.Tags
import Rust.Nunatak.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Secret}::drop]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Secret.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 3#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 3#usize) × (Array (alloc.vec.Vec Std.U32) 3#usize)) ((Array
    (alloc.vec.Vec Std.U32) 3#usize) × (Array (alloc.vec.Vec Std.U32)
    3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1))
  | some i =>
    let (v, index_mut_back) ← Array.index_mut_usize a i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let (v2, index_mut_back1) ← Array.index_mut_usize a1 i
    let v3 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v2
    let a2 := index_mut_back1 v3
    let a3 := index_mut_back v1
    ok (cont (iter1, a3, a2))

/-- [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Secret}::drop]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Secret.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 3#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 3#usize) :
  Result ((Array (alloc.vec.Vec Std.U32) 3#usize) × (Array (alloc.vec.Vec
    Std.U32) 3#usize))
  := do
  loop
    (fun (iter1, a2, a3) => party.Secret.Insts.CoreOpsDropDrop.drop_loop.body
      iter1 a2 a3)
    (iter, a, a1)

/-- [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Secret}::drop]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Secret.Insts.CoreOpsDropDrop.drop
  (self : party.Secret) : Result party.Secret := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.pair
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.salts
  let (a2, a3) ←
    party.Secret.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := 3#usize } self.s1 self.s2
  ok { pair := a, s1 := a2, s2 := a3, salts := a1 }

/-- Trait implementation: [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Secret}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.Secret.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.Secret := {
  drop := party.Secret.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Batch}::drop]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Batch.Insts.CoreOpsDropDrop.drop
  (self : party.Batch) : Result party.Batch := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.key_tags
  ok { self with key_tags := v }

/-- [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::NonceMark}::drop]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.NonceMark.Insts.CoreOpsDropDrop.drop
  (self : party.NonceMark) : Result party.NonceMark := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.rounding
  ok { self with rounding := v }

/-- [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::AttemptMark}::drop]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.AttemptMark.Insts.CoreOpsDropDrop.drop
  (self : party.AttemptMark) : Result party.AttemptMark := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.masked
  ok { self with masked := v }

/-- [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::AttemptTags}::drop]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.AttemptTags.Insts.CoreOpsDropDrop.drop
  (self : party.AttemptTags) : Result party.AttemptTags := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.eta
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.nonce
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.commit
  ok { eta := a, nonce := a1, commit := a2 }

/-- [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Maker}::drop]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Maker.Insts.CoreOpsDropDrop.drop
  (self : party.Maker) : Result party.Maker := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.pair
  ok { pair := a }

/-- Trait implementation: [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Maker}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.Maker.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.Maker := {
  drop := party.Maker.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::party::{nunatak::party::Approval}::released]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Approval.impl.released (self : party.Approval) : Result Bool := do
  ok self.released

/-- [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Party}::drop]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.Insts.CoreOpsDropDrop.drop
  (self : party.Party) : Result party.Party := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seal
  ok { self with «seal» := a }

/-- [nunatak::party::{impl core::fmt::Debug for nunatak::party::Signed}::fmt]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Signed.Insts.CoreFmtDebug.fmt
  (self : party.Signed) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | party.Signed.Send __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
        __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Send") __self_01
  | party.Signed.Signature __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
        __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Signature")
      __self_01

/-- Trait implementation: [nunatak::party::{impl core::fmt::Debug for nunatak::party::Signed}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.Signed.Insts.CoreFmtDebug : core.fmt.Debug party.Signed := {
  fmt := party.Signed.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nunatak::party::{impl core::marker::StructuralPartialEq for nunatak::party::Signed}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.Signed.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq party.Signed := {
}

/-- [nunatak::party::{impl core::cmp::PartialEq<nunatak::party::Signed> for nunatak::party::Signed}::eq]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Signed.Insts.CoreCmpPartialEqSigned.eq
  (self : party.Signed) (other : party.Signed) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | party.Signed.Send __self_0 =>
      match other with
      | party.Signed.Send __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
      | party.Signed.Signature _ => fail panic
    | party.Signed.Signature __self_0 =>
      match other with
      | party.Signed.Send _ => fail panic
      | party.Signed.Signature __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
  else ok false

/-- Trait implementation: [nunatak::party::{impl core::cmp::PartialEq<nunatak::party::Signed> for nunatak::party::Signed}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
impl_def party.Signed.Insts.CoreCmpPartialEqSigned : core.cmp.PartialEq
  party.Signed party.Signed := {
  eq := party.Signed.Insts.CoreCmpPartialEqSigned.eq
  ne := core.cmp.PartialEq.ne.trait_default
    party.Signed.Insts.CoreCmpPartialEqSigned
}

/-- [nunatak::party::{impl core::cmp::Eq for nunatak::party::Signed}::assert_fields_are_eq]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Signed.Insts.CoreCmpEq.assert_fields_are_eq
  (self : party.Signed) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::party::{impl core::cmp::Eq for nunatak::party::Signed}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.Signed.Insts.CoreCmpEq : core.cmp.Eq party.Signed := {
  partialEqInst := party.Signed.Insts.CoreCmpPartialEqSigned
  assert_fields_are_eq := party.Signed.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak::party::read]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.read
  (bytes : Slice Std.U8) («at» : Std.Usize) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U8) Abort) × Std.Usize)
  := do
  let i := Slice.len bytes
  if «at» > i
  then ok (core.result.Result.Err Abort.Malformed, «at»)
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - «at»
    if n > i2
    then ok (core.result.Result.Err Abort.Malformed, «at»)
    else
      let i3 ← «at» + n
      let b ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «at», «end» := i3 }
      let at1 ← «at» + n
      ok (core.result.Result.Ok b, at1)

/-- [nunatak::party::read_u32]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.read_u32
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result ((core.result.Result Std.U32 Abort) × Std.Usize)
  := do
  let (r, at1) ← party.read bytes «at» 4#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Slice.index_usize val 0#usize
    let i1 ← Slice.index_usize val 1#usize
    let i2 ← Slice.index_usize val 2#usize
    let i3 ← Slice.index_usize val 3#usize
    let i4 ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i, i1, i2, i3 ]))
    ok (core.result.Result.Ok i4, at1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U32 (core.convert.FromSame Abort) residual
    ok (r1, at1)

/-- [nunatak::party::put]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.put
  (out : alloc.vec.Vec Std.U8) (bytes : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len bytes
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 bytes

/-- [nunatak::party::any_above]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.any_above_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (high : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i2 ← i1 - 1#u64
    let i3 ← Slice.index_usize values i
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_sub i2 i4)
    let i6 ← i5 >>> 63#i32
    let high1 ← lift (high ||| i6)
    ok (cont (iter1, high1))

/-- [nunatak::party::any_above]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.any_above_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (high : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, high1) => party.any_above_loop.body values iter1 high1)
    (iter, high)

/-- [nunatak::party::any_above]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.any_above (values : Slice Std.U32) : Result Std.U64 := do
  let i := Slice.len values
  party.any_above_loop { start := 0#usize, «end» := i } values 0#u64

/-- [nunatak::party::{nunatak::party::Party}::new]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.new_loop0.body
  (number : Std.Usize) (s1 : Array (alloc.vec.Vec Std.U32) 3#usize)
  (s2 : Array (alloc.vec.Vec Std.U32) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (sizes : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sizes)
  | some i =>
    let (iter2, b) ←
      if i = number
      then ok (iter1, true)
      else
        do
        let v ← Array.index_usize s1 i
        let i1 := alloc.vec.Vec.len v
        let b1 : Bool ←
          if i1 = params.NONCE_LEN
          then
            do
            let v1 ← Array.index_usize s2 i
            let i2 := alloc.vec.Vec.len v1
            ok (i2 = params.COMMIT_LEN)
          else ok false
        ok (iter1, b1)
    ok (cont (iter2, sizes && b))

/-- [nunatak::party::{nunatak::party::Party}::new]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.new_loop0
  (iter : core.ops.range.Range Std.Usize) (number : Std.Usize)
  (s1 : Array (alloc.vec.Vec Std.U32) 3#usize)
  (s2 : Array (alloc.vec.Vec Std.U32) 3#usize) (sizes : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, sizes1) => party.Party.new_loop0.body number s1 s2 iter1
      sizes1)
    (iter, sizes)

/-- [nunatak::party::{nunatak::party::Party}::new]: loop body 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.new_loop1.body
  (a : Array (alloc.vec.Vec Std.U32) 3#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (high : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some i =>
    let v ← Array.index_usize a i
    let s := alloc.vec.Vec.deref v
    let i1 ← party.any_above s
    let v1 ← Array.index_usize a1 i
    let s1 := alloc.vec.Vec.deref v1
    let i2 ← party.any_above s1
    let i3 ← lift (i1 ||| i2)
    let high1 ← lift (high ||| i3)
    ok (cont (iter1, high1))

/-- [nunatak::party::{nunatak::party::Party}::new]: loop 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 3#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 3#usize) (high : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, high1) => party.Party.new_loop1.body a a1 iter1 high1)
    (iter, high)

/-- [nunatak::party::{nunatak::party::Party}::new]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.new
  (number : Std.Usize) (pair : Array (Array Std.U8 32#usize) 3#usize)
  (s1 : Array (alloc.vec.Vec Std.U32) 3#usize)
  (s2 : Array (alloc.vec.Vec Std.U32) 3#usize) (pk : alloc.vec.Vec Std.U8)
  (t0 : alloc.vec.Vec Std.U32) :
  Result (Option party.Party)
  := do
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 3#usize a
  let sizes : Bool ←
    if number < 3#usize
    then
      let i := alloc.vec.Vec.len pk
      if i = params.PK_LEN
      then let i1 := alloc.vec.Vec.len t0
           ok (i1 = params.COMMIT_LEN)
      else ok false
    else ok false
  let sizes1 ←
    party.Party.new_loop0 { start := 0#usize, «end» := 3#usize } number s1 s2
      sizes
  let s := alloc.vec.Vec.deref t0
  let high ← party.any_above s
  let high1 ←
    party.Party.new_loop1 { start := 0#usize, «end» := 3#usize } s1 s2 high
  let b ← ct.open core.core.marker.CopyBool (high1 = 0#u64)
  let s3 := alloc.vec.Vec.deref pk
  ct.open_slice core.marker.CopyU8 s3
  let s4 := alloc.vec.Vec.deref t0
  ct.open_slice core.marker.CopyU32 s4
  let s5 := alloc.vec.Vec.deref pk
  let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s5
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if sizes1 && b
    then
      let a2 := Array.repeat 64#usize 0#u8
      ok (some
        {
          number,
          secret := { pair, s1, s2, salts := a1 },
          pk,
          «public» := val,
          t0,
          «seal» := a2,
          batches := (alloc.vec.Vec.new party.Batch),
          nonces := (alloc.vec.Vec.new party.NonceMark),
          attempts := (alloc.vec.Vec.new party.AttemptMark),
          preparing := none,
          signing := none,
          made := 0#u64,
          seen := (alloc.vec.Vec.new (Array Std.U8 64#usize))
        })
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      party.Party residual

/-- [nunatak::party::{nunatak::party::Party}::from_share]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.from_share
  (share : keygen.Share) : Result (Option party.Party) := do
  let a ←
    core.array.CloneArray.clone (core.clone.CloneallocvecVec
      core.clone.CloneU32) share.s1
  let a1 ←
    core.array.CloneArray.clone (core.clone.CloneallocvecVec
      core.clone.CloneU32) share.s2
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 share.pk
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 share.t0
  let o ← party.Party.new share.party share.keys a a1 v v1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (some
      {
        val
          with
          secret := { val.secret with salts := share.salts },
          «seal» := share.seal
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      party.Party residual

/-- [nunatak::party::{nunatak::party::Party}::public_key]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.public_key (self : party.Party) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [nunatak::party::{nunatak::party::Party}::seal]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.impl.seal
  (self : party.Party) : Result (Array Std.U8 64#usize) := do
  ok self.seal

/-- [nunatak::party::{nunatak::party::Party}::keys]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.keys (self : party.Party) : Result engine.Keys := do
  ok
    {
      party := self.number,
      pair := self.secret.pair,
      s1 := self.secret.s1,
      s2 := self.secret.s2,
      a := self.public.a,
      tr := self.public.tr
    }

/-- [nunatak::party::{nunatak::party::Party}::drop_nonce]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.drop_nonce
  (self : party.Party) (t : Std.Usize) (abort : Abort) :
  Result (Abort × party.Party)
  := do
  let am ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      party.AttemptMark) self.attempts t
  let (nm, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      party.NonceMark) self.nonces am.nonce
  let v := index_mut_back { nm with spent := true }
  let (nm1, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      party.NonceMark) v am.nonce
  let v1 := index_mut_back1 { nm1 with busy := false }
  ok (abort, { self with nonces := v1 })

/-- [nunatak::party::{nunatak::party::Party}::drop_step]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.drop_step
  (self : party.Party) (step : party.Step) (abort : Abort) :
  Result (Abort × party.Party)
  := do
  match step with
  | party.Step.Started t _ => party.Party.drop_nonce self t abort
  | party.Step.Opened t _ => party.Party.drop_nonce self t abort
  | party.Step.Answered t _ => party.Party.drop_nonce self t abort
  | party.Step.Done => ok (abort, self)

/-- [nunatak::party::{nunatak::party::Party}::end_session]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.end_session_loop.body
  (v : alloc.vec.Vec party.Step) (iter : core.ops.range.Range Std.Usize)
  (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Step) v
        i
    let (_, self1) ← party.Party.drop_step self s Abort.Order
    ok (cont (iter1, self1))

/-- [nunatak::party::{nunatak::party::Party}::end_session]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.end_session_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (v : alloc.vec.Vec party.Step) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.end_session_loop.body v iter1 self1)
    (iter, self)

/-- [nunatak::party::{nunatak::party::Party}::end_session]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.end_session (self : party.Party) : Result party.Party := do
  let (o, o1) := core.option.Option.take self.signing
  match o with
  | none => ok { self with signing := o1 }
  | some session =>
    let i := alloc.vec.Vec.len session.steps
    party.Party.end_session_loop { start := 0#usize, «end» := i }
      { self with signing := o1 } session.steps

/-- [nunatak::party::plan_of]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.plan_of (preparing : party.Preparing) : Result engine.Plan := do
  match preparing with
  | party.Preparing.Begun plan _ => engine.Plan.Insts.CoreCloneClone.clone plan
  | party.Preparing.Asked plan _ => engine.Plan.Insts.CoreCloneClone.clone plan
  | party.Preparing.Joined plan _ _ =>
    engine.Plan.Insts.CoreCloneClone.clone plan
  | party.Preparing.Running plan _ =>
    engine.Plan.Insts.CoreCloneClone.clone plan

/-- [nunatak::party::drops_plan]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.drops_plan (preparing : party.Preparing) : Result Bool := do
  match preparing with
  | party.Preparing.Begun _ _ => ok true
  | party.Preparing.Asked _ _ => ok false
  | party.Preparing.Joined _ _ _ => ok false
  | party.Preparing.Running _ _ => ok true

/-- [nunatak::party::same_nonce]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.same_nonce
  (a : engine.OldNonce) (b : engine.OldNonce) : Result Bool := do
  if a.number = b.number
  then
    let s ← lift (Array.to_slice a.sid)
    let s1 ← lift (Array.to_slice b.sid)
    engine.equal s s1
  else ok false

/-- [nunatak::party::{nunatak::party::Party}::drop_plan]: loop body 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.drop_plan_loop0_loop0.body
  (r : Roles) (v : alloc.vec.Vec engine.OldNonce) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec party.NonceMark)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    party.NonceMark)) (alloc.vec.Vec party.NonceMark))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some n =>
    let nm ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v1 n
    let on ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.OldNonce) v i
    let b ← party.same_nonce nm.name on
    if b
    then
      let nm1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceMark) v1 n
      let b1 ← Roles.Insts.CoreCmpPartialEqRoles.eq nm1.roles r
      if b1
      then
        let (nm2, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            party.NonceMark) v1 n
        let v2 := index_mut_back { nm2 with spent := true }
        let (nm3, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            party.NonceMark) v2 n
        let v3 := index_mut_back1 { nm3 with busy := false }
        ok (cont (iter1, v3))
      else ok (cont (iter1, v1))
    else ok (cont (iter1, v1))

/-- [nunatak::party::{nunatak::party::Party}::drop_plan]: loop 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.drop_plan_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.NonceMark)
  (r : Roles) (v1 : alloc.vec.Vec engine.OldNonce) (i : Std.Usize) :
  Result (alloc.vec.Vec party.NonceMark)
  := do
  loop
    (fun (iter1, v2) => party.Party.drop_plan_loop0_loop0.body r v1 i iter1 v2)
    (iter, v)

/-- [nunatak::party::{nunatak::party::Party}::drop_plan]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.drop_plan_loop0.body
  (r : Roles) (v : alloc.vec.Vec engine.OldNonce)
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 := alloc.vec.Vec.len self.nonces
    let v1 ←
      party.Party.drop_plan_loop0_loop0 { start := 0#usize, «end» := i1 }
        self.nonces r v i
    ok (cont (iter1, { self with nonces := v1 }))

/-- [nunatak::party::{nunatak::party::Party}::drop_plan]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.drop_plan_loop0
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) (r : Roles)
  (v : alloc.vec.Vec engine.OldNonce) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.drop_plan_loop0.body r v iter1 self1)
    (iter, self)

/-- [nunatak::party::{nunatak::party::Party}::drop_plan]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.drop_plan
  (self : party.Party) (plan : engine.Plan) : Result party.Party := do
  let i := alloc.vec.Vec.len plan.old
  party.Party.drop_plan_loop0 { start := 0#usize, «end» := i } self plan.roles
    plan.old

/-- [nunatak::party::{nunatak::party::Party}::end_batch]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.end_batch (self : party.Party) : Result party.Party := do
  let (o, o1) := core.option.Option.take self.preparing
  match o with
  | none => ok { self with preparing := o1 }
  | some preparing =>
    let b ← party.drops_plan preparing
    if b
    then
      let p ← party.plan_of preparing
      party.Party.drop_plan { self with preparing := o1 } p
    else ok { self with preparing := o1 }

/-- [nunatak::party::{nunatak::party::Party}::batch_in_work]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.batch_in_work (self : party.Party) : Result Bool := do
  match self.preparing with
  | none => ok false
  | some p =>
    match p with
    | party.Preparing.Begun _ _ => ok true
    | party.Preparing.Asked _ _ => ok true
    | party.Preparing.Joined _ _ _ => ok false
    | party.Preparing.Running _ _ => ok true

/-- [nunatak::party::compact]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.compact_loop.body
  {T : Type} (live : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec T) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    Std.Usize) ((alloc.vec.Vec T) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (list, count))
  | some i =>
    let b ← Slice.index_usize live i
    if b
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut list)
      let s1 ← core.slice.Slice.swap s count i
      let count1 ← count + 1#usize
      let list1 := deref_mut_back s1
      ok (cont (iter1, list1, count1))
    else ok (cont (iter1, list, count))

/-- [nunatak::party::compact]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.compact_loop
  {T : Type} (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec T)
  (live : Slice Bool) (count : Std.Usize) :
  Result ((alloc.vec.Vec T) × Std.Usize)
  := do
  loop
    (fun (iter1, list1, count1) => party.compact_loop.body live iter1 list1
      count1)
    (iter, list, count)

/-- [nunatak::party::compact]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.compact
  {T : Type} (list : alloc.vec.Vec T) (live : Slice Bool) :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len live
  let (list1, count) ←
    party.compact_loop { start := 0#usize, «end» := i } list live 0#usize
  alloc.vec.Vec.truncate Global list1 count

/-- [nunatak::party::places_of]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.places_of_loop.body
  (live : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let b ← Slice.index_usize live i
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let count1 ← count + i1
    let places1 := index_mut_back count
    ok (cont (iter1, places1, count1))

/-- [nunatak::party::places_of]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.places_of_loop
  (iter : core.ops.range.Range Std.Usize) (live : Slice Bool)
  (places : alloc.vec.Vec Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1, count1) => party.places_of_loop.body live iter1
      places1 count1)
    (iter, places, count)

/-- [nunatak::party::places_of]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.places_of
  (live : Slice Bool) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len live
  let places ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
  let i1 := Slice.len live
  party.places_of_loop { start := 0#usize, «end» := i1 } live places 0#usize

/-- [nunatak::party::{nunatak::party::Party}::live_batches]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.live_batches_loop.body
  (v : alloc.vec.Vec party.AttemptMark) (attempts : Slice Bool)
  (iter : core.ops.range.Range Std.Usize) (live : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done live)
  | some t =>
    let am ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v t
    let b ← Slice.index_usize attempts t
    let (b1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) live
        am.batch
    let live1 := index_mut_back (b1 || b)
    ok (cont (iter1, live1))

/-- [nunatak::party::{nunatak::party::Party}::live_batches]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.live_batches_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.AttemptMark)
  (attempts : Slice Bool) (live : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, live1) => party.Party.live_batches_loop.body v attempts iter1
      live1)
    (iter, live)

/-- [nunatak::party::{nunatak::party::Party}::live_batches]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.live_batches
  (self : party.Party) (attempts : Slice Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  let i := alloc.vec.Vec.len self.batches
  let live ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := Slice.len attempts
  party.Party.live_batches_loop { start := 0#usize, «end» := i1 } self.attempts
    attempts live

/-- [nunatak::party::{nunatak::party::Party}::live_attempts]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.live_attempts_loop.body
  (v : alloc.vec.Vec party.NonceMark) (v1 : alloc.vec.Vec party.AttemptMark)
  (iter : core.ops.range.Range Std.Usize) (live : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done live)
  | some t =>
    let am ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v1 t
    let am1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v1 t
    let nm ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v am1.nonce
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) live
        t
    let live1 := index_mut_back ((¬ am.used) && (¬ nm.spent))
    ok (cont (iter1, live1))

/-- [nunatak::party::{nunatak::party::Party}::live_attempts]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.live_attempts_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.NonceMark)
  (v1 : alloc.vec.Vec party.AttemptMark) (live : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, live1) => party.Party.live_attempts_loop.body v v1 iter1
      live1)
    (iter, live)

/-- [nunatak::party::{nunatak::party::Party}::live_attempts]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.live_attempts
  (self : party.Party) : Result (alloc.vec.Vec Bool) := do
  let i := alloc.vec.Vec.len self.attempts
  let live ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := alloc.vec.Vec.len self.attempts
  party.Party.live_attempts_loop { start := 0#usize, «end» := i1 } self.nonces
    self.attempts live

/-- [nunatak::party::{nunatak::party::Party}::live_nonces]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.live_nonces_loop.body
  (v : alloc.vec.Vec party.NonceMark) (iter : core.ops.range.Range Std.Usize)
  (live : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done live)
  | some n =>
    let nm ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v n
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) live
        n
    let live1 := index_mut_back (¬ nm.spent)
    ok (cont (iter1, live1))

/-- [nunatak::party::{nunatak::party::Party}::live_nonces]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.live_nonces_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.NonceMark)
  (live : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, live1) => party.Party.live_nonces_loop.body v iter1 live1)
    (iter, live)

/-- [nunatak::party::{nunatak::party::Party}::live_nonces]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.live_nonces
  (self : party.Party) : Result (alloc.vec.Vec Bool) := do
  let i := alloc.vec.Vec.len self.nonces
  let live ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := alloc.vec.Vec.len self.nonces
  party.Party.live_nonces_loop { start := 0#usize, «end» := i1 } self.nonces
    live

/-- [nunatak::party::{nunatak::party::Party}::forget]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.forget_loop.body
  (nonce_places : alloc.vec.Vec Std.Usize)
  (batch_places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.AttemptMark)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    party.AttemptMark)) (alloc.vec.Vec party.AttemptMark))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some t =>
    let am ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v t
    let am1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v t
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        nonce_places am.nonce
    let (am2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v t
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        batch_places am1.batch
    let v1 := index_mut_back { am2 with nonce := i }
    let (am3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v1 t
    let v2 := index_mut_back1 { am3 with batch := i1 }
    ok (cont (iter1, v2))

/-- [nunatak::party::{nunatak::party::Party}::forget]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.forget_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.AttemptMark)
  (nonce_places : alloc.vec.Vec Std.Usize)
  (batch_places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec party.AttemptMark)
  := do
  loop
    (fun (iter1, v1) => party.Party.forget_loop.body nonce_places batch_places
      iter1 v1)
    (iter, v)

/-- [nunatak::party::{nunatak::party::Party}::forget]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.forget (self : party.Party) : Result party.Party := do
  let b := core.option.Option.is_some self.signing
  if b
  then ok self
  else
    let b1 ← party.Party.batch_in_work self
    if b1
    then ok self
    else
      let nonces ← party.Party.live_nonces self
      let attempts ← party.Party.live_attempts self
      let s := alloc.vec.Vec.deref attempts
      let batches ← party.Party.live_batches self s
      let s1 := alloc.vec.Vec.deref nonces
      let nonce_places ← party.places_of s1
      let s2 := alloc.vec.Vec.deref batches
      let batch_places ← party.places_of s2
      let i := alloc.vec.Vec.len self.attempts
      let v ←
        party.Party.forget_loop { start := 0#usize, «end» := i } self.attempts
          nonce_places batch_places
      let s3 := alloc.vec.Vec.deref nonces
      let v1 ← party.compact self.nonces s3
      let s4 := alloc.vec.Vec.deref attempts
      let v2 ← party.compact v s4
      let s5 := alloc.vec.Vec.deref batches
      let v3 ← party.compact self.batches s5
      ok { self with batches := v3, nonces := v1, attempts := v2 }

/-- [nunatak::party::{nunatak::party::Party}::abandon]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.abandon (self : party.Party) : Result party.Party := do
  let self1 ← party.Party.end_session self
  let self2 ← party.Party.end_batch self1
  party.Party.forget self2

/-- [nunatak::party::{nunatak::party::Party}::batch_under]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.batch_under
  (self : party.Party) (roles : Roles) : Result Bool := do
  match self.preparing with
  | none => ok false
  | some preparing =>
    let p ← party.plan_of preparing
    Roles.Insts.CoreCmpPartialEqRoles.eq p.roles roles

/-- [nunatak::party::{nunatak::party::Party}::session_under]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.session_under
  (self : party.Party) (roles : Roles) : Result Bool := do
  match self.signing with
  | none => ok false
  | some session => Roles.Insts.CoreCmpPartialEqRoles.eq session.roles roles

/-- [nunatak::party::{nunatak::party::Party}::discard]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.discard_loop.body
  (roles : Roles) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec party.NonceMark) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    party.NonceMark)) (alloc.vec.Vec party.NonceMark))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some n =>
    let nm ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v n
    let same ← Roles.Insts.CoreCmpPartialEqRoles.eq nm.roles roles
    let (nm1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v n
    let v1 := index_mut_back { nm1 with spent := (nm1.spent || same) }
    ok (cont (iter1, v1))

/-- [nunatak::party::{nunatak::party::Party}::discard]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.discard_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.NonceMark)
  (roles : Roles) :
  Result (alloc.vec.Vec party.NonceMark)
  := do
  loop
    (fun (iter1, v1) => party.Party.discard_loop.body roles iter1 v1)
    (iter, v)

/-- [nunatak::party::{nunatak::party::Party}::discard]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.discard
  (self : party.Party) (roles : Roles) : Result party.Party := do
  let b ← party.Party.session_under self roles
  let self1 ← if b
              then party.Party.end_session self
              else ok self
  let b1 ← party.Party.batch_under self1 roles
  let self2 ← if b1
              then party.Party.end_batch self1
              else ok self1
  let i := alloc.vec.Vec.len self2.nonces
  let v ←
    party.Party.discard_loop { start := 0#usize, «end» := i } self2.nonces
      roles
  party.Party.forget { self2 with nonces := v }

/-- [nunatak::party::{nunatak::party::Party}::made]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.impl.made_loop.body
  (i : Std.Usize) (s : party.Secret) (m : party.Maker)
  (iter : core.ops.range.Range Std.Usize) (same : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done same)
  | some i1 =>
    if i1 != i
    then
      let a ← Array.index_usize m.pair i1
      let s1 ← lift (Array.to_slice a)
      let a1 ← Array.index_usize s.pair i1
      let s2 ← lift (Array.to_slice a1)
      let b ← engine.equal s1 s2
      ok (cont (iter1, same && b))
    else ok (cont (iter1, same))

/-- [nunatak::party::{nunatak::party::Party}::made]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.impl.made_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (s : party.Secret)
  (m : party.Maker) (same : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, same1) => party.Party.impl.made_loop.body i s m iter1 same1)
    (iter, same)

/-- [nunatak::party::{nunatak::party::Party}::made]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.impl.made
  (self : party.Party) (approval : party.Approval) : Result Bool := do
  let s ← lift (Array.to_slice approval.tr)
  let s1 ← lift (Array.to_slice self.public.tr)
  let same ← engine.equal s s1
  let same1 ←
    party.Party.impl.made_loop { start := 0#usize, «end» := 3#usize }
      self.number self.secret approval.maker same
  ct.open core.core.marker.CopyBool same1

/-- [nunatak::party::{nunatak::party::Party}::maker]: loop body 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.maker_loop0_loop0.body
  (self : party.Party) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (maker : party.Maker) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Maker)
    (party.Party × party.Maker))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, maker))
  | some j =>
    let a ← Array.index_usize self.secret.pair i
    let i1 ← Array.index_usize a j
    let (a1, index_mut_back) ← Array.index_mut_usize maker.pair i
    let a2 ← Array.update a1 j i1
    let a3 := index_mut_back a2
    ok (cont (iter1, { pair := a3 }))

/-- [nunatak::party::{nunatak::party::Party}::maker]: loop 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.maker_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (maker : party.Maker) (i : Std.Usize) :
  Result (party.Party × party.Maker)
  := do
  loop
    (fun (iter1, maker1) => party.Party.maker_loop0_loop0.body self i iter1
      maker1)
    (iter, maker)

/-- [nunatak::party::{nunatak::party::Party}::maker]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.maker_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (maker : party.Maker) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party ×
    party.Maker) party.Maker)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done maker)
  | some i =>
    let (self1, maker1) ←
      party.Party.maker_loop0_loop0 { start := 0#usize, «end» := 32#usize }
        self maker i
    ok (cont (iter1, self1, maker1))

/-- [nunatak::party::{nunatak::party::Party}::maker]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.maker_loop0
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (maker : party.Maker) :
  Result party.Maker
  := do
  loop
    (fun (iter1, self1, maker1) => party.Party.maker_loop0.body iter1 self1
      maker1)
    (iter, self, maker)

/-- [nunatak::party::{nunatak::party::Party}::maker]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.maker (self : party.Party) : Result party.Maker := do
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 3#usize a
  party.Party.maker_loop0 { start := 0#usize, «end» := 3#usize } self
    { pair := a1 }

/-- [nunatak::party::formatted]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.formatted
  (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len ctx
    let i2 ← lift (UScalar.cast .U8 i1)
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 0#u8, i2 ] : Array Std.U8
        2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret ctx
    let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 message
    ok (core.result.Result.Ok ret2)

/-- [nunatak::party::{nunatak::party::Party}::approve]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.approve
  (self : party.Party) (roles : Roles) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (core.result.Result party.Approval Abort)
  := do
  let b ← Roles.valid roles
  if b
  then
    if roles.second != self.number
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let r ← party.formatted ctx message
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let m ← party.Party.maker self
        ok (core.result.Result.Ok
          {
            tr := self.public.tr,
            roles,
            formatted := val,
            released := false,
            maker := m
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          party.Approval (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::party::{nunatak::party::Party}::attempts_made]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.attempts_made (self : party.Party) : Result Std.U64 := do
  ok self.made

/-- [nunatak::party::{nunatak::party::Party}::ready]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.ready_loop.body
  (v : alloc.vec.Vec party.Batch) (v1 : alloc.vec.Vec party.NonceMark)
  (v2 : alloc.vec.Vec party.AttemptMark) (roles : Roles)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some t =>
    let am ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v2 t
    let am1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v2 t
    let am2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v2 t
    let nm ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v1 am1.nonce
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Batch) v
        am2.batch
    let b1 ← Roles.Insts.CoreCmpPartialEqRoles.eq b.roles roles
    let i ←
      lift (UScalar.cast_fromBool .Usize (((¬ am.used) && (¬ nm.spent)) && b1))
    let count1 ← count + i
    ok (cont (iter1, count1))

/-- [nunatak::party::{nunatak::party::Party}::ready]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.ready_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.Batch)
  (v1 : alloc.vec.Vec party.NonceMark) (v2 : alloc.vec.Vec party.AttemptMark)
  (roles : Roles) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => party.Party.ready_loop.body v v1 v2 roles iter1
      count1)
    (iter, count)

/-- [nunatak::party::{nunatak::party::Party}::ready]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.ready
  (self : party.Party) (roles : Roles) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.attempts
  party.Party.ready_loop { start := 0#usize, «end» := i } self.batches
    self.nonces self.attempts roles 0#usize

/-- [nunatak::party::{nunatak::party::Party}::store]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.store_loop0.body
  (batches : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (bytes : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) batches
        b
    let i ← lift (UScalar.cast_fromBool .Usize b1)
    let i1 ← 64#usize + 1#usize
    let i2 ← tags.TAG_BYTES
    let i3 ← tags.KEY_TAGS * i2
    let i4 ← i1 + i3
    let i5 ← i * i4
    let bytes1 ← bytes + i5
    ok (cont (iter1, bytes1))

/-- [nunatak::party::{nunatak::party::Party}::store]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.store_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Std.Usize)
  (batches : alloc.vec.Vec Bool) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bytes1) => party.Party.store_loop0.body batches iter1 bytes1)
    (iter, bytes)

/-- [nunatak::party::{nunatak::party::Party}::store]: loop body 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.store_loop1.body
  (v : alloc.vec.Vec party.NonceMark) (iter : core.ops.range.Range Std.Usize)
  (bytes : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some n =>
    let nm ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v n
    let i ← lift (UScalar.cast_fromBool .Usize (¬ nm.spent))
    let i1 ← 68#usize + 1#usize
    let i2 ← params.NONCE_LEN * 3#usize
    let i3 ← i2 / 8#usize
    let i4 ← i1 + i3
    let i5 ← i * i4
    let bytes1 ← bytes + i5
    ok (cont (iter1, bytes1))

/-- [nunatak::party::{nunatak::party::Party}::store]: loop 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.store_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.NonceMark)
  (bytes : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bytes1) => party.Party.store_loop1.body v iter1 bytes1)
    (iter, bytes)

/-- [nunatak::party::{nunatak::party::Party}::store]: loop body 2:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.store_loop2.body
  (attempts : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (bytes : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some t =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) attempts
        t
    let i ← lift (UScalar.cast_fromBool .Usize b)
    let i1 ← 4#usize + 4#usize
    let i2 ← params.COMMIT_LEN / 2#usize
    let i3 ← i1 + i2
    let i4 ← i3 + tags.FIELD_BYTES
    let i5 ← tags.TAG_BYTES
    let i6 ← 2#usize * i5
    let i7 ← i4 + i6
    let i8 ← i * i7
    let bytes1 ← bytes + i8
    ok (cont (iter1, bytes1))

/-- [nunatak::party::{nunatak::party::Party}::store]: loop 2:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.store_loop2
  (iter : core.ops.range.Range Std.Usize) (bytes : Std.Usize)
  (attempts : alloc.vec.Vec Bool) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bytes1) => party.Party.store_loop2.body attempts iter1 bytes1)
    (iter, bytes)

/-- [nunatak::party::{nunatak::party::Party}::store]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.store (self : party.Party) : Result Std.Usize := do
  let i ← 2#usize * 32#usize
  let i1 ← params.NONCE_LEN + params.COMMIT_LEN
  let i2 ← 2#usize * i1
  let i3 ← i2 * 3#usize
  let i4 ← i + i3
  let i5 ← 2#usize * 32#usize
  let i6 ← i4 + i5
  let i7 ← i6 + params.PK_LEN
  let i8 ← params.COMMIT_LEN * 3#usize
  let i9 ← i7 + i8
  let i10 ← i9 + keygen.SEAL
  let bytes ← i10 + 34#usize
  let i11 := alloc.vec.Vec.len self.seen
  let i12 ← 64#usize * i11
  let bytes1 ← bytes + i12
  let attempts ← party.Party.live_attempts self
  let s := alloc.vec.Vec.deref attempts
  let batches ← party.Party.live_batches self s
  let i13 := alloc.vec.Vec.len batches
  let bytes2 ←
    party.Party.store_loop0 { start := 0#usize, «end» := i13 } bytes1 batches
  let i14 := alloc.vec.Vec.len self.nonces
  let bytes3 ←
    party.Party.store_loop1 { start := 0#usize, «end» := i14 } self.nonces
      bytes2
  let i15 := alloc.vec.Vec.len attempts
  party.Party.store_loop2 { start := 0#usize, «end» := i15 } bytes3 attempts

/-- [nunatak::party::{nunatak::party::Party}::has_ready]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.has_ready_loop.body
  (v : alloc.vec.Vec party.AttemptMark) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some t =>
    let am ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v t
    let b : Bool ←
      if am.nonce = n
      then
        do
        let am1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.AttemptMark) v t
        ok (¬ am1.used)
      else ok false
    ok (cont (iter1, found || b))

/-- [nunatak::party::{nunatak::party::Party}::has_ready]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.has_ready_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.AttemptMark)
  (n : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => party.Party.has_ready_loop.body v n iter1 found1)
    (iter, found)

/-- [nunatak::party::{nunatak::party::Party}::has_ready]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.has_ready
  (self : party.Party) (n : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.attempts
  party.Party.has_ready_loop { start := 0#usize, «end» := i } self.attempts n
    false

/-- [nunatak::party::{nunatak::party::Party}::plan]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.plan_loop0.body
  (i : Std.Usize) (s : party.Secret) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.U32)
  (a : Array Std.U8 64#usize) (v2 : alloc.vec.Vec party.Batch)
  (v3 : alloc.vec.Vec party.NonceMark) (v4 : alloc.vec.Vec party.AttemptMark)
  (o : Option party.Preparing) (o1 : Option party.Signing) (i1 : Std.U64)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (roles : Roles)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (old : alloc.vec.Vec engine.OldNonce) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.OldNonce)) (alloc.vec.Vec engine.OldNonce))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done old)
  | some n =>
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v3 n
    let i2 := alloc.vec.Vec.len old
    if i2 < count
    then
      let b ← Roles.Insts.CoreCmpPartialEqRoles.eq m.roles roles
      if b
      then
        if m.spent
        then ok (cont (iter1, old))
        else
          if m.busy
          then ok (cont (iter1, old))
          else
            let b1 ←
              party.Party.has_ready
                {
                  number := i,
                  secret := s,
                  pk := v,
                  «public» := pk,
                  t0 := v1,
                  «seal» := a,
                  batches := v2,
                  nonces := v3,
                  attempts := v4,
                  preparing := o,
                  signing := o1,
                  made := i1,
                  seen := v5
                } n
            if b1
            then ok (cont (iter1, old))
            else
              let old1 ← alloc.vec.Vec.push old m.name
              ok (cont (iter1, old1))
      else ok (cont (iter1, old))
    else ok (cont (iter1, old))

/-- [nunatak::party::{nunatak::party::Party}::plan]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.plan_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (s : party.Secret)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v1 : alloc.vec.Vec Std.U32) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec party.Batch) (v3 : alloc.vec.Vec party.NonceMark)
  (v4 : alloc.vec.Vec party.AttemptMark) (o : Option party.Preparing)
  (o1 : Option party.Signing) (i1 : Std.U64)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (roles : Roles)
  (count : Std.Usize) (old : alloc.vec.Vec engine.OldNonce) :
  Result (alloc.vec.Vec engine.OldNonce)
  := do
  loop
    (fun (iter1, old1) => party.Party.plan_loop0.body i s v pk v1 a v2 v3 v4 o
      o1 i1 v5 roles count iter1 old1)
    (iter, old)

/-- [nunatak::party::{nunatak::party::Party}::plan]: loop body 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.plan_loop1.body
  (iter : core.ops.range.Range Std.Usize) (attempts : alloc.vec.Vec Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done attempts)
  | some i =>
    let attempts1 ← alloc.vec.Vec.push attempts i
    ok (cont (iter1, attempts1))

/-- [nunatak::party::{nunatak::party::Party}::plan]: loop 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.plan_loop1
  (iter : core.ops.range.Range Std.Usize) (attempts : alloc.vec.Vec Std.Usize)
  :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, attempts1) => party.Party.plan_loop1.body iter1 attempts1)
    (iter, attempts)

/-- [nunatak::party::{nunatak::party::Party}::plan]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.plan
  (self : party.Party) (roles : Roles) (count : Std.Usize) :
  Result engine.Plan
  := do
  let count1 ← if count > engine.MOST
               then ok 0#usize
               else ok count
  let i := alloc.vec.Vec.len self.nonces
  let old ←
    party.Party.plan_loop0 { start := 0#usize, «end» := i } self.number
      self.secret self.pk self.public self.t0 self.seal self.batches
      self.nonces self.attempts self.preparing self.signing self.made 
      self.seen roles count1 (alloc.vec.Vec.new engine.OldNonce)
  let i1 := alloc.vec.Vec.len old
  let fresh ← count1 - i1
  let attempts ←
    party.Party.plan_loop1 { start := 0#usize, «end» := count1 }
      (alloc.vec.Vec.new Std.Usize)
  ok { roles, fresh, old, attempts }

/-- [nunatak::party::{nunatak::party::Party}::find_nonce]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.find_nonce_loop.body
  (v : alloc.vec.Vec party.NonceMark) («name» : engine.OldNonce)
  (iter : core.ops.range.Range Std.Usize) (place : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some n =>
    let nm ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v n
    let b ← party.same_nonce nm.name «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, place))

/-- [nunatak::party::{nunatak::party::Party}::find_nonce]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.find_nonce_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.NonceMark)
  («name» : engine.OldNonce) (place : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, place1) => party.Party.find_nonce_loop.body v «name» iter1
      place1)
    (iter, place)

/-- [nunatak::party::{nunatak::party::Party}::find_nonce]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.find_nonce
  (self : party.Party) («name» : engine.OldNonce) (roles : Roles) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let i := alloc.vec.Vec.len self.nonces
  let place ←
    party.Party.find_nonce_loop { start := 0#usize, «end» := i } self.nonces
      «name» none
  let r ← core.option.Option.ok_or place Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let nm ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) self.nonces val
    let b ←
      core.cmp.PartialEq.ne.trait_default Roles.Insts.CoreCmpPartialEqRoles
        nm.roles roles
    if b
    then ok (core.result.Result.Err Abort.Order)
    else
      let nm1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceMark) self.nonces val
      let nm2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceMark) self.nonces val
      if nm1.spent || nm2.busy
      then ok (core.result.Result.Err Abort.Used)
      else ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame Abort) residual

/-- [nunatak::party::names]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.names_loop.body
  (v : alloc.vec.Vec engine.OldNonce) («name» : engine.OldNonce)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let on ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.OldNonce) v i
    let b ← party.same_nonce on «name»
    ok (cont (iter1, found || b))

/-- [nunatak::party::names]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.names_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.OldNonce)
  («name» : engine.OldNonce) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => party.names_loop.body v «name» iter1 found1)
    (iter, found)

/-- [nunatak::party::names]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.names
  (plan : engine.Plan) («name» : engine.OldNonce) : Result Bool := do
  let i := alloc.vec.Vec.len plan.old
  party.names_loop { start := 0#usize, «end» := i } plan.old «name» false

/-- [nunatak::party::{nunatak::party::Party}::named]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.named (self : party.Party) (n : Std.Usize) : Result Bool := do
  match self.preparing with
  | none => ok false
  | some p =>
    match p with
    | party.Preparing.Begun plan _ =>
      let nm ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceMark) self.nonces n
      party.names plan nm.name
    | party.Preparing.Asked plan _ =>
      let nm ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceMark) self.nonces n
      party.names plan nm.name
    | party.Preparing.Joined _ _ _ => ok false
    | party.Preparing.Running plan _ =>
      let nm ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.NonceMark) self.nonces n
      party.names plan nm.name

/-- [nunatak::party::{nunatak::party::Party}::old_rounding]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.old_rounding
  (self : party.Party) (old : engine.OldNonce) (roles : Roles)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  let r ← party.Party.find_nonce self old roles
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let nm ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) self.nonces val
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 nm.rounding
    let out1 ← alloc.vec.Vec.push out v
    ok (core.result.Result.Ok (), out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, out)

/-- [nunatak::party::{nunatak::party::Party}::old_roundings]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.old_roundings_loop.body
  (self : party.Party) (r : Roles) (v : alloc.vec.Vec engine.OldNonce)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool × Abort) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ok1, why))
  | some i =>
    if ok1
    then
      let on ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.OldNonce) v i
      let (step, out1) ← party.Party.old_rounding self on r out
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, out1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, out1, false, e))
    else ok (cont (iter1, out, false, why))

/-- [nunatak::party::{nunatak::party::Party}::old_roundings]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.old_roundings_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) (r : Roles)
  (v : alloc.vec.Vec engine.OldNonce)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) (why : Abort) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool × Abort)
  := do
  loop
    (fun (iter1, out1, ok2, why1) => party.Party.old_roundings_loop.body self r
      v iter1 out1 ok2 why1)
    (iter, out, ok1, why)

/-- [nunatak::party::{nunatak::party::Party}::old_roundings]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.old_roundings
  (self : party.Party) (plan : engine.Plan) :
  Result (core.result.Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let i := alloc.vec.Vec.len plan.old
  let (out, ok1, why) ←
    party.Party.old_roundings_loop { start := 0#usize, «end» := i } self
      plan.roles plan.old (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true
      Abort.Malformed
  let out1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) out
  if ok1
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err why)

/-- [nunatak::party::{nunatak::party::Party}::begin]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.begin
  (self : party.Party) (plan : engine.Plan) (seed : Array Std.U8 32#usize)
  (clock : Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Party)
  := do
  let b ← party.Party.batch_in_work self
  if b
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let b1 ← engine.Plan.valid plan
    if b1
    then
      if plan.roles.first != self.number
      then ok (core.result.Result.Err Abort.Order, self)
      else
        let r ← party.Party.old_roundings self plan
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i ← Roles.a plan.roles
          let a ← Array.index_usize self.secret.pair i
          let n1 ← hash.hedge seed clock a
          let s ← lift (Array.to_slice n1)
          ct.open_slice core.marker.CopyU8 s
          let message ← engine.begin plan n1
          ok (core.result.Result.Ok message,
            { self with preparing := (some (party.Preparing.Begun plan n1)) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r1, self)
    else ok (core.result.Result.Err Abort.Malformed, self)

/-- [nunatak::party::{nunatak::party::Party}::out_of_turn]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.out_of_turn
  (self : party.Party) (preparing : Option party.Preparing) :
  Result (Abort × party.Party)
  := do
  let self1 ← party.Party.end_batch { self with preparing }
  ok (Abort.Order, self1)

/-- [nunatak::party::{nunatak::party::Party}::ask]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.ask
  (self : party.Party) (answer : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Party)
  := do
  let (o, o1) := core.option.Option.take self.preparing
  match o with
  | none =>
    let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } none
    ok (core.result.Result.Err a, self1)
  | some p =>
    match p with
    | party.Preparing.Begun plan n1 =>
      let i := Slice.len answer
      let i1 ← 32#usize + engine.REQUEST_TAG
      if i != i1
      then
        let self1 ← party.Party.drop_plan { self with preparing := o1 } plan
        ok (core.result.Result.Err Abort.Malformed, self1)
      else
        let n2 := Array.repeat 32#usize 0#u8
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut n2)
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) answer
            { «end» := 32#usize }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let n21 := to_slice_mut_back s2
        let rq ← engine.request self.public.tr plan n1 n21
        let out ← alloc.vec.CloneVec.clone core.clone.CloneU8 rq
        let i2 ← Roles.a plan.roles
        let a ← Array.index_usize self.secret.pair i2
        let s3 := alloc.vec.Vec.deref rq
        let a1 ← hash.sid s3
        let a2 ← engine.request_tag a a1 true
        let s4 ← lift (Array.to_slice a2)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) answer
            { start := 32#usize }
        let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s5
        ok (core.result.Result.Ok out2,
          { self with preparing := (some (party.Preparing.Asked plan rq)) })
    | party.Preparing.Asked _ _ =>
      let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } o
      ok (core.result.Result.Err a, self1)
    | party.Preparing.Joined _ _ _ =>
      let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } o
      ok (core.result.Result.Err a, self1)
    | party.Preparing.Running _ _ =>
      let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } o
      ok (core.result.Result.Err a, self1)

/-- [nunatak::party::{nunatak::party::Party}::deal]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.deal
  (self : party.Party) (roles : Roles) (rq : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len rq
  let i1 ← 2#usize * engine.REQUEST_TAG
  if i < i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len rq
    let i3 ← 2#usize * engine.REQUEST_TAG
    let i4 ← i2 - i3
    let plain ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rq
        { «end» := i4 }
    let o ← engine.read_request self.public.tr plain
    let r ← core.option.Option.ok_or o Abort.Malformed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (plan, _, _) := val
      let b ←
        core.cmp.PartialEq.ne.trait_default Roles.Insts.CoreCmpPartialEqRoles
          plan.roles roles
      if b
      then ok (core.result.Result.Err Abort.Order)
      else
        let k ← party.Party.keys self
        let r1 ← engine.dealer k rq
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (one, two) := val1
          let s := alloc.vec.Vec.deref one
          let out ← party.put (alloc.vec.Vec.new Std.U8) s
          let s1 := alloc.vec.Vec.deref two
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
          ok (core.result.Result.Ok out1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [nunatak::party::{nunatak::party::Party}::saw]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.saw_loop.body
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (sid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v i
    let s ← lift (Array.to_slice a)
    let s1 ← lift (Array.to_slice sid)
    let b ← engine.equal s s1
    ok (cont (iter1, found || b))

/-- [nunatak::party::{nunatak::party::Party}::saw]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.saw_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (sid : Array Std.U8 64#usize)
  (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => party.Party.saw_loop.body v sid iter1 found1)
    (iter, found)

/-- [nunatak::party::{nunatak::party::Party}::saw]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.saw
  (self : party.Party) (sid : Array Std.U8 64#usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.seen
  party.Party.saw_loop { start := 0#usize, «end» := i } self.seen sid false

/-- [nunatak::party::{nunatak::party::Party}::open_batch]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.open_batch
  (self : party.Party) (plan : engine.Plan) (rq : Slice Std.U8)
  (reply : Slice Std.U8) :
  Result (core.result.Result (engine.Signer × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let (r, «at») ← party.read_u32 reply 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let length ← lift (UScalar.cast .Usize val)
    let (r1, at1) ← party.read reply «at» length
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r2 ← party.Party.old_roundings self plan
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let k ← party.Party.keys self
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) val2
        let s := alloc.vec.Vec.deref v
        let v1 ←
          alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec
            core.clone.CloneU8) s
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
            { start := at1 }
        engine.open_first k rq v1 val1 s1
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (engine.Signer × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [nunatak::party::{nunatak::party::Party}::dealt]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.dealt
  (self : party.Party) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Party)
  := do
  let (o, o1) := core.option.Option.take self.preparing
  match o with
  | none =>
    let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } none
    ok (core.result.Result.Err a, self1)
  | some p =>
    match p with
    | party.Preparing.Begun _ _ =>
      let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } o
      ok (core.result.Result.Err a, self1)
    | party.Preparing.Asked plan rq =>
      let s := alloc.vec.Vec.deref rq
      let sid ← hash.sid s
      let b ← party.Party.saw { self with preparing := o1 } sid
      if b
      then
        ok (core.result.Result.Err Abort.Used, { self with preparing := o1 })
      else
        let s1 := alloc.vec.Vec.deref rq
        let r ←
          party.Party.open_batch { self with preparing := o1 } plan s1 reply
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (signer, message) := val
          let v ← alloc.vec.Vec.push self.seen sid
          ok (core.result.Result.Ok message,
            {
              self
                with
                preparing := (some (party.Preparing.Running plan signer)),
                seen := v
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (r1, { self with preparing := o1 })
    | party.Preparing.Joined _ _ _ =>
      let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } o
      ok (core.result.Result.Err a, self1)
    | party.Preparing.Running _ _ =>
      let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } o
      ok (core.result.Result.Err a, self1)

/-- [nunatak::party::{nunatak::party::Party}::join]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.join
  (self : party.Party) (roles : Roles) (message : Slice Std.U8)
  (seed : Array Std.U8 32#usize) (clock : Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Party)
  := do
  let b ← party.Party.batch_in_work self
  if b
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let r ← engine.read_begin message
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (plan, n1) := val
      let b1 ←
        core.cmp.PartialEq.ne.trait_default Roles.Insts.CoreCmpPartialEqRoles
          plan.roles roles
      if b1
      then ok (core.result.Result.Err Abort.Order, self)
      else
        if plan.roles.second != self.number
        then ok (core.result.Result.Err Abort.Order, self)
        else
          let r1 ← party.Party.old_roundings self plan
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i ← Roles.b plan.roles
            let a ← Array.index_usize self.secret.pair i
            let n2 ← hash.hedge seed clock a
            let s ← lift (Array.to_slice n2)
            ct.open_slice core.marker.CopyU8 s
            let v ← engine.request self.public.tr plan n1 n2
            let s1 := alloc.vec.Vec.deref v
            let sid ← hash.sid s1
            let s2 ← lift (Array.to_slice n2)
            let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
            let i1 ← Roles.b plan.roles
            let a1 ← Array.index_usize self.secret.pair i1
            let a2 ← engine.request_tag a1 sid false
            let s3 ← lift (Array.to_slice a2)
            let out1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
            ok (core.result.Result.Ok out1,
              {
                self
                  with
                  preparing := (some (party.Preparing.Joined plan n1 n2))
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, self)

/-- [nunatak::party::decode_into]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.decode_into
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result ((core.result.Result Unit Abort) × (alloc.vec.Vec (Array Std.U32
    9#usize)))
  := do
  let o ← tags.decode bytes «at»
  let r ← core.option.Option.ok_or o Abort.Malformed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out1 ← alloc.vec.Vec.push out val
    ok (core.result.Result.Ok (), out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, out)

/-- [nunatak::party::attempt_tags]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.attempt_tags
  (bytes : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec party.AttemptTags) :
  Result ((core.result.Result Unit Abort) × Std.Usize × (alloc.vec.Vec
    party.AttemptTags))
  := do
  let i ← tags.TAG_BYTES
  let i1 ← 2#usize * i
  let i2 ← tags.FIELD_BYTES + i1
  let (r, at1) ← party.read bytes «at» i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let eta_tag := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut eta_tag)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) val
        { «end» := tags.FIELD_BYTES }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let o ← tags.decode val tags.FIELD_BYTES
    let r1 ← core.option.Option.ok_or o Abort.Malformed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i3 ← tags.TAG_BYTES
      let i4 ← tags.FIELD_BYTES + i3
      let o1 ← tags.decode val i4
      let r2 ← core.option.Option.ok_or o1 Abort.Malformed
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let eta_tag1 := to_slice_mut_back s2
        let out1 ←
          alloc.vec.Vec.push out
            ({ eta := eta_tag1, nonce := val1, commit := val2 } :
            party.AttemptTags)
        ok (core.result.Result.Ok (), at1, out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r3, at1, out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, at1, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, at1, out)

/-- [nunatak::party::{nunatak::party::Party}::place_of]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.place_of
  (self : party.Party) (old : engine.OldNonce) (roles : Roles)
  (places : alloc.vec.Vec Std.Usize) :
  Result ((core.result.Result Unit Abort) × (alloc.vec.Vec Std.Usize))
  := do
  let r ← party.Party.find_nonce self old roles
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let places1 ← alloc.vec.Vec.push places val
    ok (core.result.Result.Ok (), places1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, places)

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.keep_loop0.body
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) (why : Abort) (key_tags : alloc.vec.Vec (Array Std.U32 9#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Abort ×
    (alloc.vec.Vec (Array Std.U32 9#usize))) (Bool × Abort × (alloc.vec.Vec
    (Array Std.U32 9#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, why, key_tags))
  | some k =>
    if ok1
    then
      let s := alloc.vec.Vec.deref bytes
      let i ← tags.TAG_BYTES
      let i1 ← k * i
      let (step, key_tags1) ← party.decode_into s i1 key_tags
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, true, why, key_tags1))
      | core.result.Result.Err e => ok (cont (iter1, false, e, key_tags1))
    else ok (cont (iter1, false, why, key_tags))

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.keep_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (ok1 : Bool) (why : Abort) (key_tags : alloc.vec.Vec (Array Std.U32 9#usize))
  :
  Result (Bool × Abort × (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  loop
    (fun (iter1, ok2, why1, key_tags1) => party.Party.keep_loop0.body bytes
      iter1 ok2 why1 key_tags1)
    (iter, ok1, why, key_tags)

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop body 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.keep_loop1.body
  (self : party.Party) (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (party.Party × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, places))
  | some j =>
    let i := alloc.vec.Vec.len self.nonces
    let i1 ← i + j
    let places1 ← alloc.vec.Vec.push places i1
    ok (cont (iter1, places1))

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.keep_loop1
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (places : alloc.vec.Vec Std.Usize) :
  Result (party.Party × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, places1) => party.Party.keep_loop1.body self iter1 places1)
    (iter, places)

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop body 2:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.keep_loop2.body
  (self : party.Party) (r : Roles) (v : alloc.vec.Vec engine.OldNonce)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) (why : Abort)
  (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Abort ×
    (alloc.vec.Vec Std.Usize)) (Bool × Abort × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, why, places))
  | some i =>
    if ok1
    then
      let on ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.OldNonce) v i
      let (step, places1) ← party.Party.place_of self on r places
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, true, why, places1))
      | core.result.Result.Err e => ok (cont (iter1, false, e, places1))
    else ok (cont (iter1, false, why, places))

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop 2:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.keep_loop2
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) (r : Roles)
  (v : alloc.vec.Vec engine.OldNonce) (ok1 : Bool) (why : Abort)
  (places : alloc.vec.Vec Std.Usize) :
  Result (Bool × Abort × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, ok2, why1, places1) => party.Party.keep_loop2.body self r v
      iter1 ok2 why1 places1)
    (iter, ok1, why, places)

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop body 3:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.keep_loop3.body
  (bytes : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) (why : Abort) («at» : Std.Usize)
  (marks : alloc.vec.Vec party.AttemptTags) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Abort ×
    Std.Usize × (alloc.vec.Vec party.AttemptTags)) (Bool × Abort × Std.Usize ×
    (alloc.vec.Vec party.AttemptTags)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, why, «at», marks))
  | some _ =>
    if ok1
    then
      let s := alloc.vec.Vec.deref bytes
      let (step, at1, marks1) ← party.attempt_tags s «at» marks
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, true, why, at1, marks1))
      | core.result.Result.Err e => ok (cont (iter1, false, e, at1, marks1))
    else ok (cont (iter1, false, why, «at», marks))

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop 3:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.keep_loop3
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8)
  (ok1 : Bool) (why : Abort) («at» : Std.Usize)
  (marks : alloc.vec.Vec party.AttemptTags) :
  Result (Bool × Abort × Std.Usize × (alloc.vec.Vec party.AttemptTags))
  := do
  loop
    (fun (iter1, ok2, why1, at1, marks1) => party.Party.keep_loop3.body bytes
      iter1 ok2 why1 at1 marks1)
    (iter, ok1, why, «at», marks)

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop body 4:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.keep_loop4.body
  (a : Array Std.U8 64#usize) (r : Roles)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← lift (UScalar.cast .U32 j)
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v j
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
    let v3 ←
      alloc.vec.Vec.push self.nonces
        ({
           «name» := { sid := a, number := i },
           roles := r,
           rounding := v2,
           spent := false,
           busy := false
         } : party.NonceMark)
    ok (cont (iter1, { self with nonces := v3 }))

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop 4:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.keep_loop4
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (a : Array Std.U8 64#usize) (r : Roles)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.keep_loop4.body a r v iter1 self1)
    (iter, self)

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop body 5:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.keep_loop5.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (places : alloc.vec.Vec Std.Usize) (marks : alloc.vec.Vec party.AttemptTags)
  (batch : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec party.AttemptMark) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    party.AttemptMark)) (alloc.vec.Vec party.AttemptMark))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v2)
  | some t =>
    let i ← lift (UScalar.cast .U32 t)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v t
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i1
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v1 t
    let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v3
    let «at» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptTags) marks t
    let at1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptTags) marks t
    let at2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptTags) marks t
    let a := Array.repeat 3#usize 0#u8
    let v5 ←
      alloc.vec.Vec.push v2
        ({
           batch,
           number := i,
           nonce := i2,
           masked := v4,
           tags := { «at» with nonce := at1.nonce, commit := at2.commit },
           used := false,
           _fill := a
         } : party.AttemptMark)
    ok (cont (iter1, v5))

/-- [nunatak::party::{nunatak::party::Party}::keep]: loop 5:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.keep_loop5
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.AttemptMark)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (places : alloc.vec.Vec Std.Usize) (marks : alloc.vec.Vec party.AttemptTags)
  (batch : Std.Usize) :
  Result (alloc.vec.Vec party.AttemptMark)
  := do
  loop
    (fun (iter1, v3) => party.Party.keep_loop5.body v1 v2 places marks batch
      iter1 v3)
    (iter, v)

/-- [nunatak::party::{nunatak::party::Party}::keep]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.keep
  (self : party.Party) (prepared : engine.Prepared) :
  Result ((core.result.Result Unit Abort) × party.Party)
  := do
  let i := alloc.vec.Vec.len prepared.tags
  let i1 ← tags.TAG_BYTES
  let i2 ← tags.KEY_TAGS * i1
  if i < i2
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let key_tags :=
      alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) tags.KEY_TAGS
    let (ok1, why, key_tags1) ←
      party.Party.keep_loop0 { start := 0#usize, «end» := tags.KEY_TAGS }
        prepared.tags true Abort.Malformed key_tags
    let key_tags2 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 9#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) key_tags1
    let (self1, places) ←
      party.Party.keep_loop1 { start := 0#usize, «end» := prepared.plan.fresh }
        self (alloc.vec.Vec.new Std.Usize)
    let i3 := alloc.vec.Vec.len prepared.plan.old
    let (ok2, why1, places1) ←
      party.Party.keep_loop2 { start := 0#usize, «end» := i3 } self1
        prepared.plan.roles prepared.plan.old ok1 why places
    let i4 ← tags.TAG_BYTES
    let «at» ← tags.KEY_TAGS * i4
    let i5 := alloc.vec.Vec.len prepared.plan.attempts
    let marks := alloc.vec.Vec.with_capacity party.AttemptTags i5
    let i6 := alloc.vec.Vec.len prepared.plan.attempts
    let (ok3, why2, at1, marks1) ←
      party.Party.keep_loop3 { start := 0#usize, «end» := i6 } prepared.tags
        ok2 why1 «at» marks
    if ok3
    then
      let i7 := alloc.vec.Vec.len prepared.tags
      if at1 != i7
      then ok (core.result.Result.Err Abort.Malformed, self1)
      else
        let self2 ←
          party.Party.keep_loop4
            { start := 0#usize, «end» := prepared.plan.fresh } self1
            prepared.sid prepared.plan.roles prepared.rounding
        let batch := alloc.vec.Vec.len self2.batches
        let i8 := alloc.vec.Vec.len prepared.plan.attempts
        let v ←
          party.Party.keep_loop5 { start := 0#usize, «end» := i8 }
            self2.attempts prepared.plan.attempts prepared.masked places1
            marks1 batch
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            9#usize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes))) key_tags2
        let s := alloc.vec.Vec.deref v1
        let v2 ←
          alloc.slice.Slice.to_vec (core.clone.CloneArray 9#usize
            core.clone.CloneU32) s
        let v3 ←
          alloc.vec.Vec.push self2.batches
            ({
               sid := prepared.sid,
               roles := prepared.plan.roles,
               key_tags := v2
             } : party.Batch)
        ok (core.result.Result.Ok (),
          { self2 with batches := v3, attempts := v })
    else ok (core.result.Result.Err why2, self1)

/-- [nunatak::party::{nunatak::party::Party}::exchange_batch]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.exchange_batch
  (self : party.Party) (preparing : party.Preparing) (message : Slice Std.U8) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    party.Party)
  := do
  match preparing with
  | party.Preparing.Begun _ _ => ok (core.result.Result.Err Abort.Order, self)
  | party.Preparing.Asked _ _ => ok (core.result.Result.Err Abort.Order, self)
  | party.Preparing.Joined plan n1 n2 =>
    let v ← engine.request self.public.tr plan n1 n2
    let s := alloc.vec.Vec.deref v
    let sid ← hash.sid s
    let b ← party.Party.saw self sid
    if b
    then ok (core.result.Result.Err Abort.Used, self)
    else
      let r ← party.Party.old_roundings self plan
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let k ← party.Party.keys self
        let p ← engine.Plan.Insts.CoreCloneClone.clone plan
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) val
        let s1 := alloc.vec.Vec.deref v1
        let v2 ←
          alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec
            core.clone.CloneU8) s1
        let r1 ← engine.open_second k p n1 n2 v2 message
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (signer, reply) := val1
          let v3 ← alloc.vec.Vec.push self.seen sid
          let b1 ← engine.Signer.finished signer
          if b1
          then
            let r2 ← engine.Signer.prepared signer
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (r3, self1) ← party.Party.keep { self with seen := v3 } val2
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok (some reply), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r4 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                    Abort) residual
                ok (r4, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
                  residual
              ok (r3, { self with seen := v3 })
          else
            ok (core.result.Result.Ok (some reply),
              {
                self
                  with
                  preparing := (some (party.Preparing.Running plan signer)),
                  seen := v3
              })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
              residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
        ok (r1, self)
  | party.Preparing.Running plan signer =>
    let (r, signer1) ← engine.Signer.exchange signer message
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← engine.Signer.finished signer1
      if b
      then
        let r1 ← engine.Signer.prepared signer1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (r2, self1) ← party.Party.keep self val1
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok val, self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
                residual
            ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
              residual
          ok (r2, self)
      else
        ok (core.result.Result.Ok val,
          {
            self
              with
              preparing := (some (party.Preparing.Running plan signer1))
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r1, self)

/-- [nunatak::party::{nunatak::party::Party}::exchange]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.exchange
  (self : party.Party) (message : Slice Std.U8) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort) ×
    party.Party)
  := do
  let (o, o1) := core.option.Option.take self.preparing
  match o with
  | none =>
    let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } none
    ok (core.result.Result.Err a, self1)
  | some p =>
    match p with
    | party.Preparing.Begun _ _ =>
      let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } o
      ok (core.result.Result.Err a, self1)
    | party.Preparing.Asked _ _ =>
      let (a, self1) ← party.Party.out_of_turn { self with preparing := o1 } o
      ok (core.result.Result.Err a, self1)
    | party.Preparing.Joined _ _ _ =>
      let plan ← party.plan_of p
      let drops ← party.drops_plan p
      let (result, self1) ←
        party.Party.exchange_batch { self with preparing := o1 } p message
      let b ← core.result.Result.is_err result
      let self2 ←
        if b
        then if drops
             then party.Party.drop_plan self1 plan
             else ok self1
        else ok self1
      let self3 ← party.Party.forget self2
      ok (result, self3)
    | party.Preparing.Running _ _ =>
      let plan ← party.plan_of p
      let drops ← party.drops_plan p
      let (result, self1) ←
        party.Party.exchange_batch { self with preparing := o1 } p message
      let b ← core.result.Result.is_err result
      let self2 ←
        if b
        then if drops
             then party.Party.drop_plan self1 plan
             else ok self1
        else ok self1
      let self3 ← party.Party.forget self2
      ok (result, self3)

/-- [nunatak::party::{nunatak::party::Party}::awaits_reply]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.awaits_reply (self : party.Party) : Result Bool := do
  match self.preparing with
  | none => ok false
  | some p =>
    match p with
    | party.Preparing.Begun _ _ => ok true
    | party.Preparing.Asked _ _ => ok true
    | party.Preparing.Joined _ _ _ => ok true
    | party.Preparing.Running _ signer => engine.Signer.awaits_reply signer

/-- [nunatak::party::MOST_ITEMS]
    Source: 'nunatak/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak.party.MOST_ITEMS : Std.Usize := 64#usize

/-- [nunatak::party::start_name]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.start_name
  (item : party.Item) (why : Abort) :
  Result (core.result.Result ((Array Std.U8 64#usize) × Std.U32) Abort)
  := do
  match item.name with
  | none => ok (core.result.Result.Err why)
  | some «name» => ok (core.result.Result.Ok «name»)

/-- [nunatak::party::START]
    Source: 'nunatak/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak.party.START : Std.U8 := 0#u8

/-- [nunatak::party::OPEN]
    Source: 'nunatak/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak.party.OPEN : Std.U8 := 1#u8

/-- [nunatak::party::CLOSE]
    Source: 'nunatak/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak.party.CLOSE : Std.U8 := 2#u8

/-- [nunatak::party::ANSWER]
    Source: 'nunatak/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak.party.ANSWER : Std.U8 := 3#u8

/-- [nunatak::party::RELEASE]
    Source: 'nunatak/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak.party.RELEASE : Std.U8 := 4#u8

/-- [nunatak::party::REJECT]
    Source: 'nunatak/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak.party.REJECT : Std.U8 := 5#u8

/-- [nunatak::party::SKIP]
    Source: 'nunatak/src/party.rs' -/
@[global_simps, irreducible] def _root_.nunatak.party.SKIP : Std.U8 := 6#u8

/-- [nunatak::party::{nunatak::party::Party}::piece_keys]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.piece_keys
  (self : party.Party) (roles : Roles) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize) × Std.Usize)
  := do
  let own ← if roles.first = self.number
            then Roles.a roles
            else Roles.b roles
  let a ← Array.index_usize self.secret.pair own
  let i ← Roles.c roles
  let a1 ← Array.index_usize self.secret.pair i
  ok (a, a1, own)

/-- [nunatak::party::{nunatak::party::Party}::key_held]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.key_held
  (self : party.Party) (roles : Roles) : Result online.KeyHeld := do
  let (_, _, own) ← party.Party.piece_keys self roles
  let c ← Roles.c roles
  let v ← Array.index_usize self.secret.s1 own
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
  let v2 ← Array.index_usize self.secret.s2 own
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v2
  let v4 ← Array.index_usize self.secret.s1 c
  let v5 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v4
  let v6 ← Array.index_usize self.secret.s2 c
  let v7 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v6
  let v8 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.t0
  let pk ← mldsa.verify.PublicKey.Insts.CoreCloneClone.clone self.public
  ok { own1 := v1, own2 := v3, common1 := v5, common2 := v7, t0 := v8, pk }

/-- [nunatak::party::{nunatak::party::Party}::batch_held]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.batch_held
  (self : party.Party) (b : Std.Usize) : Result online.BatchHeld := do
  let batch ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Batch)
      self.batches b
  let (own, common, _) ← party.Party.piece_keys self batch.roles
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize
      core.clone.CloneU32) batch.key_tags
  let c ← tags.Chi.of own batch.sid
  let v1 ← tags.key_masks own batch.sid
  let a ← hash.online_mac_key common batch.sid
  ok
    { sid := batch.sid, key_tags := v, chi := c, key_masks := v1, mac_key := a
    }

/-- [nunatak::party::{nunatak::party::Party}::commit_xi]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.commit_xi
  (self : party.Party) (nonce : pieces.NoncePiece)
  (attempt : pieces.AttemptPiece) (rounding : Option (Slice Std.U8)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let v ← pieces.commitment self.public.a nonce attempt rounding
  let w ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) w
  let s := alloc.vec.Vec.deref v1
  let s1 := alloc.vec.Vec.deref attempt.dither2
  let b := core.option.Option.is_some rounding
  let v2 ← pieces.commit_x s s1 b
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x
  let s2 := alloc.vec.Vec.deref v3
  pieces.commit_xi s2

/-- [nunatak::party::{nunatak::party::Party}::held]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.held
  (self : party.Party) (t : Std.Usize) : Result online.Held := do
  let mark ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      party.AttemptMark) self.attempts t
  let batch ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Batch)
      self.batches mark.batch
  let nonce ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.NonceMark)
      self.nonces mark.nonce
  let (own, common, _) ← party.Party.piece_keys self batch.roles
  let n_own ← pieces.NoncePiece.expand own nonce.name.sid nonce.name.number
  let n_common ←
    pieces.NoncePiece.expand common nonce.name.sid nonce.name.number
  let a_own ← pieces.AttemptPiece.expand own batch.sid mark.number
  let a_common ← pieces.AttemptPiece.expand common batch.sid mark.number
  let eta_key ← engine.eta_key own batch.sid mark.number
  let (nonce_mask, commit_mask) ← tags.tag_masks own batch.sid mark.number
  let v ← pieces.NoncePiece.xi n_own
  let v1 ← pieces.NoncePiece.xi n_common
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 n_own.dither
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 n_common.dither
  let v4 ← alloc.vec.CloneVec.clone core.clone.CloneI32 a_own.mask
  let v5 ← alloc.vec.CloneVec.clone core.clone.CloneI32 a_common.mask
  let v6 ← alloc.vec.CloneVec.clone core.clone.CloneU8 nonce.rounding
  let v7 ← party.Party.commit_xi self n_own a_own none
  let s := alloc.vec.Vec.deref nonce.rounding
  let v8 ← party.Party.commit_xi self n_common a_common (some s)
  let v9 ← pieces.eta own batch.sid mark.number
  let v10 ← alloc.vec.CloneVec.clone core.clone.CloneU8 mark.masked
  let s1 ← lift (Array.to_slice mark.tags.eta)
  let g ← tags.field_from s1 0#usize
  ok
    {
      attempt := mark.number,
      xi := (Array.make 2#usize [ v, v1 ]),
      dither := (Array.make 2#usize [ v2, v3 ]),
      mask := (Array.make 2#usize [ v4, v5 ]),
      rounding := v6,
      xi2 := (Array.make 2#usize [ v7, v8 ]),
      eta := v9,
      masked := v10,
      eta_tag := g,
      nonce_tag := mark.tags.nonce,
      commit_tag := mark.tags.commit,
      eta_key,
      nonce_mask,
      commit_mask
    }

/-- [nunatak::party::{nunatak::party::Party}::session_batch]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.session_batch_loop.body
  (v : alloc.vec.Vec (Std.Usize × online.BatchHeld)) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        online.BatchHeld)) v i
    if i1 = b
    then ok (cont (iter1, i))
    else ok (cont (iter1, place))

/-- [nunatak::party::{nunatak::party::Party}::session_batch]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.session_batch_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × online.BatchHeld)) (b : Std.Usize)
  (place : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, place1) => party.Party.session_batch_loop.body v b iter1
      place1)
    (iter, place)

/-- [nunatak::party::{nunatak::party::Party}::session_batch]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.session_batch
  (self : party.Party) (session : party.Signing) (b : Std.Usize) :
  Result (Std.Usize × party.Signing)
  := do
  let place := alloc.vec.Vec.len session.batches
  let i := alloc.vec.Vec.len session.batches
  let place1 ←
    party.Party.session_batch_loop { start := 0#usize, «end» := i }
      session.batches b place
  let i1 := alloc.vec.Vec.len session.batches
  if place1 = i1
  then
    let bh ← party.Party.batch_held self b
    let v ← alloc.vec.Vec.push session.batches (b, bh)
    ok (place1, { session with batches := v })
  else ok (place1, session)

/-- [nunatak::party::{nunatak::party::Party}::start_one]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.start_one
  (self : party.Party) (session : party.Signing) (t : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × party.Party × party.Signing ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (am, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      party.AttemptMark) self.attempts t
  let v := index_mut_back { am with used := true }
  let am1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      party.AttemptMark) v t
  let (nm, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      party.NonceMark) self.nonces am1.nonce
  let i ← lift (core.num.U64.saturating_add self.made 1#u64)
  let v1 := index_mut_back1 { nm with busy := true }
  let am2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      party.AttemptMark) v t
  let (b, session1) ←
    party.Party.session_batch
      { self with nonces := v1, attempts := v, made := i } session am2.batch
  let (_, bh) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      online.BatchHeld)) session1.batches b
  let h ←
    party.Party.held { self with nonces := v1, attempts := v, made := i } t
  let s := alloc.vec.Vec.deref session1.formatted
  let r ← online.start session1.key bh h s
  match r with
  | core.result.Result.Ok started =>
    let (state, message) := started
    let v2 ← alloc.vec.Vec.push session1.steps (party.Step.Started t state)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ party.START ] : Array
        Std.U8 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let am3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v t
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Batch)
        self.batches am3.batch
    let s1 ← lift (Array.to_slice b1.sid)
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s1
    let am4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v t
    let a ← lift (core.num.U32.to_le_bytes am4.number)
    let s2 ← lift (Array.to_slice a)
    let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s2
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) message
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s3 := alloc.vec.Vec.deref v3
    let ret3 ← party.put ret2 s3
    let out1 ← alloc.vec.Vec.push out ret3
    ok (core.result.Result.Ok (),
      { self with nonces := v1, attempts := v, made := i },
      { session1 with steps := v2 }, out1)
  | core.result.Result.Err e =>
    let (a, self1) ←
      party.Party.drop_nonce
        { self with nonces := v1, attempts := v, made := i } t e
    ok (core.result.Result.Err a, self1, session1, out)

/-- [nunatak::party::{nunatak::party::Party}::start_set]: loop body 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.start_set_loop0_loop0.body
  (v : alloc.vec.Vec party.AttemptMark) (picked : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (free : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some p =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        picked p
    let am ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v i1
    ok (cont (iter1, free && (am.nonce != i)))

/-- [nunatak::party::{nunatak::party::Party}::start_set]: loop 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.start_set_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec party.AttemptMark)
  (picked : alloc.vec.Vec Std.Usize) (i : Std.Usize) (free : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, free1) => party.Party.start_set_loop0_loop0.body v picked i
      iter1 free1)
    (iter, free)

/-- [nunatak::party::{nunatak::party::Party}::start_set]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.start_set_loop0.body
  (i : Std.Usize) (s : party.Secret) (v : alloc.vec.Vec Std.U8)
  (pk : mldsa.verify.PublicKey) (v1 : alloc.vec.Vec Std.U32)
  (a : Array Std.U8 64#usize) (v2 : alloc.vec.Vec party.Batch)
  (v3 : alloc.vec.Vec party.NonceMark) (v4 : alloc.vec.Vec party.AttemptMark)
  (o : Option party.Preparing) (o1 : Option party.Signing) (i1 : Std.U64)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (session : party.Signing)
  (iter : core.ops.range.Range Std.Usize) (picked : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (party.Signing × (alloc.vec.Vec Std.Usize)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (session, picked))
  | some t =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v4 t
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.NonceMark) v3 a1.nonce
    let i2 := alloc.vec.Vec.len picked
    let (r, free) ←
      if i2 < session.width
      then
        if a1.used
        then ok (iter1, false)
        else
          if n.spent
          then ok (iter1, false)
          else
            if n.busy
            then ok (iter1, false)
            else
              do
              let b ←
                party.Party.named
                  {
                    number := i,
                    secret := s,
                    pk := v,
                    «public» := pk,
                    t0 := v1,
                    «seal» := a,
                    batches := v2,
                    nonces := v3,
                    attempts := v4,
                    preparing := o,
                    signing := o1,
                    made := i1,
                    seen := v5
                  } a1.nonce
              let b1 : Bool ←
                if b
                then ok false
                else
                  do
                  let b2 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      party.Batch) v2 a1.batch
                  Roles.Insts.CoreCmpPartialEqRoles.eq b2.roles session.roles
              ok (iter1, b1)
      else ok (iter1, false)
    let i3 := alloc.vec.Vec.len picked
    let free1 ←
      party.Party.start_set_loop0_loop0 { start := 0#usize, «end» := i3 } v4
        picked a1.nonce free
    if free1
    then let picked1 ← alloc.vec.Vec.push picked t
         ok (cont (r, picked1))
    else ok (cont (r, picked))

/-- [nunatak::party::{nunatak::party::Party}::start_set]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.start_set_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (s : party.Secret)
  (v : alloc.vec.Vec Std.U8) (pk : mldsa.verify.PublicKey)
  (v1 : alloc.vec.Vec Std.U32) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec party.Batch) (v3 : alloc.vec.Vec party.NonceMark)
  (v4 : alloc.vec.Vec party.AttemptMark) (o : Option party.Preparing)
  (o1 : Option party.Signing) (i1 : Std.U64)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (session : party.Signing)
  (picked : alloc.vec.Vec Std.Usize) :
  Result (party.Signing × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, picked1) => party.Party.start_set_loop0.body i s v pk v1 a v2
      v3 v4 o o1 i1 v5 session iter1 picked1)
    (iter, picked)

/-- [nunatak::party::{nunatak::party::Party}::start_set]: loop body 2:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.start_set_loop1.body
  (picked : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : party.Party) (session : party.Signing)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party ×
    party.Signing × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool × Abort)
    (party.Party × party.Signing × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, session, out, ok1, why))
  | some p =>
    if ok1
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          picked p
      let (step, self1, session1, out1) ←
        party.Party.start_one self session i out
      match step with
      | core.result.Result.Ok _ =>
        ok (cont (iter1, self1, session1, out1, true, why))
      | core.result.Result.Err e =>
        ok (cont (iter1, self1, session1, out1, false, e))
    else ok (cont (iter1, self, session, out, false, why))

/-- [nunatak::party::{nunatak::party::Party}::start_set]: loop 2:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.start_set_loop1
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (session : party.Signing) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (picked : alloc.vec.Vec Std.Usize) (ok1 : Bool) (why : Abort) :
  Result (party.Party × party.Signing × (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    × Bool × Abort)
  := do
  loop
    (fun (iter1, self1, session1, out1, ok2, why1) =>
      party.Party.start_set_loop1.body picked iter1 self1 session1 out1 ok2
      why1)
    (iter, self, session, out, ok1, why)

/-- [nunatak::party::{nunatak::party::Party}::start_set]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.start_set
  (self : party.Party) (session : party.Signing)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Std.Usize Abort) × party.Party × party.Signing ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i := alloc.vec.Vec.len self.attempts
  let (session1, picked) ←
    party.Party.start_set_loop0 { start := 0#usize, «end» := i } self.number
      self.secret self.pk self.public self.t0 self.seal self.batches
      self.nonces self.attempts self.preparing self.signing self.made 
      self.seen session (alloc.vec.Vec.new Std.Usize)
  let i1 := alloc.vec.Vec.len picked
  if i1 < session1.width
  then ok (core.result.Result.Ok 0#usize, self, session1, out)
  else
    let i2 := alloc.vec.Vec.len picked
    let (self1, session2, out1, ok1, why) ←
      party.Party.start_set_loop1 { start := 0#usize, «end» := i2 } self
        session1 out picked true Abort.Malformed
    if ok1
    then
      let i3 := alloc.vec.Vec.len picked
      ok (core.result.Result.Ok i3, self1, session2, out1)
    else ok (core.result.Result.Err why, self1, session2, out1)

/-- [nunatak::party::items_message]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.items_message_loop0.body
  (items : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done size)
  | some i =>
    let v ← Slice.index_usize items i
    let i1 := alloc.vec.Vec.len v
    let size1 ← size + i1
    ok (cont (iter1, size1))

/-- [nunatak::party::items_message]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.items_message_loop0
  (iter : core.ops.range.Range Std.Usize)
  (items : Slice (alloc.vec.Vec Std.U8)) (size : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, size1) => party.items_message_loop0.body items iter1 size1)
    (iter, size)

/-- [nunatak::party::items_message]: loop body 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.items_message_loop1.body
  (items : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize items i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak::party::items_message]: loop 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.items_message_loop1
  (iter : core.ops.range.Range Std.Usize)
  (items : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => party.items_message_loop1.body items iter1 out1)
    (iter, out)

/-- [nunatak::party::items_message]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.items_message
  (new : Bool) (items : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len items
  let size ←
    party.items_message_loop0 { start := 0#usize, «end» := i } items 5#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 size
  let i1 ← lift (UScalar.cast_fromBool .U8 new)
  let out1 ← alloc.vec.Vec.push out i1
  let i2 := Slice.len items
  let i3 ← lift (UScalar.cast .U32 i2)
  let a ← lift (core.num.U32.to_le_bytes i3)
  let s ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let i4 := Slice.len items
  party.items_message_loop1 { start := 0#usize, «end» := i4 } items out2

/-- [nunatak::party::{nunatak::party::Party}::sign]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.sign
  (self : party.Party) (roles : Roles) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (width : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Party)
  := do
  let b ← Roles.valid roles
  if b
  then
    let i ← party.MOST_ITEMS / 2#usize
    if width > i
    then ok (core.result.Result.Err Abort.Malformed, self)
    else
      if roles.first != self.number
      then ok (core.result.Result.Err Abort.Order, self)
      else
        if width = 0#usize
        then ok (core.result.Result.Err Abort.Order, self)
        else
          let self1 ← party.Party.end_session self
          let r ← party.formatted ctx message
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let kh ← party.Party.key_held self1 roles
            let items ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new
                (alloc.vec.Vec Std.U8))
            let (v, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes))) items
            let (r1, self2, session, v1) ←
              party.Party.start_set self1
                {
                  formatted := val,
                  width,
                  roles,
                  steps := (alloc.vec.Vec.new party.Step),
                  key := kh,
                  batches := (alloc.vec.Vec.new (Std.Usize × online.BatchHeld)),
                  released := false
                } v
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              if val1 = 0#usize
              then ok (core.result.Result.Err Abort.Used, self2)
              else
                let items1 := deref_mut_back v1
                let v2 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
                    items1
                let s := alloc.vec.Vec.deref v2
                let v3 ← party.items_message true s
                ok (core.result.Result.Ok v3,
                  { self2 with signing := (some session) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
              ok (r2, self2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
            ok (r1, self1)
  else ok (core.result.Result.Err Abort.Malformed, self)

/-- [nunatak::party::read_item]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.read_item
  (bytes : Slice Std.U8) («at» : Std.Usize) (from_first : Bool)
  (items : alloc.vec.Vec party.Item) :
  Result ((core.result.Result Unit Abort) × Std.Usize × (alloc.vec.Vec
    party.Item))
  := do
  let (r, at1) ← party.read bytes «at» 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let kind ← Slice.index_usize val 0#usize
    let (at2, allowed) ←
      if from_first
      then ok (at1, decide (kind <= party.CLOSE))
      else
        do
        let b : Bool ←
          if kind >= party.ANSWER
          then ok (kind <= party.SKIP)
          else ok false
        ok (at1, b)
    if allowed
    then
      if kind = party.START
      then
        let sid := Array.repeat 64#usize 0#u8
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut sid)
        let (r1, at3) ← party.read bytes at2 64#usize
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s val1
          let sid1 := to_slice_mut_back s1
          let (r2, at4) ← party.read_u32 bytes at3
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let (r3, at5) ← party.read_u32 bytes at4
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let length ← lift (UScalar.cast .Usize val3)
              let (r4, at6) ← party.read bytes at5 length
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 val4
                let items1 ←
                  alloc.vec.Vec.push items
                    ({
                       kind,
                       pos := 0#usize,
                       «name» := (some (sid1, val2)),
                       body
                     } : party.Item)
                ok (core.result.Result.Ok (), at6, items1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r5, at6, items)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r4, at5, items)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r3, at4, items)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, at3, items)
      else
        let (r1, at3) ← party.read_u32 bytes at2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let pos ← lift (UScalar.cast .Usize val1)
          let (r2, at4) ← party.read_u32 bytes at3
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let length ← lift (UScalar.cast .Usize val2)
            let (r3, at5) ← party.read bytes at4 length
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 val3
              let items1 ←
                alloc.vec.Vec.push items ({ kind, pos, «name» := none, body } :
                  party.Item)
              ok (core.result.Result.Ok (), at5, items1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r4, at5, items)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r3, at4, items)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, at3, items)
    else ok (core.result.Result.Err Abort.Malformed, at2, items)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, at1, items)

/-- [nunatak::party::read_items]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.read_items_loop.body
  (bytes : Slice Std.U8) (from_first : Bool)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (items : alloc.vec.Vec party.Item) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec party.Item) × Bool × Abort) (Std.Usize × (alloc.vec.Vec
    party.Item) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», items, ok1, why))
  | some _ =>
    if ok1
    then
      let (step, at1, items1) ← party.read_item bytes «at» from_first items
      match step with
      | core.result.Result.Ok _ => ok (cont (iter1, at1, items1, true, why))
      | core.result.Result.Err e => ok (cont (iter1, at1, items1, false, e))
    else ok (cont (iter1, «at», items, false, why))

/-- [nunatak::party::read_items]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.read_items_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (from_first : Bool) («at» : Std.Usize) (items : alloc.vec.Vec party.Item)
  (ok1 : Bool) (why : Abort) :
  Result (Std.Usize × (alloc.vec.Vec party.Item) × Bool × Abort)
  := do
  loop
    (fun (iter1, at1, items1, ok2, why1) => party.read_items_loop.body bytes
      from_first iter1 at1 items1 ok2 why1)
    (iter, «at», items, ok1, why)

/-- [nunatak::party::read_items]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.read_items
  (bytes : Slice Std.U8) (from_first : Bool) :
  Result (core.result.Result (alloc.vec.Vec party.Item) Abort)
  := do
  let i := Slice.len bytes
  if i < 5#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← Slice.index_usize bytes 0#usize
    let i2 ← lift (UScalar.cast_fromBool .U8 from_first)
    if i1 > i2
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let (r, «at») ← party.read_u32 bytes 1#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let count ← lift (UScalar.cast .Usize val)
        if count > party.MOST_ITEMS
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i3 := Slice.len bytes
          let i4 ← i3 - 5#usize
          let i5 ← i4 / 9#usize
          if count > i5
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let i6 ← Slice.index_usize bytes 0#usize
            if (from_first && (i6 = 0#u8)) && (count = 0#usize)
            then ok (core.result.Result.Err Abort.Malformed)
            else
              let (at1, items, ok1, why) ←
                party.read_items_loop { start := 0#usize, «end» := count }
                  bytes from_first «at» (alloc.vec.Vec.new party.Item) true
                  Abort.Malformed
              if ok1
              then
                let i7 := Slice.len bytes
                if at1 != i7
                then ok (core.result.Result.Err Abort.Malformed)
                else ok (core.result.Result.Ok items)
              else ok (core.result.Result.Err why)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec party.Item) (core.convert.FromSame Abort) residual

/-- [nunatak::party::in_flight]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.in_flight_loop.body
  (steps : Slice party.Step) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let s ← Slice.index_usize steps p
    match s with
    | party.Step.Started _ _ =>
      let out1 ← alloc.vec.Vec.push out (¬ false)
      ok (cont (iter1, out1))
    | party.Step.Opened _ _ =>
      let out1 ← alloc.vec.Vec.push out (¬ false)
      ok (cont (iter1, out1))
    | party.Step.Answered _ _ =>
      let out1 ← alloc.vec.Vec.push out (¬ false)
      ok (cont (iter1, out1))
    | party.Step.Done =>
      let out1 ← alloc.vec.Vec.push out (¬ true)
      ok (cont (iter1, out1))

/-- [nunatak::party::in_flight]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.in_flight_loop
  (iter : core.ops.range.Range Std.Usize) (steps : Slice party.Step)
  (out : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, out1) => party.in_flight_loop.body steps iter1 out1)
    (iter, out)

/-- [nunatak::party::in_flight]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.in_flight
  (steps : Slice party.Step) : Result (alloc.vec.Vec Bool) := do
  let i := Slice.len steps
  party.in_flight_loop { start := 0#usize, «end» := i } steps
    (alloc.vec.Vec.new Bool)

/-- [nunatak::party::answers_all]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.answers_all_loop0.body
  (items : Slice party.Item) (due : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (taken : alloc.vec.Vec Bool)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × Bool) ((alloc.vec.Vec Bool) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (taken, all))
  | some i =>
    let i1 ← Slice.index_usize items i
    let i2 := alloc.vec.Vec.len due
    let (iter2, fresh) ←
      if i1.pos < i2
      then
        do
        let b ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) due
            i1.pos
        let b1 : Bool ←
          if b
          then
            do
            let b2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
                taken i1.pos
            ok (¬ b2)
          else ok false
        ok (iter1, b1)
      else ok (iter1, false)
    if fresh
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          taken i1.pos
      let taken1 := index_mut_back true
      ok (cont (iter2, taken1, all && fresh))
    else ok (cont (iter2, taken, all && fresh))

/-- [nunatak::party::answers_all]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.answers_all_loop0
  (iter : core.ops.range.Range Std.Usize) (items : Slice party.Item)
  (due : alloc.vec.Vec Bool) (taken : alloc.vec.Vec Bool) (all : Bool) :
  Result ((alloc.vec.Vec Bool) × Bool)
  := do
  loop
    (fun (iter1, taken1, all1) => party.answers_all_loop0.body items due iter1
      taken1 all1)
    (iter, taken, all)

/-- [nunatak::party::answers_all]: loop body 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.answers_all_loop1.body
  (due : alloc.vec.Vec Bool) (taken : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some p =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) due p
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) taken p
    ok (cont (iter1, all && ((¬ b) || b1)))

/-- [nunatak::party::answers_all]: loop 1:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.answers_all_loop1
  (iter : core.ops.range.Range Std.Usize) (due : alloc.vec.Vec Bool)
  (taken : alloc.vec.Vec Bool) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => party.answers_all_loop1.body due taken iter1 all1)
    (iter, all)

/-- [nunatak::party::answers_all]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.answers_all
  (steps : Slice party.Step) (items : Slice party.Item) : Result Bool := do
  let due ← party.in_flight steps
  let i := Slice.len steps
  let taken ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := Slice.len items
  let (taken1, all) ←
    party.answers_all_loop0 { start := 0#usize, «end» := i1 } items due taken
      true
  let i2 := alloc.vec.Vec.len due
  party.answers_all_loop1 { start := 0#usize, «end» := i2 } due taken1 all

/-- [nunatak::party::take_step]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.take_step
  (session : party.Signing) (pos : Std.Usize) :
  Result ((core.result.Result party.Step Abort) × party.Signing)
  := do
  let i := alloc.vec.Vec.len session.steps
  if pos >= i
  then ok (core.result.Result.Err Abort.Order, session)
  else
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        party.Step) session.steps pos
    let (s1, s2) := core.mem.replace s party.Step.Done
    let v := index_mut_back s2
    ok (core.result.Result.Ok s1, { session with steps := v })

/-- [nunatak::party::make_item]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.make_item
  (kind : Std.U8) (pos : Std.Usize) (body : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ kind ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← lift (UScalar.cast .U32 pos)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  party.put ret1 body

/-- [nunatak::party::{nunatak::party::Party}::open_item]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.open_item
  (self : party.Party) (session : party.Signing) (pos : Std.Usize)
  (t : Std.Usize) (state : online.Started) (body : Slice Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (opened : Bool) :
  Result ((core.result.Result Unit Abort) × party.Party × party.Signing ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  let am ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      party.AttemptMark) self.attempts t
  let (b, session1) ← party.Party.session_batch self session am.batch
  let am1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      party.AttemptMark) self.attempts t
  let nm ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.NonceMark)
      self.nonces am1.nonce
  if nm.spent
  then
    let (a, self1) ← party.Party.drop_nonce self t Abort.Used
    ok (core.result.Result.Err a, self1, session1, out, opened)
  else
    let (_, bh) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        online.BatchHeld)) session1.batches b
    let r ← online.open session1.key bh state body
    match r with
    | core.result.Result.Ok s =>
      match s with
      | online.Step3.Closed close =>
        let (nm1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            party.NonceMark) self.nonces am1.nonce
        let z ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) close
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let s1 := alloc.vec.Vec.deref v
        let v1 ← party.make_item party.CLOSE pos s1
        let out1 ← alloc.vec.Vec.push out v1
        let v2 := index_mut_back { nm1 with busy := false }
        ok (core.result.Result.Ok (), { self with nonces := v2 }, session1,
          out1, opened)
      | online.Step3.Opened next message =>
        let (nm1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            party.NonceMark) self.nonces am1.nonce
        let v := index_mut_back { nm1 with spent := true }
        let (nm2, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            party.NonceMark) v am1.nonce
        let (_, index_mut_back2) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            party.Step) session1.steps pos
        let z ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) message
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z
        let s1 := alloc.vec.Vec.deref v1
        let v2 ← party.make_item party.OPEN pos s1
        let out1 ← alloc.vec.Vec.push out v2
        let v3 := index_mut_back1 { nm2 with busy := false }
        let v4 := index_mut_back2 (party.Step.Opened t next)
        ok (core.result.Result.Ok (), { self with nonces := v3 },
          { session1 with steps := v4 }, out1, true)
    | core.result.Result.Err e =>
      let (a, self1) ← party.Party.drop_nonce self t e
      ok (core.result.Result.Err a, self1, session1, out, opened)

/-- [nunatak::party::{nunatak::party::Party}::signing_item]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.signing_item
  (self : party.Party) (session : party.Signing) (item : party.Item)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (opened : Bool)
  (signature : Option (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × party.Party × party.Signing ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool × (Option (alloc.vec.Vec
    Std.U8)))
  := do
  let (r, session1) ← party.take_step session item.pos
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match item.kind with
    | 3#uscalar =>
      match val with
      | party.Step.Started t state =>
        let s := alloc.vec.Vec.deref item.body
        let (r1, self1, session2, out1, opened1) ←
          party.Party.open_item self session1 item.pos t state s out opened
        ok (r1, self1, session2, out1, opened1, signature)
      | party.Step.Opened _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
      | party.Step.Answered _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
      | party.Step.Done =>
        let (a, self1) ← party.Party.drop_step self party.Step.Done Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
    | 4#uscalar =>
      match val with
      | party.Step.Started _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
      | party.Step.Opened t state =>
        let am ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.AttemptMark) self.attempts t
        let (b, session2) ← party.Party.session_batch self session1 am.batch
        let (_, bh) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × online.BatchHeld)) session2.batches b
        let s := alloc.vec.Vec.deref item.body
        let r1 ← online.finish session2.key bh state s
        match r1 with
        | core.result.Result.Ok g =>
          if 4#u8 = party.RELEASE
          then
            let b1 := core.option.Option.is_none g
            if b1
            then
              ok (core.result.Result.Err Abort.Malformed, self, session2, out,
                opened, signature)
            else
              if 4#u8 = party.REJECT
              then
                let b2 := core.option.Option.is_some g
                if b2
                then
                  ok (core.result.Result.Err Abort.Malformed, self, session2,
                    out, opened, signature)
                else
                  let b3 := core.option.Option.is_some g
                  if b3
                  then
                    ok (core.result.Result.Ok (), self, session2, out, opened,
                      g)
                  else
                    ok (core.result.Result.Ok (), self, session2, out, opened,
                      signature)
              else
                let b2 := core.option.Option.is_some g
                if b2
                then
                  ok (core.result.Result.Ok (), self, session2, out, opened, g)
                else
                  ok (core.result.Result.Ok (), self, session2, out, opened,
                    signature)
          else
            if 4#u8 = party.REJECT
            then
              let b1 := core.option.Option.is_some g
              if b1
              then
                ok (core.result.Result.Err Abort.Malformed, self, session2,
                  out, opened, signature)
              else
                let b2 := core.option.Option.is_some g
                if b2
                then
                  ok (core.result.Result.Ok (), self, session2, out, opened, g)
                else
                  ok (core.result.Result.Ok (), self, session2, out, opened,
                    signature)
            else
              let b1 := core.option.Option.is_some g
              if b1
              then
                ok (core.result.Result.Ok (), self, session2, out, opened, g)
              else
                ok (core.result.Result.Ok (), self, session2, out, opened,
                  signature)
        | core.result.Result.Err e =>
          let (a, self1) ← party.Party.drop_nonce self t e
          ok (core.result.Result.Err a, self1, session2, out, opened,
            signature)
      | party.Step.Answered _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
      | party.Step.Done =>
        let (a, self1) ← party.Party.drop_step self party.Step.Done Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
    | 5#uscalar =>
      match val with
      | party.Step.Started _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
      | party.Step.Opened t state =>
        let am ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.AttemptMark) self.attempts t
        let (b, session2) ← party.Party.session_batch self session1 am.batch
        let (_, bh) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × online.BatchHeld)) session2.batches b
        let s := alloc.vec.Vec.deref item.body
        let r1 ← online.finish session2.key bh state s
        match r1 with
        | core.result.Result.Ok g =>
          if 5#u8 = party.RELEASE
          then
            let b1 := core.option.Option.is_none g
            if b1
            then
              ok (core.result.Result.Err Abort.Malformed, self, session2, out,
                opened, signature)
            else
              if 5#u8 = party.REJECT
              then
                let b2 := core.option.Option.is_some g
                if b2
                then
                  ok (core.result.Result.Err Abort.Malformed, self, session2,
                    out, opened, signature)
                else
                  let b3 := core.option.Option.is_some g
                  if b3
                  then
                    ok (core.result.Result.Ok (), self, session2, out, opened,
                      g)
                  else
                    ok (core.result.Result.Ok (), self, session2, out, opened,
                      signature)
              else
                let b2 := core.option.Option.is_some g
                if b2
                then
                  ok (core.result.Result.Ok (), self, session2, out, opened, g)
                else
                  ok (core.result.Result.Ok (), self, session2, out, opened,
                    signature)
          else
            if 5#u8 = party.REJECT
            then
              let b1 := core.option.Option.is_some g
              if b1
              then
                ok (core.result.Result.Err Abort.Malformed, self, session2,
                  out, opened, signature)
              else
                let b2 := core.option.Option.is_some g
                if b2
                then
                  ok (core.result.Result.Ok (), self, session2, out, opened, g)
                else
                  ok (core.result.Result.Ok (), self, session2, out, opened,
                    signature)
            else
              let b1 := core.option.Option.is_some g
              if b1
              then
                ok (core.result.Result.Ok (), self, session2, out, opened, g)
              else
                ok (core.result.Result.Ok (), self, session2, out, opened,
                  signature)
        | core.result.Result.Err e =>
          let (a, self1) ← party.Party.drop_nonce self t e
          ok (core.result.Result.Err a, self1, session2, out, opened,
            signature)
      | party.Step.Answered _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
      | party.Step.Done =>
        let (a, self1) ← party.Party.drop_step self party.Step.Done Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
    | 6#uscalar =>
      match val with
      | party.Step.Started _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
      | party.Step.Opened t state =>
        let am ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.AttemptMark) self.attempts t
        let (b, session2) ← party.Party.session_batch self session1 am.batch
        let (_, bh) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × online.BatchHeld)) session2.batches b
        let s := alloc.vec.Vec.deref item.body
        let r1 ← online.skipped session2.key bh state s
        match r1 with
        | core.result.Result.Ok _ =>
          ok (core.result.Result.Ok (), self, session2, out, opened, signature)
        | core.result.Result.Err e =>
          let (a, self1) ← party.Party.drop_nonce self t e
          ok (core.result.Result.Err a, self1, session2, out, opened,
            signature)
      | party.Step.Answered _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
      | party.Step.Done =>
        let (a, self1) ← party.Party.drop_step self party.Step.Done Abort.Order
        ok (core.result.Result.Err a, self1, session1, out, opened, signature)
    | _ =>
      let (a, self1) ← party.Party.drop_step self val Abort.Order
      ok (core.result.Result.Err a, self1, session1, out, opened, signature)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, session1, out, opened, signature)

/-- [nunatak::party::{nunatak::party::Party}::signing_step]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.signing_step_loop.body
  (items : alloc.vec.Vec party.Item) (iter : core.ops.range.Range Std.Usize)
  (self : party.Party) (session : party.Signing)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (opened : Bool)
  (signature : Option (alloc.vec.Vec Std.U8)) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party ×
    party.Signing × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool × (Option
    (alloc.vec.Vec Std.U8)) × Bool × Abort) (party.Party × party.Signing ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool × (Option (alloc.vec.Vec
    Std.U8)) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, session, out, opened, signature, ok1, why))
  | some i =>
    if ok1
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Item)
          items i
      let (step, self1, session1, out1, opened1, signature1) ←
        party.Party.signing_item self session i1 out opened signature
      match step with
      | core.result.Result.Ok _ =>
        ok (cont (iter1, self1, session1, out1, opened1, signature1, true,
          why))
      | core.result.Result.Err e =>
        ok (cont (iter1, self1, session1, out1, opened1, signature1, false, e))
    else ok (cont (iter1, self, session, out, opened, signature, false, why))

/-- [nunatak::party::{nunatak::party::Party}::signing_step]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.signing_step_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (session : party.Signing) (items : alloc.vec.Vec party.Item)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (opened : Bool)
  (signature : Option (alloc.vec.Vec Std.U8)) (ok1 : Bool) (why : Abort) :
  Result (party.Party × party.Signing × (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    × Bool × (Option (alloc.vec.Vec Std.U8)) × Bool × Abort)
  := do
  loop
    (fun (iter1, self1, session1, out1, opened1, signature1, ok2, why1) =>
      party.Party.signing_step_loop.body items iter1 self1 session1 out1
      opened1 signature1 ok2 why1)
    (iter, self, session, out, opened, signature, ok1, why)

/-- [nunatak::party::{nunatak::party::Party}::signing_step]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.signing_step
  (self : party.Party) (session : party.Signing) (reply : Slice Std.U8) :
  Result ((core.result.Result party.Signed Abort) × party.Party ×
    party.Signing)
  := do
  let r ← party.read_items reply false
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref session.steps
    let s1 := alloc.vec.Vec.deref val
    let b ← party.answers_all s s1
    if b
    then
      let i := alloc.vec.Vec.len val
      let (self1, session1, out, opened, signature, ok1, why) ←
        party.Party.signing_step_loop { start := 0#usize, «end» := i } self
          session val (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) false none
          true Abort.Malformed
      let out1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes))) out
      if ok1
      then
        match signature with
        | none =>
          if opened
          then
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes))) out1
            let b1 ← alloc.vec.Vec.is_empty Global v
            if b1
            then ok (core.result.Result.Err Abort.Used, self1, session1)
            else
              let v1 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes))) out1
              let s2 := alloc.vec.Vec.deref v1
              let v2 ← party.items_message false s2
              ok (core.result.Result.Ok (party.Signed.Send v2), self1,
                session1)
          else
            let (v, deref_mut_back) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes))) out1
            let (r1, self2, session2, v1) ←
              party.Party.start_set self1 session1 v
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let out2 := deref_mut_back v1
              let v2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes))) out2
              let b1 ← alloc.vec.Vec.is_empty Global v2
              if b1
              then ok (core.result.Result.Err Abort.Used, self2, session2)
              else
                let v3 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
                    out2
                let s2 := alloc.vec.Vec.deref v3
                let v4 ← party.items_message false s2
                ok (core.result.Result.Ok (party.Signed.Send v4), self2,
                  session2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  party.Signed (core.convert.FromSame Abort) residual
              ok (r2, self2, session2)
        | some sig =>
          ok (core.result.Result.Ok (party.Signed.Signature sig), self1,
            session1)
      else ok (core.result.Result.Err why, self1, session1)
    else ok (core.result.Result.Err Abort.Order, self, session)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        party.Signed (core.convert.FromSame Abort) residual
    ok (r1, self, session)

/-- [nunatak::party::{nunatak::party::Party}::signing]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.impl.signing
  (self : party.Party) (reply : Slice Std.U8) :
  Result ((core.result.Result party.Signed Abort) × party.Party)
  := do
  let (o, o1) := core.option.Option.take self.signing
  let r ← core.option.Option.ok_or o Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (result, self1, val1) ←
      party.Party.signing_step { self with signing := o1 } val reply
    match result with
    | core.result.Result.Ok s =>
      match s with
      | party.Signed.Send _ =>
        ok (result, { self1 with signing := (some val1) })
      | party.Signed.Signature _ =>
        let self2 ←
          party.Party.end_session { self1 with signing := (some val1) }
        let self3 ← party.Party.forget self2
        ok (result, self3)
    | core.result.Result.Err _ =>
      let self2 ← party.Party.end_session { self1 with signing := (some val1) }
      let self3 ← party.Party.forget self2
      ok (result, self3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        party.Signed (core.convert.FromSame Abort) residual
    ok (r1, { self with signing := o1 })

/-- [nunatak::party::idle]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.idle_loop.body
  (due : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (none1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none1)
  | some p =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) due p
    ok (cont (iter1, none1 && (¬ b)))

/-- [nunatak::party::idle]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.idle_loop
  (iter : core.ops.range.Range Std.Usize) (due : alloc.vec.Vec Bool)
  (none1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, none2) => party.idle_loop.body due iter1 none2)
    (iter, none1)

/-- [nunatak::party::idle]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.idle (steps : Slice party.Step) : Result Bool := do
  let due ← party.in_flight steps
  let i := alloc.vec.Vec.len due
  party.idle_loop { start := 0#usize, «end» := i } due true

/-- [nunatak::party::{nunatak::party::Party}::check_start]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.check_start
  (self : party.Party) (t : Std.Usize) (formatted : Slice Std.U8)
  (body : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let am ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      party.AttemptMark) self.attempts t
  let batch ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Batch)
      self.batches am.batch
  let (_, common, _) ← party.Party.piece_keys self batch.roles
  let a ← hash.online_mac_key common batch.sid
  let key ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) key
  let am1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      party.AttemptMark) self.attempts t
  online.check_start a1 batch.sid am1.number formatted body

/-- [nunatak::party::{nunatak::party::Party}::find_attempt]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.find_attempt_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec party.Batch)
  (v1 : alloc.vec.Vec party.AttemptMark)
  («name» : ((Array Std.U8 64#usize) × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (place : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done place)
  | some t =>
    let am ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        party.AttemptMark) v1 t
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice party.Batch) v
        am.batch
    let s ← lift (Array.to_slice b.sid)
    let (a, i1) := «name»
    let s1 ← lift (Array.to_slice a)
    let b1 ← engine.equal s s1
    if b1
    then
      let am1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          party.AttemptMark) v1 t
      if am1.number = i1
      then
        if b.roles.second = i
        then ok (cont (iter1, o))
        else ok (cont (iter1, place))
      else ok (cont (iter1, place))
    else ok (cont (iter1, place))

/-- [nunatak::party::{nunatak::party::Party}::find_attempt]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.find_attempt_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec party.Batch) (v1 : alloc.vec.Vec party.AttemptMark)
  («name» : ((Array Std.U8 64#usize) × Std.U32)) (place : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, place1) => party.Party.find_attempt_loop.body i v v1 «name»
      iter1 place1)
    (iter, place)

/-- [nunatak::party::{nunatak::party::Party}::find_attempt]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.find_attempt
  (self : party.Party) («name» : ((Array Std.U8 64#usize) × Std.U32)) :
  Result (core.result.Result Std.Usize Abort)
  := do
  let i := alloc.vec.Vec.len self.attempts
  let place ←
    party.Party.find_attempt_loop { start := 0#usize, «end» := i } self.number
      self.batches self.attempts «name» none
  core.option.Option.ok_or place Abort.Order

/-- [nunatak::party::{nunatak::party::Party}::answer_item]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.answer_item
  (self : party.Party) (session : party.Signing) (approval : party.Approval)
  (item : party.Item) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × party.Party × party.Signing ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  if session.released || approval.released
  then ok (core.result.Result.Err Abort.Order, self, session, out)
  else
    let pos := alloc.vec.Vec.len session.steps
    let r ← party.start_name item Abort.Malformed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← party.Party.find_attempt self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let am ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.AttemptMark) self.attempts val1
        let am1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.AttemptMark) self.attempts val1
        let b ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.Batch) self.batches am1.batch
        let b1 ←
          core.cmp.PartialEq.ne.trait_default Roles.Insts.CoreCmpPartialEqRoles
            b.roles session.roles
        if b1
        then ok (core.result.Result.Err Abort.Order, self, session, out)
        else
          let am2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              party.AttemptMark) self.attempts val1
          if am2.used
          then ok (core.result.Result.Err Abort.Used, self, session, out)
          else
            let nm ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                party.NonceMark) self.nonces am.nonce
            if nm.spent
            then ok (core.result.Result.Err Abort.Used, self, session, out)
            else
              let nm1 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  party.NonceMark) self.nonces am.nonce
              if nm1.busy
              then ok (core.result.Result.Err Abort.Used, self, session, out)
              else
                let b2 ← party.Party.named self am.nonce
                if b2
                then ok (core.result.Result.Err Abort.Used, self, session, out)
                else
                  let s := alloc.vec.Vec.deref session.formatted
                  let s1 := alloc.vec.Vec.deref item.body
                  let r2 ← party.Party.check_start self val1 s s1
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let (am3, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice
                        party.AttemptMark) self.attempts val1
                    let (nm2, index_mut_back1) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice party.NonceMark)
                        self.nonces am.nonce
                    let v := index_mut_back1 { nm2 with busy := true }
                    let v1 := index_mut_back { am3 with used := true }
                    let am4 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice
                        party.AttemptMark) v1 val1
                    let (b3, session1) ←
                      party.Party.session_batch
                        { self with nonces := v, attempts := v1 } session
                        am4.batch
                    let held ←
                      party.Party.held
                        { self with nonces := v, attempts := v1 } val1
                    let (_, bh) ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
                        online.BatchHeld)) session1.batches b3
                    let s2 := alloc.vec.Vec.deref session1.formatted
                    let s3 := alloc.vec.Vec.deref item.body
                    let r3 ← online.answer session1.key bh held s2 s3
                    match r3 with
                    | core.result.Result.Ok answered =>
                      let (state, message) := answered
                      let v2 ←
                        alloc.vec.Vec.push session1.steps (party.Step.Answered
                          val1 state)
                      let z ←
                        zeroize.Zeroizing.new
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (zeroize.Zeroize.Blanket
                          U8.Insts.ZeroizeDefaultIsZeroes)) message
                      let v3 ←
                        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                          (alloc.vec.Vec.Insts.ZeroizeZeroize
                          (zeroize.Zeroize.Blanket
                          U8.Insts.ZeroizeDefaultIsZeroes)) z
                      let s4 := alloc.vec.Vec.deref v3
                      let v4 ← party.make_item party.ANSWER pos s4
                      let out1 ← alloc.vec.Vec.push out v4
                      ok (core.result.Result.Ok (),
                        { self with nonces := v, attempts := v1 },
                        { session1 with steps := v2 }, out1)
                    | core.result.Result.Err e =>
                      let (a, self1) ←
                        party.Party.drop_nonce
                          { self with nonces := v, attempts := v1 } val1 e
                      ok (core.result.Result.Err a, self1, session1, out)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r3 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame Abort) residual
                    ok (r3, self, session, out)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, self, session, out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self, session, out)

/-- [nunatak::party::{nunatak::party::Party}::cosign_item]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.cosign_item
  (self : party.Party) (session : party.Signing) (approval : party.Approval)
  (item : party.Item) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit Abort) × party.Party × party.Signing ×
    party.Approval × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  if item.kind = party.START
  then
    let (r, self1, session1, out1) ←
      party.Party.answer_item self session approval item out
    ok (r, self1, session1, approval, out1)
  else
    let (r, session1) ← party.take_step session item.pos
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | party.Step.Started _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, approval, out)
      | party.Step.Opened _ _ =>
        let (a, self1) ← party.Party.drop_step self val Abort.Order
        ok (core.result.Result.Err a, self1, session1, approval, out)
      | party.Step.Answered t state =>
        let am ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.AttemptMark) self.attempts t
        let am1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.AttemptMark) self.attempts t
        let (b, session2) ← party.Party.session_batch self session1 am1.batch
        if item.kind = party.CLOSE
        then
          let (_, bh) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (Std.Usize × online.BatchHeld)) session2.batches b
          let s := alloc.vec.Vec.deref item.body
          let r1 ← online.close session2.key bh state s
          match r1 with
          | core.result.Result.Ok _ =>
            let (nm, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                party.NonceMark) self.nonces am.nonce
            let v := index_mut_back { nm with busy := false }
            ok (core.result.Result.Ok (), { self with nonces := v }, session2,
              approval, out)
          | core.result.Result.Err e =>
            let (a, self1) ← party.Party.drop_nonce self t e
            ok (core.result.Result.Err a, self1, session2, approval, out)
        else
          if item.kind != party.OPEN
          then
            let (a, self1) ← party.Party.drop_nonce self t Abort.Malformed
            ok (core.result.Result.Err a, self1, session2, approval, out)
          else
            let nm ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                party.NonceMark) self.nonces am.nonce
            if nm.spent
            then
              let (a, self1) ← party.Party.drop_nonce self t Abort.Used
              ok (core.result.Result.Err a, self1, session2, approval, out)
            else
              let (nm1, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  party.NonceMark) self.nonces am.nonce
              let v := index_mut_back { nm1 with busy := false }
              let (nm2, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  party.NonceMark) v am.nonce
              if session2.released || approval.released
              then
                let (_, bh) ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (Std.Usize × online.BatchHeld)) session2.batches b
                let s := alloc.vec.Vec.deref item.body
                let r1 ← online.skip session2.key bh state s
                match r1 with
                | core.result.Result.Ok s1 =>
                  let z ←
                    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) s1
                  let v1 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) z
                  let s2 := alloc.vec.Vec.deref v1
                  let v2 ← party.make_item party.SKIP item.pos s2
                  let out1 ← alloc.vec.Vec.push out v2
                  let v3 := index_mut_back1 { nm2 with spent := true }
                  ok (core.result.Result.Ok (), { self with nonces := v3 },
                    session2, approval, out1)
                | core.result.Result.Err e =>
                  let v1 := index_mut_back1 { nm2 with spent := true }
                  let (a, self1) ←
                    party.Party.drop_nonce { self with nonces := v1 } t e
                  ok (core.result.Result.Err a, self1, session2, approval, out)
              else
                let (_, bh) ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (Std.Usize × online.BatchHeld)) session2.batches b
                let s := alloc.vec.Vec.deref item.body
                let r1 ← online.test session2.key bh state s
                match r1 with
                | core.result.Result.Ok tested =>
                  let (pass, message) := tested
                  let (v1, b1, b2) ←
                    if pass
                    then
                      let v2 := index_mut_back1 { nm2 with spent := true }
                      ok (v2, true, true)
                    else
                      let v2 := index_mut_back1 { nm2 with spent := true }
                      ok (v2, session2.released, approval.released)
                  if pass
                  then
                    let z ←
                      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) message
                    let v2 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) z
                    let s1 := alloc.vec.Vec.deref v2
                    let v3 ← party.make_item party.RELEASE item.pos s1
                    let out1 ← alloc.vec.Vec.push out v3
                    ok (core.result.Result.Ok (), { self with nonces := v1 },
                      { session2 with released := b1 },
                      { approval with released := b2 }, out1)
                  else
                    let z ←
                      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) message
                    let v2 ←
                      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                        (alloc.vec.Vec.Insts.ZeroizeZeroize
                        (zeroize.Zeroize.Blanket
                        U8.Insts.ZeroizeDefaultIsZeroes)) z
                    let s1 := alloc.vec.Vec.deref v2
                    let v3 ← party.make_item party.REJECT item.pos s1
                    let out1 ← alloc.vec.Vec.push out v3
                    ok (core.result.Result.Ok (), { self with nonces := v1 },
                      { session2 with released := b1 },
                      { approval with released := b2 }, out1)
                | core.result.Result.Err e =>
                  let v1 := index_mut_back1 { nm2 with spent := true }
                  let (a, self1) ←
                    party.Party.drop_nonce { self with nonces := v1 } t e
                  ok (core.result.Result.Err a, self1, session2, approval, out)
      | party.Step.Done =>
        let (a, self1) ← party.Party.drop_step self party.Step.Done Abort.Order
        ok (core.result.Result.Err a, self1, session1, approval, out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self, session1, approval, out)

/-- [nunatak::party::{nunatak::party::Party}::cosign_items]: loop body 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop_body]
def _root_.nunatak.party.Party.cosign_items_loop.body
  (items : Slice party.Item) (iter : core.ops.range.Range Std.Usize)
  (self : party.Party) (session : party.Signing) (approval : party.Approval)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) (why : Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party ×
    party.Signing × party.Approval × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool × Abort) (party.Party × party.Signing × party.Approval ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool × Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, session, approval, out, ok1, why))
  | some i =>
    if ok1
    then
      let i1 ← Slice.index_usize items i
      let (step, self1, session1, approval1, out1) ←
        party.Party.cosign_item self session approval i1 out
      match step with
      | core.result.Result.Ok _ =>
        ok (cont (iter1, self1, session1, approval1, out1, true, why))
      | core.result.Result.Err e =>
        ok (cont (iter1, self1, session1, approval1, out1, false, e))
    else ok (cont (iter1, self, session, approval, out, false, why))

/-- [nunatak::party::{nunatak::party::Party}::cosign_items]: loop 0:
    Source: 'nunatak/src/party.rs' -/
@[rust_loop]
def _root_.nunatak.party.Party.cosign_items_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (session : party.Signing) (approval : party.Approval)
  (items : Slice party.Item) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (ok1 : Bool) (why : Abort) :
  Result (party.Party × party.Signing × party.Approval × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool × Abort)
  := do
  loop
    (fun (iter1, self1, session1, approval1, out1, ok2, why1) =>
      party.Party.cosign_items_loop.body items iter1 self1 session1 approval1
      out1 ok2 why1)
    (iter, self, session, approval, out, ok1, why)

/-- [nunatak::party::{nunatak::party::Party}::cosign_items]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.cosign_items
  (self : party.Party) (session : party.Signing) (approval : party.Approval)
  (items : Slice party.Item) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Party ×
    party.Signing × party.Approval)
  := do
  let i := Slice.len items
  let (self1, session1, approval1, out, ok1, why) ←
    party.Party.cosign_items_loop { start := 0#usize, «end» := i } self session
      approval items (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true
      Abort.Malformed
  let out1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) out
  if ok1
  then
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) out1
    let s := alloc.vec.Vec.deref v
    let v1 ← party.items_message false s
    ok (core.result.Result.Ok v1, self1, session1, approval1)
  else ok (core.result.Result.Err why, self1, session1, approval1)

/-- [nunatak::party::{nunatak::party::Party}::check_first]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.check_first
  (self : party.Party) (item : party.Item) (formatted : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let r ← party.start_name item Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← party.Party.find_attempt self val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref item.body
      party.Party.check_start self val1 formatted s
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Abort) residual

/-- [nunatak::party::{nunatak::party::Party}::roles_of]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.roles_of
  (self : party.Party) (items : Slice party.Item) :
  Result (core.result.Result Roles Abort)
  := do
  let o ← core.slice.Slice.first items
  match o with
  | none => ok (core.result.Result.Err Abort.Order)
  | some item =>
    let r ← party.start_name item Abort.Order
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← party.Party.find_attempt self val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let am ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.AttemptMark) self.attempts val1
        let b ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            party.Batch) self.batches am.batch
        ok (core.result.Result.Ok b.roles)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Roles (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Roles (core.convert.FromSame Abort) residual

/-- [nunatak::party::{nunatak::party::Party}::cosign_frame]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.cosign_frame
  (self : party.Party) (approval : party.Approval) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Party ×
    party.Approval)
  := do
  let b ← party.Party.impl.made self approval
  if b
  then
    let r ← party.read_items incoming true
    match r with
    | core.result.Result.Ok items =>
      let i ← Slice.index_usize incoming 0#usize
      let self1 ← if i = 1#u8
                  then party.Party.end_session self
                  else ok self
      let (o, o1) := core.option.Option.take self1.signing
      match o with
      | none =>
        let s := alloc.vec.Vec.deref items
        let r1 ← party.Party.roles_of { self1 with signing := o1 } s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i1 ← Slice.index_usize incoming 0#usize
          if i1 = 0#u8
          then
            ok (core.result.Result.Err Abort.Order,
              { self1 with signing := o1 }, approval)
          else
            let b1 ←
              core.cmp.PartialEq.ne.trait_default
                Roles.Insts.CoreCmpPartialEqRoles val approval.roles
            if b1
            then
              ok (core.result.Result.Err Abort.Order,
                { self1 with signing := o1 }, approval)
            else
              let i2 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  party.Item) items 0#usize
              let s1 := alloc.vec.Vec.deref approval.formatted
              let r2 ←
                party.Party.check_first { self1 with signing := o1 } i2 s1
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let v ←
                  alloc.vec.CloneVec.clone core.clone.CloneU8
                    approval.formatted
                let kh ← party.Party.key_held { self1 with signing := o1 } val
                let s2 := alloc.vec.Vec.deref items
                let (result, self2, session, approval1) ←
                  party.Party.cosign_items { self1 with signing := o1 }
                    {
                      formatted := v,
                      width := 0#usize,
                      roles := val,
                      steps := (alloc.vec.Vec.new party.Step),
                      key := kh,
                      batches :=
                        (alloc.vec.Vec.new (Std.Usize × online.BatchHeld)),
                      released := false
                    } approval s2
                let (b2, «over») ←
                  if session.released
                  then
                    do
                    let s3 := alloc.vec.Vec.deref session.steps
                    let over1 ← party.idle s3
                    ok (true, over1)
                  else ok (false, false)
                let b3 ← core.result.Result.is_err result
                if b3
                then
                  let self3 ←
                    party.Party.end_session
                      {
                        self2
                          with
                          signing := (some { session with released := b2 })
                      }
                  ok (result, self3, approval1)
                else
                  if «over»
                  then
                    let self3 ←
                      party.Party.end_session
                        {
                          self2
                            with
                            signing := (some { session with released := b2 })
                        }
                    ok (result, self3, approval1)
                  else
                    ok (result,
                      {
                        self2
                          with
                          signing := (some { session with released := b2 })
                      }, approval1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let result ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort)
                    residual
                ok (result, { self1 with signing := o1 }, approval)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let result ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
          ok (result, { self1 with signing := o1 }, approval)
      | some s =>
        let b1 ← Roles.Insts.CoreCmpPartialEqRoles.eq s.roles approval.roles
        if b1
        then
          let s1 := alloc.vec.Vec.deref s.formatted
          let s2 := alloc.vec.Vec.deref approval.formatted
          let b2 ← engine.equal s1 s2
          if b2
          then
            let s3 := alloc.vec.Vec.deref items
            let (result, self2, session, approval1) ←
              party.Party.cosign_items { self1 with signing := o1 } s approval
                s3
            let (b3, «over») ←
              if session.released
              then
                do
                let s4 := alloc.vec.Vec.deref session.steps
                let over1 ← party.idle s4
                ok (true, over1)
              else ok (false, false)
            let b4 ← core.result.Result.is_err result
            if b4
            then
              let self3 ←
                party.Party.end_session
                  {
                    self2
                      with
                      signing := (some { session with released := b3 })
                  }
              ok (result, self3, approval1)
            else
              if «over»
              then
                let self3 ←
                  party.Party.end_session
                    {
                      self2
                        with
                        signing := (some { session with released := b3 })
                    }
                ok (result, self3, approval1)
              else
                ok (result,
                  {
                    self2
                      with
                      signing := (some { session with released := b3 })
                  }, approval1)
          else
            let self2 ← party.Party.end_session { self1 with signing := o }
            ok (core.result.Result.Err Abort.Order, self2, approval)
        else
          let self2 ← party.Party.end_session { self1 with signing := o }
          ok (core.result.Result.Err Abort.Order, self2, approval)
    | core.result.Result.Err e =>
      let self1 ← party.Party.end_session self
      ok (core.result.Result.Err e, self1, approval)
  else
    let self1 ← party.Party.end_session self
    ok (core.result.Result.Err Abort.Order, self1, approval)

/-- [nunatak::party::{nunatak::party::Party}::cosign]:
    Source: 'nunatak/src/party.rs' -/
def _root_.nunatak.party.Party.cosign
  (self : party.Party) (approval : party.Approval) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Party ×
    party.Approval)
  := do
  let (result, self1, approval1) ←
    party.Party.cosign_frame self approval incoming
  let self2 ← party.Party.forget self1
  ok (result, self2, approval1)

/-- Trait implementation: [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Party}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.Party.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.Party := {
  drop := party.Party.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::Batch}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.Batch.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.Batch := {
  drop := party.Batch.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::NonceMark}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.NonceMark.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.NonceMark
  := {
  drop := party.NonceMark.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::AttemptMark}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.AttemptMark.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  party.AttemptMark := {
  drop := party.AttemptMark.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::party::{impl core::ops::drop::Drop for nunatak::party::AttemptTags}]
    Source: 'nunatak/src/party.rs' -/
@[reducible]
def _root_.nunatak.party.AttemptTags.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  party.AttemptTags := {
  drop := party.AttemptTags.Insts.CoreOpsDropDrop.drop
}

end nunatak
