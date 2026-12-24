-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.Certificate
import Rust.Nilas.Funs.Challenge
import Rust.Nilas.Funs.Commit
import Rust.Nilas.Funs.CoreSrcSliceCmp
import Rust.Nilas.Funs.Draw
import Rust.Nilas.Funs.Ledger
import Rust.Nilas.Funs.List
import Rust.Nilas.Funs.Suite
import Rust.Nilas.Funs.Vector
import Rust.Nilas.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::party::STACK]
    Source: 'nilas/src/party.rs' -/
@[global_simps, irreducible] def _root_.nilas.party.STACK : Std.Usize := 131072#usize

/-- [nilas::party::{impl core::ops::drop::Drop for nilas::party::Secret}::drop]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Secret.Insts.CoreOpsDropDrop.drop
  (self : party.Secret) : Result party.Secret := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) self.s1
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.hedge
  ok { s1 := a, hedge := a1 }

/-- Trait implementation: [nilas::party::{impl core::ops::drop::Drop for nilas::party::Secret}]
    Source: 'nilas/src/party.rs' -/
@[reducible]
def _root_.nilas.party.Secret.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.Secret := {
  drop := party.Secret.Insts.CoreOpsDropDrop.drop
}

/-- [nilas::party::{impl core::ops::drop::Drop for nilas::party::Hidden}::drop]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Hidden.Insts.CoreOpsDropDrop.drop
  (self : party.Hidden) : Result party.Hidden := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self
  ok a

/-- Trait implementation: [nilas::party::{impl core::ops::drop::Drop for nilas::party::Hidden}]
    Source: 'nilas/src/party.rs' -/
@[reducible]
def _root_.nilas.party.Hidden.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.Hidden := {
  drop := party.Hidden.Insts.CoreOpsDropDrop.drop
}

/-- [nilas::party::{impl core::ops::drop::Drop for nilas::party::Mask}::drop]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Mask.Insts.CoreOpsDropDrop.drop
  (self : party.Mask) : Result party.Mask := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) self
  ok a

/-- Trait implementation: [nilas::party::{impl core::ops::drop::Drop for nilas::party::Mask}]
    Source: 'nilas/src/party.rs' -/
@[reducible]
def _root_.nilas.party.Mask.Insts.CoreOpsDropDrop : core.ops.drop.Drop party.Mask := {
  drop := party.Mask.Insts.CoreOpsDropDrop.drop
}

/-- [nilas::party::terms_of]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.terms_of
  (request : Slice Std.U8) :
  Result (core.result.Result certificate.Terms Abort)
  := do
  let r ← certificate.Terms.decode request 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (terms, _) := val
    ok (core.result.Result.Ok terms)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      certificate.Terms (core.convert.FromSame Abort) residual

/-- [nilas::party::signers_of]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.signers_of
  (group : list.Group) (request : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← certificate.Terms.decode request 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, «end») := val
    let i := Slice.len request
    let i1 ← i - «end»
    if i1 < group.list.t
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i2 ← «end» + group.list.t
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
          { start := «end», «end» := i2 }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ok (core.result.Result.Ok v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [nilas::party::message_of]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.message_of
  (group : list.Group) (request : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let i ← 64#usize * group.list.t
  let i1 ← 32#usize + i
  let i2 ← vector.packed_len suite.K group.row.w_bits
  let «at» ← i1 + i2
  let i3 := Slice.len request
  if i3 <= «at»
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i4 := Slice.len request
    let i5 ← i4 - «at»
    let i6 ← i5 - 1#usize
    let i7 ← Slice.index_usize request «at»
    let i8 ← lift (UScalar.cast .Usize i7)
    if i6 < i8
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i9 ← «at» + 1#usize
      let i10 ← Slice.index_usize request «at»
      let i11 ← lift (UScalar.cast .Usize i10)
      let «end» ← i9 + i11
      let i12 ← «at» + 1#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
          { start := i12, «end» }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := «end» }
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      ok (core.result.Result.Ok (v, v1))

/-- [nilas::party::{nilas::party::Offer}::new]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Offer.new
  (group : list.Group) (party1 : Std.U8) (seed : Array Std.U8 64#usize)
  (lasting : Array Std.U8 64#usize) :
  Result (core.result.Result (party.Offer × (alloc.vec.Vec Std.U8)) Abort)
  := do
  if party1 = 0#u8
  then ok (core.result.Result.Err Abort.SignerSet)
  else
    let i ← lift (UScalar.cast .Usize party1)
    if i > group.list.n
    then ok (core.result.Result.Err Abort.SignerSet)
    else
      let input := alloc.vec.Vec.with_capacity Std.U8 193#usize
      let s ← lift (Array.to_slice seed)
      let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
      let s1 ← lift (Array.to_slice lasting)
      let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s1
      let s2 ← lift (Array.to_slice group.list.hash)
      let input3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input2 s2
      let input4 ← alloc.vec.Vec.push input3 party1
      let first ← draw.length group.row.s1 suite.L
      let s3 ← lift (Array.to_slice suite.DRAW_SHARE)
      let s4 := alloc.vec.Vec.deref input4
      let i1 ← 112#usize + first
      let i2 ← draw.length group.row.s2 suite.K
      let i3 ← i1 + i2
      let bytes ← hash.g s3 s4 i3
      let s5 := alloc.vec.Vec.deref bytes
      let a ← commit.opening_from s5 0#usize
      let a1 := Array.repeat 256#usize 0#i32
      let a2 := Array.repeat 5#usize a1
      let a3 := Array.repeat 64#usize 0#u8
      let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
      let s7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          bytes { start := 48#usize, «end» := 112#usize }
      let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
      let a4 := Array.repeat 256#usize 0#i32
      let s21 := Array.repeat 6#usize a4
      let s9 := alloc.vec.Vec.deref bytes
      let (s10, to_slice_mut_back1) ← lift (Array.to_slice_mut a2)
      let s11 ← draw.vector s9 112#usize group.row.s1 s10 suite.L
      let s12 := alloc.vec.Vec.deref bytes
      let i4 ← 112#usize + first
      let (s13, to_slice_mut_back2) ← lift (Array.to_slice_mut s21)
      let s14 ← draw.vector s12 i4 group.row.s2 s13 suite.K
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) input4
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) bytes
      let a5 := to_slice_mut_back1 s11
      let s22 := to_slice_mut_back2 s14
      let t ← vector.image group.basis.a a5 s22
      let s15 ← lift (Array.to_slice suite.SHARE)
      let s16 ← lift (Array.to_slice a)
      let (digest, body) ← commit.pad_mod_q s15 group.list.hash party1 s16
      let body1 ← vector.add_rotated body t 0#u16
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))
          s22
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
          t
      let i5 ← vector.packed_len suite.K vector.Q_BITS
      let i6 ← 64#usize + i5
      let reply := alloc.vec.Vec.with_capacity Std.U8 i6
      let s17 ← lift (Array.to_slice digest)
      let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s17
      let s18 ← lift (Array.to_slice body1)
      let reply2 ← vector.put_polys reply1 s18 suite.K vector.Q_BITS
      let a6 := to_slice_mut_back s8
      let a7 ←
        ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) digest
      ok (core.result.Result.Ok
        ({
           list := group.list.hash,
           rho := group.basis.rho,
           party := party1,
           secret := { s1 := a5, hedge := a6 },
           opening := a,
           digest := a7
         }, reply2))

/-- [nilas::party::{nilas::party::Offer}::open]: loop body 0:
    Source: 'nilas/src/party.rs' -/
@[rust_loop_body]
def _root_.nilas.party.Offer.open_loop.body
  (turn : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (secret : party.Secret) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Secret)
    party.Secret)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done secret)
  | some i =>
    let a ← Array.index_usize secret.s1 i
    let a1 ← vector.rotate_short a turn
    let a2 ← Array.update secret.s1 i a1
    ok (cont (iter1, { secret with s1 := a2 }))

/-- [nilas::party::{nilas::party::Offer}::open]: loop 0:
    Source: 'nilas/src/party.rs' -/
@[rust_loop]
def _root_.nilas.party.Offer.open_loop
  (iter : core.ops.range.Range Std.Usize) (turn : Std.U16)
  (secret : party.Secret) :
  Result party.Secret
  := do
  loop
    (fun (iter1, secret1) => party.Offer.open_loop.body turn iter1 secret1)
    (iter, secret)

/-- [nilas::party::{nilas::party::Offer}::open]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Offer.open
  (self : party.Offer) (group : list.Group) (request : Slice Std.U8)
  (terms : certificate.Terms) :
  Result (core.result.Result (party.Opened × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 group.list.hash
      self.list
  if b
  then ok (core.result.Result.Err Abort.List)
  else
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        group.basis.rho self.rho
    if b1
    then ok (core.result.Result.Err Abort.List)
    else
      let r ← certificate.Terms.decode request 0#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (asked, «end») := val
        let b2 ←
          core.cmp.PartialEq.ne.trait_default
            certificate.Terms.Insts.CoreCmpPartialEqTerms asked terms
        if b2
        then ok (core.result.Result.Err Abort.Disagreement)
        else
          let request1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
              { start := «end» }
          let i := Slice.len request1
          let i1 ← 65#usize * group.list.t
          let i2 ← i1 + 32#usize
          let i3 ← vector.packed_len suite.K vector.Q_BITS
          let i4 ← i2 + i3
          if i != i4
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let signers ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request1
                { «end» := group.list.t }
            let i5 ← 65#usize * group.list.t
            let digests ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request1
                { start := group.list.t, «end» := i5 }
            let i6 ← 65#usize * group.list.t
            let salt ← commit.salt_from request1 i6
            let i7 ← 65#usize * group.list.t
            let i8 ← i7 + 32#usize
            let sum ← vector.get_vector request1 i8 vector.Q_BITS
            let s ← lift (Array.to_slice sum)
            let b3 ← vector.below_q s suite.K
            if b3
            then
              let o ← list.place_of signers self.party
              match o with
              | none => ok (core.result.Result.Err Abort.SignerSet)
              | some place =>
                let b4 ← list.List.rising group.list signers
                if b4
                then
                  let i9 ← 64#usize * place
                  let b5 ← commit.digest_at digests i9 self.digest
                  if b5
                  then
                    let b6 ← certificate.Terms.fit terms group.list
                    if b6
                    then
                      let s1 ← lift (Array.to_slice suite.KEY)
                      let v ← certificate.Terms.encode terms
                      let s2 := alloc.vec.Vec.deref v
                      let kid ←
                        commit.key_id s1 group.list.hash signers digests salt
                          s2
                      let s3 ← lift (Array.to_slice suite.TURN)
                      let v1 ← commit.turns s3 kid group.list.t
                      let turn ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice Std.U16) v1
                          place
                      let secret ←
                        party.Offer.open_loop
                          { start := 0#usize, «end» := suite.L } turn
                          self.secret
                      let v2 ←
                        alloc.slice.Slice.to_vec core.clone.CloneU8 signers
                      let v3 ←
                        alloc.slice.Slice.to_vec core.clone.CloneU8 digests
                      let t ←
                        certificate.Terms.Insts.CoreCloneClone.clone terms
                      let s4 ← lift (Array.to_slice self.opening)
                      let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
                      ok (core.result.Result.Ok
                        ({
                           share :=
                             {
                               list := self.list,
                               rho := self.rho,
                               signers := v2,
                               place,
                               kid,
                               secret,
                               made := 0#u32
                             },
                           digests := v3,
                           sum,
                           terms := t
                         }, v4))
                    else ok (core.result.Result.Err Abort.Terms)
                  else ok (core.result.Result.Err Abort.OwnCommitment)
                else ok (core.result.Result.Err Abort.SignerSet)
            else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (party.Opened × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual

/-- [nilas::party::commit]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.commit
  (share : party.Share) (group : list.Group) (seed : Array Std.U8 64#usize) :
  Result ((core.result.Result (party.Nonce × (alloc.vec.Vec Std.U8)) Abort) ×
    party.Share)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 group.list.hash
      share.list
  if b
  then ok (core.result.Result.Err Abort.List, share)
  else
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        group.basis.rho share.rho
    if b1
    then ok (core.result.Result.Err Abort.List, share)
    else
      if share.made >= group.row.cap
      then ok (core.result.Result.Err Abort.Budget, share)
      else
        let input := alloc.vec.Vec.with_capacity Std.U8 196#usize
        let s ← lift (Array.to_slice seed)
        let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
        let s1 ← lift (Array.to_slice share.secret.hedge)
        let input2 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s1
        let s2 ← lift (Array.to_slice share.kid)
        let input3 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input2 s2
        let a ← lift (core.num.U32.to_le_bytes share.made)
        let s3 ← lift (Array.to_slice a)
        let input4 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input3 s3
        let i ← share.made + 1#u32
        let first ← draw.length group.row.y1 suite.L
        let s4 ← lift (Array.to_slice suite.DRAW_NONCE)
        let s5 := alloc.vec.Vec.deref input4
        let i1 ← 48#usize + first
        let i2 ← draw.length group.row.y2 suite.K
        let i3 ← i1 + i2
        let bytes ← hash.g s4 s5 i3
        let s6 := alloc.vec.Vec.deref bytes
        let a1 ← commit.opening_from s6 0#usize
        let a2 := Array.repeat 256#usize 0#i32
        let a3 := Array.repeat 5#usize a2
        let a4 := Array.repeat 256#usize 0#i32
        let y2 := Array.repeat 6#usize a4
        let s7 := alloc.vec.Vec.deref bytes
        let (s8, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
        let s9 ← draw.vector s7 48#usize group.row.y1 s8 suite.L
        let s10 := alloc.vec.Vec.deref bytes
        let i4 ← 48#usize + first
        let (s11, to_slice_mut_back1) ← lift (Array.to_slice_mut y2)
        let s12 ← draw.vector s10 i4 group.row.y2 s11 suite.K
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) input4
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) bytes
        let a5 := to_slice_mut_back s9
        let y21 := to_slice_mut_back1 s12
        let w ← vector.image group.basis.a a5 y21
        let rounded ← vector.enc_vector w group.row.w_bits
        let s13 ← lift (Array.to_slice suite.NONCE)
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            share.signers share.place
        let s14 ← lift (Array.to_slice a1)
        let (digest, body) ←
          commit.pad_bits s13 share.kid i5 s14 group.row.w_bits
        let body1 ← vector.add_rotated_bits body rounded 0#u16 group.row.w_bits
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            I32.Insts.ZeroizeDefaultIsZeroes)) y21
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) w
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) rounded
        let i6 ← vector.packed_len suite.K group.row.w_bits
        let i7 ← 64#usize + i6
        let reply := alloc.vec.Vec.with_capacity Std.U8 i7
        let s15 ← lift (Array.to_slice digest)
        let reply1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s15
        let s16 ← lift (Array.to_slice body1)
        let reply2 ← vector.put_polys reply1 s16 suite.K group.row.w_bits
        let a6 ←
          ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8)
            digest
        ok (core.result.Result.Ok
          ({
             kid := share.kid,
             place := share.place,
             y := a5,
             opening := a1,
             digest := a6
           }, reply2), { share with made := i })

/-- [nilas::party::{nilas::party::Opened}::kid]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Opened.kid
  (self : party.Opened) : Result (Array Std.U8 64#usize) := do
  ok self.share.kid

/-- [nilas::party::{nilas::party::Opened}::commit]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Opened.commit
  (self : party.Opened) (group : list.Group) (seed : Array Std.U8 64#usize) :
  Result ((core.result.Result (party.Nonce × (alloc.vec.Vec Std.U8)) Abort) ×
    party.Opened)
  := do
  let (r, s) ← party.commit self.share group seed
  ok (r, { self with share := s })

/-- [nilas::party::{nilas::party::Opened}::accepts]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Opened.accepts
  (self : party.Opened) (group : list.Group) (place : Std.Usize)
  (opening : Slice Std.U8) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.share.signers
  if place >= i
  then ok false
  else
    let i1 := Slice.len opening
    if i1 != 48#usize
    then ok false
    else
      let s ← lift (Array.to_slice suite.SHARE)
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          self.share.signers place
      let (digest, _) ← commit.pad_mod_q s group.list.hash i2 opening
      let s1 := alloc.vec.Vec.deref self.digests
      let i3 ← 64#usize * place
      commit.digest_at s1 i3 digest

/-- [nilas::party::{nilas::party::Opened}::finish]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Opened.finish
  (self : party.Opened) (group : list.Group) (request : Slice Std.U8) :
  Result (core.result.Result (party.Signer × party.Statement) Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 group.list.hash
      self.share.list
  if b
  then ok (core.result.Result.Err Abort.List)
  else
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        group.basis.rho self.share.rho
    if b1
    then ok (core.result.Result.Err Abort.List)
    else
      let t := alloc.vec.Vec.len self.share.signers
      let i := Slice.len request
      let i1 ← 48#usize * t
      if i != i1
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let s ← lift (Array.to_slice suite.TURN)
        let r ← commit.turns s self.share.kid t
        let s1 ← lift (Array.to_slice suite.SHARE)
        let s2 := alloc.vec.Vec.deref self.share.signers
        let s3 := alloc.vec.Vec.deref self.digests
        let s4 := alloc.vec.Vec.deref r
        let opened ←
          commit.open_sum s1 group.list.hash s2 s3 request s4 self.sum
        match opened with
        | none => ok (core.result.Result.Err Abort.Opening)
        | some key =>
          let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 suite.PK_LEN
          let (s5, _) ← lift (Array.to_slice_mut key)
          let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
          let (_, s7) ← mldsa.sign.split_public suite.SET group.basis.rho s5 s6
          let s8 := alloc.vec.Vec.deref self.share.signers
          let pk1 := deref_mut_back s7
          let s9 := alloc.vec.Vec.deref pk1
          let bytes ← certificate.statement group.list s8 s9 self.terms
          let party1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
              self.share.signers self.share.place
          let s10 := alloc.vec.Vec.deref pk1
          let a ← challenge.key_hash s10
          let l ← ledger.Ledger.empty
          ok (core.result.Result.Ok
            ({
               share := self.share,
               tr := a,
               revealed := 0#u32,
               answered := 0#u32,
               ledger := l
             }, { party := party1, bytes }))

/-- [nilas::party::{nilas::party::Statement}::bytes]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Statement.impl.bytes
  (self : party.Statement) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.bytes)

/-- [nilas::party::{nilas::party::Statement}::load]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Statement.load
  (group : list.Group) (party1 : Std.U8) (bytes : Slice Std.U8) :
  Result (core.result.Result party.Statement Abort)
  := do
  let i ← 65#usize + group.list.t
  let i1 ← i + suite.PK_LEN
  let r ← certificate.Terms.decode bytes i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (terms, «end») := val
    let i2 := Slice.len bytes
    if «end» != i2
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i3 ← Slice.index_usize bytes 64#usize
      let i4 ← lift (UScalar.cast .Usize i3)
      if i4 != group.list.t
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let b ← commit.digest_at bytes 0#usize group.list.hash
        if b
        then
          let i5 ← 65#usize + group.list.t
          let a ← commit.salt_from bytes i5
          let b1 ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a
              group.basis.rho
          if b1
          then ok (core.result.Result.Err Abort.List)
          else
            let i6 ← 65#usize + group.list.t
            let signers ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                { start := 65#usize, «end» := i6 }
            let o ← list.place_of signers party1
            let b2 := core.option.Option.is_none o
            if b2
            then ok (core.result.Result.Err Abort.SignerSet)
            else
              let b3 ← list.List.rising group.list signers
              if b3
              then
                let b4 ← certificate.Terms.fit terms group.list
                if b4
                then
                  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
                  ok (core.result.Result.Ok { party := party1, bytes := v })
                else ok (core.result.Result.Err Abort.Terms)
              else ok (core.result.Result.Err Abort.SignerSet)
        else ok (core.result.Result.Err Abort.List)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      party.Statement (core.convert.FromSame Abort) residual

/-- [nilas::party::{nilas::party::Statement}::vouch]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Statement.vouch
  (self : party.Statement) (group : list.Group)
  (identity : certificate.Identity) (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let s := alloc.vec.Vec.deref self.bytes
  let b ← commit.digest_at s 0#usize group.list.hash
  if b
  then
    let s1 ← list.List.key group.list self.party
    let s2 ← certificate.Identity.public_key identity
    let b1 ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s1 s2
    if b1
    then ok (core.result.Result.Err Abort.Identity)
    else
      let s3 ← lift (Array.to_slice suite.VOUCH)
      let s4 := alloc.vec.Vec.deref self.bytes
      certificate.Identity.sign_any identity s3 s4 rnd
  else ok (core.result.Result.Err Abort.List)

/-- [nilas::party::{nilas::party::Bound}::accepts]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Bound.accepts
  (self : party.Bound) (group : list.Group) (signer : party.Signer)
  (place : Std.Usize) (opening : Slice Std.U8) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len signer.share.signers
  if place >= i
  then ok false
  else
    let i1 ← 64#usize * place
    let i2 := alloc.vec.Vec.len self.digests
    if i1 >= i2
    then ok false
    else
      let i3 := Slice.len opening
      if i3 != 48#usize
      then ok false
      else
        let s ← lift (Array.to_slice suite.NONCE)
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            signer.share.signers place
        let (digest, _) ←
          commit.pad_bits s self.kid i4 opening group.row.w_bits
        let s1 := alloc.vec.Vec.deref self.digests
        let i5 ← 64#usize * place
        commit.digest_at s1 i5 digest

/-- [nilas::party::response]: loop body 0:
    Source: 'nilas/src/party.rs' -/
@[rust_loop_body]
def _root_.nilas.party.response_loop.body
  (cs : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (z : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let i ← Array.index_usize z j
    let i1 ← Array.index_usize cs j
    let i2 ← lift (core.num.I32.wrapping_add i i1)
    let a ← Array.update z j i2
    ok (cont (iter1, a))

/-- [nilas::party::response]: loop 0:
    Source: 'nilas/src/party.rs' -/
@[rust_loop]
def _root_.nilas.party.response_loop
  (iter : core.ops.range.Range Std.Usize) (z : Array Std.I32 256#usize)
  (cs : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, z1) => party.response_loop.body cs iter1 z1)
    (iter, z)

/-- [nilas::party::response]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.response
  (y : Array Std.I32 256#usize) (g : Std.U16) (c : Array Std.U32 256#usize)
  (s : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  let z ← vector.rotate_short y g
  let cs ← mldsa.ring.challenge_times c s
  let z1 ← party.response_loop { start := 0#usize, «end» := 256#usize } z cs
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) cs
  ok z1

/-- [nilas::party::{nilas::party::Signer}::kid]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Signer.kid
  (self : party.Signer) : Result (Array Std.U8 64#usize) := do
  ok self.share.kid

/-- [nilas::party::{nilas::party::Signer}::owns]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Signer.owns
  (self : party.Signer) (kid : Array Std.U8 64#usize) (place : Std.Usize) :
  Result Bool
  := do
  let s ← lift (Array.to_slice kid)
  let b ← commit.digest_at s 0#usize self.share.kid
  if b
  then ok (place = self.share.place)
  else ok false

/-- [nilas::party::{nilas::party::Signer}::commit]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Signer.commit
  (self : party.Signer) (group : list.Group) (seed : Array Std.U8 64#usize) :
  Result ((core.result.Result (party.Nonce × (alloc.vec.Vec Std.U8)) Abort) ×
    party.Signer)
  := do
  let (r, s) ← party.commit self.share group seed
  ok (r, { self with share := s })

/-- [nilas::party::{nilas::party::Signer}::reveal]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Signer.reveal
  (self : party.Signer) (group : list.Group) (nonce : party.Nonce)
  (request : Slice Std.U8) (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (party.Bound × (alloc.vec.Vec Std.U8)) Abort) ×
    party.Signer)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 group.list.hash
      self.share.list
  if b
  then ok (core.result.Result.Err Abort.List, self)
  else
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        group.basis.rho self.share.rho
    if b1
    then ok (core.result.Result.Err Abort.List, self)
    else
      let t := alloc.vec.Vec.len self.share.signers
      let r ← party.message_of group request
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (asked_ctx, asked) := val
        let s := alloc.vec.Vec.deref asked_ctx
        let b2 ←
          core.cmp.PartialEq.ne.trait_default
            (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s ctx
        if b2
        then ok (core.result.Result.Err Abort.Disagreement, self)
        else
          let s1 := alloc.vec.Vec.deref asked
          let b3 ←
            core.cmp.PartialEq.ne.trait_default
              (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s1
              message
          if b3
          then ok (core.result.Result.Err Abort.Disagreement, self)
          else
            let i ← 64#usize * t
            let i1 ← 32#usize + i
            let digests ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                { start := 32#usize, «end» := i1 }
            let b4 ← party.Signer.owns self nonce.kid nonce.place
            if b4
            then
              let i2 ← 64#usize * nonce.place
              let b5 ← commit.digest_at digests i2 nonce.digest
              if b5
              then
                if self.revealed >= group.row.cap
                then ok (core.result.Result.Err Abort.Budget, self)
                else
                  let o ← challenge.message_hash self.tr ctx message
                  match o with
                  | none => ok (core.result.Result.Err Abort.Malformed, self)
                  | some mu =>
                    let i3 ← self.revealed + 1#u32
                    let i4 ← 64#usize * t
                    let i5 ← 32#usize + i4
                    let sum ← vector.get_vector request i5 group.row.w_bits
                    let salt ← commit.salt_from request 0#usize
                    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 digests
                    let a := nonce.opening
                    let s2 ← lift (Array.to_slice a)
                    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
                    ok (core.result.Result.Ok
                      ({
                         kid := nonce.kid,
                         place := nonce.place,
                         y := nonce.y,
                         mu,
                         salt,
                         digests := v,
                         sum
                       }, v1), { self with revealed := i3 })
              else ok (core.result.Result.Err Abort.OwnCommitment, self)
            else ok (core.result.Result.Err Abort.OwnCommitment, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (party.Bound × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            Abort) residual
        ok (r1, self)

/-- [nilas::party::{nilas::party::Signer}::answer]: loop body 0:
    Source: 'nilas/src/party.rs' -/
@[rust_loop_body]
def _root_.nilas.party.Signer.answer_loop.body
  (i : Std.Usize) (s : party.Secret) (g : alloc.vec.Vec Std.U16)
  (a : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (m : party.Mask) (z : Array (Array Std.I32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Mask × (Array
    (Array Std.I32 256#usize) 5#usize)) (party.Secret × (Array (Array Std.I32
    256#usize) 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, z))
  | some i1 =>
    let a1 ← Array.index_usize m i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) g i
    let a2 ← Array.index_usize s.s1 i1
    let a3 ← party.response a1 i2 a a2
    let a4 ← Array.update z i1 a3
    ok (cont (iter1, m, a4))

/-- [nilas::party::{nilas::party::Signer}::answer]: loop 0:
    Source: 'nilas/src/party.rs' -/
@[rust_loop]
def _root_.nilas.party.Signer.answer_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (s : party.Secret)
  (m : party.Mask) (g : alloc.vec.Vec Std.U16) (a : Array Std.U32 256#usize)
  (z : Array (Array Std.I32 256#usize) 5#usize) :
  Result (party.Secret × (Array (Array Std.I32 256#usize) 5#usize))
  := do
  loop
    (fun (iter1, m1, z1) => party.Signer.answer_loop.body i s g a iter1 m1 z1)
    (iter, m, z)

/-- [nilas::party::{nilas::party::Signer}::answer]:
    Source: 'nilas/src/party.rs' -/
def _root_.nilas.party.Signer.answer
  (self : party.Signer) (group : list.Group) (bound : party.Bound)
  (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × party.Signer)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 group.list.hash
      self.share.list
  if b
  then ok (core.result.Result.Err Abort.List, self)
  else
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        group.basis.rho self.share.rho
    if b1
    then ok (core.result.Result.Err Abort.List, self)
    else
      let t := alloc.vec.Vec.len self.share.signers
      let i := Slice.len request
      let i1 ← 48#usize * t
      if i != i1
      then ok (core.result.Result.Err Abort.Malformed, self)
      else
        let b2 ← party.Signer.owns self bound.kid bound.place
        if b2
        then
          if self.answered >= self.revealed
          then ok (core.result.Result.Err Abort.OwnCommitment, self)
          else
            let s ← lift (Array.to_slice suite.SPIN)
            let s1 := alloc.vec.Vec.deref bound.digests
            let g ← commit.spins s self.share.kid bound.mu bound.salt s1
            let s2 ← lift (Array.to_slice suite.NONCE)
            let s3 := alloc.vec.Vec.deref self.share.signers
            let s4 := alloc.vec.Vec.deref bound.digests
            let s5 := alloc.vec.Vec.deref g
            let opened ←
              commit.open_sum_bits s2 self.share.kid s3 s4 request s5 
                bound.sum group.row.w_bits
            match opened with
            | none => ok (core.result.Result.Err Abort.Opening, self)
            | some x =>
              let w ← vector.dec_vector x group.row.w_bits
              let challenge1 ←
                challenge.Challenge.new w group.basis.column group.row.radius
                  bound.mu
              let i2 ← self.revealed - self.answered
              let i3 ← i2 - 1#u32
              let (b3, l) ←
                ledger.Ledger.spend self.ledger challenge1.c i3
                  group.row.budget
              if b3
              then
                let i4 ← self.answered + 1#u32
                let a := Array.repeat 256#usize 0#i32
                let z := Array.repeat 5#usize a
                let (s6, z1) ←
                  party.Signer.answer_loop
                    { start := 0#usize, «end» := suite.L } self.share.place
                    self.share.secret bound.y g challenge1.c z
                let i5 ← vector.packed_len suite.L group.row.z_bits
                let reply := alloc.vec.Vec.with_capacity Std.U8 i5
                let reply1 ← vector.put_response reply z1 group.row.z_bits
                ok (core.result.Result.Ok reply1,
                  {
                    self
                      with
                      share := { self.share with secret := s6 },
                      answered := i4,
                      ledger := l
                  })
              else
                ok (core.result.Result.Err Abort.Budget,
                  { self with ledger := l })
        else ok (core.result.Result.Err Abort.OwnCommitment, self)

end nilas
