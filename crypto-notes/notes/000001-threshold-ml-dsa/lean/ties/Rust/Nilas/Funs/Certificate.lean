-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.List
import Rust.Nilas.Funs.Suite
import Rust.Nilas.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::certificate::{impl core::clone::Clone for nilas::certificate::Terms}::clone]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Terms.Insts.CoreCloneClone.clone
  (self : certificate.Terms) : Result certificate.Terms := do
  let i ← lift (core.clone.impls.CloneU64.clone self.not_before)
  let i1 ← lift (core.clone.impls.CloneU64.clone self.not_after)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.note
  ok { not_before := i, not_after := i1, note := v }

/-- Trait implementation: [nilas::certificate::{impl core::clone::Clone for nilas::certificate::Terms}]
    Source: 'nilas/src/certificate.rs' -/
@[reducible]
def _root_.nilas.certificate.Terms.Insts.CoreCloneClone : core.clone.Clone certificate.Terms
  := {
  clone := certificate.Terms.Insts.CoreCloneClone.clone
}

/-- [nilas::certificate::{impl core::fmt::Debug for nilas::certificate::Terms}::fmt]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Terms.Insts.CoreFmtDebug.fmt
  (self : certificate.Terms) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugU64 self.not_before
  let dyn1 := Dyn.mk _ core.fmt.DebugU64 self.not_after
  let dyn2 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
      self.note
  core.fmt.Formatter.debug_struct_field3_finish f (Rust.toStr "Terms") (Rust.toStr
    "not_before") dyn (Rust.toStr "not_after") dyn1 (Rust.toStr "note") dyn2

/-- Trait implementation: [nilas::certificate::{impl core::fmt::Debug for nilas::certificate::Terms}]
    Source: 'nilas/src/certificate.rs' -/
@[reducible]
def _root_.nilas.certificate.Terms.Insts.CoreFmtDebug : core.fmt.Debug certificate.Terms
  := {
  fmt := certificate.Terms.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nilas::certificate::{impl core::marker::StructuralPartialEq for nilas::certificate::Terms}]
    Source: 'nilas/src/certificate.rs' -/
@[reducible]
def _root_.nilas.certificate.Terms.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq certificate.Terms := {
}

/-- [nilas::certificate::{impl core::cmp::PartialEq<nilas::certificate::Terms> for nilas::certificate::Terms}::eq]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Terms.Insts.CoreCmpPartialEqTerms.eq
  (self : certificate.Terms) (other : certificate.Terms) : Result Bool := do
  if self.not_before = other.not_before
  then
    if self.not_after = other.not_after
    then
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.note
        other.note
    else ok false
  else ok false

/-- Trait implementation: [nilas::certificate::{impl core::cmp::PartialEq<nilas::certificate::Terms> for nilas::certificate::Terms}]
    Source: 'nilas/src/certificate.rs' -/
@[reducible]
impl_def certificate.Terms.Insts.CoreCmpPartialEqTerms : core.cmp.PartialEq
  certificate.Terms certificate.Terms := {
  eq := certificate.Terms.Insts.CoreCmpPartialEqTerms.eq
  ne := core.cmp.PartialEq.ne.trait_default
    certificate.Terms.Insts.CoreCmpPartialEqTerms
}

/-- [nilas::certificate::{impl core::cmp::Eq for nilas::certificate::Terms}::assert_fields_are_eq]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Terms.Insts.CoreCmpEq.assert_fields_are_eq
  (self : certificate.Terms) : Result Unit := do
  ok ()

/-- Trait implementation: [nilas::certificate::{impl core::cmp::Eq for nilas::certificate::Terms}]
    Source: 'nilas/src/certificate.rs' -/
@[reducible]
def _root_.nilas.certificate.Terms.Insts.CoreCmpEq : core.cmp.Eq certificate.Terms := {
  partialEqInst := certificate.Terms.Insts.CoreCmpPartialEqTerms
  assert_fields_are_eq :=
    certificate.Terms.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nilas::certificate::{nilas::certificate::Terms}::encode]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Terms.encode
  (self : certificate.Terms) : Result (alloc.vec.Vec Std.U8) := do
  let out ← list.put_number (alloc.vec.Vec.new Std.U8) self.not_before
  let out1 ← list.put_number out self.not_after
  let i := alloc.vec.Vec.len self.note
  let i1 ← lift (UScalar.cast .U8 i)
  let out2 ← alloc.vec.Vec.push out1 i1
  let s := alloc.vec.Vec.deref self.note
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s

/-- [nilas::certificate::{nilas::certificate::Terms}::decode]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Terms.decode
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (core.result.Result (certificate.Terms × Std.Usize) Abort)
  := do
  let i := Slice.len bytes
  if i < 17#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - 17#usize
    if «at» > i2
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i3 ← «at» + 17#usize
      let i4 ← «at» + 16#usize
      let i5 ← Slice.index_usize bytes i4
      let i6 ← lift (UScalar.cast .Usize i5)
      let «end» ← i3 + i6
      let i7 := Slice.len bytes
      if «end» > i7
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i8 ← «at» + 17#usize
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := i8, «end» }
        let note ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let i9 ← list.number_at bytes «at»
        let i10 ← «at» + 8#usize
        let i11 ← list.number_at bytes i10
        ok (core.result.Result.Ok
          ({ not_before := i9, not_after := i11, note }, «end»))

/-- [nilas::certificate::{nilas::certificate::Terms}::fit]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Terms.fit
  (self : certificate.Terms) (list1 : list.List) : Result Bool := do
  if self.not_before <= self.not_after
  then
    if self.not_after <= list1.not_after
    then let i := alloc.vec.Vec.len self.note
         ok (i <= 255#usize)
    else ok false
  else ok false

/-- [nilas::certificate::{nilas::certificate::Terms}::cover]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Terms.cover
  (self : certificate.Terms) (now : Std.U64) : Result Bool := do
  if self.not_before <= now
  then ok (now <= self.not_after)
  else ok false

/-- [nilas::certificate::statement]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.statement
  (list1 : list.List) (signers : Slice Std.U8) (pk : Slice Std.U8)
  (terms : certificate.Terms) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice list1.hash)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i := Slice.len signers
  let i1 ← lift (UScalar.cast .U8 i)
  let v1 ← alloc.vec.Vec.push v i1
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 signers
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 pk
  let v4 ← certificate.Terms.encode terms
  let s1 := alloc.vec.Vec.deref v4
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s1

/-- [nilas::certificate::{impl core::ops::drop::Drop for nilas::certificate::Identity}::drop]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Identity.Insts.CoreOpsDropDrop.drop
  (self : certificate.Identity) : Result certificate.Identity := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.secret
  ok { self with secret := v }

/-- Trait implementation: [nilas::certificate::{impl core::ops::drop::Drop for nilas::certificate::Identity}]
    Source: 'nilas/src/certificate.rs' -/
@[reducible]
def _root_.nilas.certificate.Identity.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  certificate.Identity := {
  drop := certificate.Identity.Insts.CoreOpsDropDrop.drop
}

/-- [nilas::certificate::{nilas::certificate::Identity}::from_seed]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Identity.from_seed
  (set : mldsa.params.Set) (seed : Array Std.U8 32#usize) :
  Result (Option certificate.Identity)
  := do
  let o ← ext.keygen set seed
  match o with
  | none => ok none
  | some p => let («public», secret) := p
              ok (some { set, «public», secret })

/-- [nilas::certificate::{nilas::certificate::Identity}::public_key]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Identity.public_key
  (self : certificate.Identity) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.public)

/-- [nilas::certificate::{nilas::certificate::Identity}::sign_any]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Identity.sign_any
  (self : certificate.Identity) (ctx : Slice Std.U8) (message : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let s := alloc.vec.Vec.deref self.secret
  let o ← ext.sign self.set s ctx message rnd
  match o with
  | none => ok (core.result.Result.Err Abort.Identity)
  | some sig => ok (core.result.Result.Ok sig)

/-- [nilas::certificate::{nilas::certificate::Identity}::sign]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Identity.sign
  (self : certificate.Identity) (ctx : Slice Std.U8) (message : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) suite.VOUCH ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 ctx s
  if b
  then ok (core.result.Result.Err Abort.Identity)
  else
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) suite.OTHER_VOUCH
        ()
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 ctx s1
    if b1
    then ok (core.result.Result.Err Abort.Identity)
    else certificate.Identity.sign_any self ctx message rnd

/-- [nilas::certificate::head]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.head
  (signers : Slice Std.U8) (pk : Slice Std.U8) (terms : certificate.Terms) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len signers
  let i1 ← lift (UScalar.cast .U8 i)
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) i1
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out signers
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 pk
  let v ← certificate.Terms.encode terms
  let s := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s

/-- [nilas::certificate::false_vouch]: loop body 0:
    Source: 'nilas/src/certificate.rs' -/
@[rust_loop_body]
def _root_.nilas.certificate.false_vouch_loop.body
  (ctx : Slice Std.U8) (s : mldsa.params.Set) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.U64) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (signers : Slice Std.U8) (v1 : Slice Std.U8) (vouches : Slice Std.U8)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bad : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let b := core.option.Option.is_none bad
    if b
    then
      let i3 ← Slice.index_usize signers j
      let s1 ←
        list.List.key
          { set := s, t := i, n := i1, not_after := i2, hash := a, bytes := v }
          i3
      let i4 ← len * j
      let i5 ← j + 1#usize
      let i6 ← len * i5
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) vouches
          { start := i4, «end» := i6 }
      let b1 ← ext.verify s s1 ctx v1 s2
      if b1
      then ok (cont (iter1, bad))
      else ok (cont (iter1, o))
    else ok (cont (iter1, bad))

/-- [nilas::certificate::false_vouch]: loop 0:
    Source: 'nilas/src/certificate.rs' -/
@[rust_loop]
def _root_.nilas.certificate.false_vouch_loop
  (iter : core.ops.range.Range Std.Usize) (ctx : Slice Std.U8)
  (s : mldsa.params.Set) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.U64)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (signers : Slice Std.U8) (v1 : Slice Std.U8) (vouches : Slice Std.U8)
  (len : Std.Usize) (bad : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, bad1) => certificate.false_vouch_loop.body ctx s i i1 i2 a v
      signers v1 vouches len iter1 bad1)
    (iter, bad)

/-- [nilas::certificate::false_vouch]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.false_vouch
  (ctx : Slice Std.U8) (list1 : list.List) (signers : Slice Std.U8)
  (v : Slice Std.U8) (vouches : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let len ← mldsa.params.Set.sig_len list1.set
  let i := Slice.len signers
  if i > 255#usize
  then ok (some 0#usize)
  else
    let i1 := Slice.len vouches
    let i2 := Slice.len signers
    let i3 ← len * i2
    if i1 != i3
    then ok (some 0#usize)
    else
      let i4 := Slice.len signers
      certificate.false_vouch_loop { start := 0#usize, «end» := i4 } ctx
        list1.set list1.t list1.n list1.not_after list1.hash list1.bytes
        signers v vouches len none

/-- [nilas::certificate::check]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.check
  (list1 : list.List) (certificate1 : Slice Std.U8) :
  Result (core.result.Result certificate.Certified Abort)
  := do
  let b ← list.List.distinct list1
  if b
  then
    let i := Slice.len certificate1
    let i1 ← 1#usize + list1.t
    let i2 ← i1 + suite.PK_LEN
    if i < i2
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i3 ← Slice.index_usize certificate1 0#usize
      let i4 ← lift (UScalar.cast .Usize i3)
      if i4 != list1.t
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i5 ← 1#usize + list1.t
        let signers ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) certificate1
            { start := 1#usize, «end» := i5 }
        let i6 ← 1#usize + list1.t
        let i7 ← 1#usize + list1.t
        let i8 ← i7 + suite.PK_LEN
        let pk ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) certificate1
            { start := i6, «end» := i8 }
        let i9 ← 1#usize + list1.t
        let i10 ← i9 + suite.PK_LEN
        let r ← certificate.Terms.decode certificate1 i10
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (terms, «end») := val
          let i11 := Slice.len certificate1
          let i12 ← mldsa.params.Set.sig_len list1.set
          let i13 ← list1.t * i12
          let i14 ← «end» + i13
          if i11 != i14
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let b1 ← list.List.rising list1 signers
            if b1
            then
              let b2 ← certificate.Terms.fit terms list1
              if b2
              then
                let v ← certificate.statement list1 signers pk terms
                let s ← lift (Array.to_slice suite.VOUCH)
                let s1 := alloc.vec.Vec.deref v
                let s2 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    certificate1 { start := «end» }
                let o ← certificate.false_vouch s list1 signers s1 s2
                match o with
                | none =>
                  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 signers
                  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 pk
                  ok (core.result.Result.Ok
                    { list := list1.hash, signers := v1, pk := v2, terms })
                | some _ => ok (core.result.Result.Err Abort.Vouch)
              else ok (core.result.Result.Err Abort.Terms)
            else ok (core.result.Result.Err Abort.SignerSet)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            certificate.Certified (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Malformed)

/-- [nilas::certificate::{nilas::certificate::Certified}::verify]:
    Source: 'nilas/src/certificate.rs' -/
def _root_.nilas.certificate.Certified.verify
  (self : certificate.Certified) (now : Std.U64) (ctx : Slice Std.U8)
  (message : Slice Std.U8) (signature : Slice Std.U8) :
  Result Bool
  := do
  let b ← certificate.Terms.cover self.terms now
  if b
  then
    let s := alloc.vec.Vec.deref self.pk
    ext.verify_stock s ctx message signature
  else ok false

end nilas
