-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.CoreSrcArrayEquality
import Rust.MoulinMajorityFull.Funs.Error
import Rust.MoulinMajorityFull.Funs.Fips
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.KeyKemExchange
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Error
import Rust.MoulinMajorityFull.Types.Hash
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.SignerValues
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::signer::values::{impl core::cmp::PartialEq<moulin_majority_full::signer::values::Report> for moulin_majority_full::signer::values::Report}::eq]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Report.Insts.CoreCmpPartialEqReport.eq
  (self : signer.values.Report) (other : signer.values.Report) :
  Result Bool
  := do
  alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self other

/-- Trait implementation: [moulin_majority_full::signer::values::{impl core::cmp::PartialEq<moulin_majority_full::signer::values::Report> for moulin_majority_full::signer::values::Report}]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
impl_def signer.values.Report.Insts.CoreCmpPartialEqReport : core.cmp.PartialEq
  signer.values.Report signer.values.Report := {
  eq := signer.values.Report.Insts.CoreCmpPartialEqReport.eq
  ne := core.cmp.PartialEq.ne.trait_default
    signer.values.Report.Insts.CoreCmpPartialEqReport
}

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Committee}::title]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Committee.title
  (self : signer.values.Committee) : Result signer.values.Title := do
  let a ← key_share.Committee.title self
  ok a

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Committee}::hash]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Committee.hash
  (self : signer.values.Committee) : Result (Array Std.U8 64#usize) := do
  key_share.Committee.hash self

/-- [moulin_majority_full::signer::values::{impl core::cmp::PartialEq<moulin_majority_full::signer::values::Title> for moulin_majority_full::signer::values::Title}::eq]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Title.Insts.CoreCmpPartialEqTitle.eq
  (self : signer.values.Title) (other : signer.values.Title) :
  Result Bool
  := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self other

/-- Trait implementation: [moulin_majority_full::signer::values::{impl core::cmp::PartialEq<moulin_majority_full::signer::values::Title> for moulin_majority_full::signer::values::Title}]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
impl_def signer.values.Title.Insts.CoreCmpPartialEqTitle : core.cmp.PartialEq
  signer.values.Title signer.values.Title := {
  eq := signer.values.Title.Insts.CoreCmpPartialEqTitle.eq
  ne := core.cmp.PartialEq.ne.trait_default
    signer.values.Title.Insts.CoreCmpPartialEqTitle
}

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::GroupKey}::certified]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.GroupKey.certified
  (reported : signer.values.Reported) (certificate : Slice Std.U8) :
  Result (core.result.Result signer.values.GroupKey error.Error)
  := do
  let c := reported.committee
  let s := alloc.vec.Vec.deref reported.report
  let o ← key_share.Report.on c s
  let r ← core.option.Option.ok_or o error.Error.BadKeyFile
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v := reported.holding
    let s1 := alloc.vec.Vec.deref v
    let b ← fips.PublicKey.verifies val.key s1 certificate
    if b
    then
      let a ← fips.PublicKey.impl.bytes val.key
      let s2 ← lift (Array.to_slice a)
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      let hash1 ← fips.PublicKey.tr val.key
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 certificate
      ok (core.result.Result.Ok
        { reported, «public» := v1, hash := hash1, certificate := v2 })
    else ok (core.result.Result.Err error.Error.CertificateFalse)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.values.GroupKey (core.convert.FromSame error.Error) residual

/-- [moulin_majority_full::signer::values::{impl core::ops::deref::Deref<moulin_majority_full::signer::values::Reported> for moulin_majority_full::signer::values::GroupKey}::deref]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref
  (self : signer.values.GroupKey) : Result signer.values.Reported := do
  ok self.reported

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Reported}::report]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Reported.impl.report
  (self : signer.values.Reported) : Result signer.values.Report := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.report
  ok v

/-- [moulin_majority_full::signer::values::{impl core::clone::Clone for moulin_majority_full::signer::values::Committee}::clone]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Committee.Insts.CoreCloneClone.clone
  (self : signer.values.Committee) : Result signer.values.Committee := do
  let c ← key_share.Committee.Insts.CoreCloneClone.clone self
  ok c

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Reported}::on]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Reported.on
  (committee : signer.values.Committee) (report : signer.values.Report) :
  Result (Option signer.values.Reported)
  := do
  let s := alloc.vec.Vec.deref report
  let o ← key_share.Report.on committee s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref report
    let v ← key_share.holding s1
    let c ← signer.values.Committee.Insts.CoreCloneClone.clone committee
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 report
    ok (some
      { committee := c, report := v1, «name» := val.name, holding := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      signer.values.Reported residual

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::GroupKey}::again]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.GroupKey.again
  (self : signer.values.GroupKey) :
  Result (core.result.Result signer.values.GroupKey error.Error)
  := do
  let r ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref self
  let r1 ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref self
  let r2 ← signer.values.Reported.impl.report r1
  let o ← signer.values.Reported.on r.committee r2
  let r3 ← core.option.Option.ok_or o error.Error.BadKeyFile
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v := self.certificate
    let s := alloc.vec.Vec.deref v
    signer.values.GroupKey.certified val s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.values.GroupKey (core.convert.FromSame error.Error) residual

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Reported}::name]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Reported.impl.name
  (self : signer.values.Reported) : Result (Array Std.U8 64#usize) := do
  ok self.name

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Kept}::new]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Kept.new
  (committee : Array Std.U8 64#usize) (tr : Array Std.U8 64#usize)
  (title : signer.values.Title) :
  Result signer.values.Kept
  := do
  ok (Array.make 3#usize [ committee, tr, title ])

/-- [moulin_majority_full::signer::values::{impl core::cmp::PartialEq<moulin_majority_full::signer::values::Kept> for moulin_majority_full::signer::values::Kept}::eq]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Kept.Insts.CoreCmpPartialEqKept.eq
  (self : signer.values.Kept) (other : signer.values.Kept) : Result Bool := do
  core.array.equality.PartialEqArray.eq (Array.Insts.CoreCmpPartialEqArray
    64#usize core.cmp.PartialEqU8) self other

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Reported}::is]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Reported.is
  (self : signer.values.Reported) (kept : signer.values.Kept) :
  Result (core.result.Result Unit error.Error)
  := do
  let c := self.committee
  let s := alloc.vec.Vec.deref self.report
  let o ← key_share.Report.on c s
  let r ← core.option.Option.ok_or o error.Error.BadKeyFile
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let tr ← fips.PublicKey.tr val.key
    let a ← signer.values.Committee.hash self.committee
    let t ← signer.values.Committee.title self.committee
    let k ← signer.values.Kept.new a tr t
    let b ← signer.values.Kept.Insts.CoreCmpPartialEqKept.eq kept k
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err error.Error.NotMeant)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame error.Error) residual

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Message}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Message.as_bytes
  (self : signer.values.Message) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Title}::from_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Title.from_bytes
  (bytes : Array Std.U8 64#usize) : Result signer.values.Title := do
  ok bytes

/-- [moulin_majority_full::signer::values::resharing_word]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.resharing_word
  (title : signer.values.Title) (old : Array Std.U8 64#usize)
  (new : Array Std.U8 64#usize) (tr : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice title)
  let s1 ← lift (Array.to_slice old)
  let s2 ← lift (Array.to_slice new)
  let s3 ← lift (Array.to_slice tr)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  hash.hash (Rust.toStr "word") s4

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Committee}::may_reshare_to]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Committee.may_reshare_to
  (self : signer.values.Committee) (new : signer.values.Committee) :
  Result (core.result.Result Unit error.Error)
  := do
  let b ← key_share.Committee.precedes self new
  if b
  then
    let b1 ← key_share.Committee.apart self new
    if b1
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err error.Error.BadResharing)
  else ok (core.result.Result.Err error.Error.BadResharing)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::GroupKey}::may_move]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.GroupKey.may_move
  (self : signer.values.GroupKey) (new : signer.values.Committee)
  (word : Array Std.U8 64#usize) :
  Result (core.result.Result Unit error.Error)
  := do
  let r ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref self
  let r1 ← signer.values.Committee.may_reshare_to r.committee new
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r2 ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref self
    let t ← signer.values.Committee.title r2.committee
    let r3 ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref self
    let a ← signer.values.Committee.hash r3.committee
    let a1 ← signer.values.Committee.hash new
    let own ← signer.values.resharing_word t a a1 self.hash
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 word own
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err error.Error.WordDiffers)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame error.Error) residual

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Committee}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Committee.as_bytes
  (self : signer.values.Committee) : Result (Slice Std.U8) := do
  key_share.Committee.bytes self

/-- [moulin_majority_full::signer::values::{impl core::clone::Clone for moulin_majority_full::signer::values::Signature}::clone]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Signature.Insts.CoreCloneClone.clone
  (self : signer.values.Signature) : Result signer.values.Signature := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self
  ok v

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Committee}::parties]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Committee.parties
  (self : signer.values.Committee) : Result Std.U8 := do
  let i ← key_share.Committee.n self
  ok (UScalar.cast .U8 i)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::HostKey}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.HostKey.as_bytes
  (self : signer.values.HostKey) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Task}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Task.as_bytes
  (self : signer.values.Task) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Opening}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Opening.as_bytes
  (self : signer.values.Opening) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Report}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Report.as_bytes
  (self : signer.values.Report) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Holding}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Holding.as_bytes
  (self : signer.values.Holding) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::PublicKey}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.PublicKey.as_bytes
  (self : signer.values.PublicKey) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Signature}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Signature.as_bytes
  (self : signer.values.Signature) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::HostKey}::received]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.HostKey.received
  (bytes : alloc.vec.Vec Std.U8) : Result signer.values.HostKey := do
  ok bytes

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Task}::received]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Task.received
  (bytes : alloc.vec.Vec Std.U8) : Result signer.values.Task := do
  ok bytes

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Opening}::received]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Opening.received
  (bytes : alloc.vec.Vec Std.U8) : Result signer.values.Opening := do
  ok bytes

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Report}::received]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Report.received
  (bytes : alloc.vec.Vec Std.U8) : Result signer.values.Report := do
  ok bytes

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Signature}::received]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Signature.received
  (bytes : alloc.vec.Vec Std.U8) : Result signer.values.Signature := do
  ok bytes

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Task}::asks]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Task.asks
  (self : signer.values.Task) : Result (Option signer.values.Asks) := do
  let s := alloc.vec.Vec.deref self
  let o ← task.Task.read s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val.key_share with
    | none => ok (some signer.values.Asks.KeyGeneration)
    | some key_share1 =>
      match val.new with
      | none =>
        ok (some (signer.values.Asks.Batch key_share1 val.parties
          val.attempts))
      | some committee =>
        ok (some (signer.values.Asks.Resharing key_share1 val.parties
          committee))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      signer.values.Asks residual

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Report}::name]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Report.name
  (self : signer.values.Report) : Result (Option (Array Std.U8 64#usize)) := do
  let s := alloc.vec.Vec.deref self
  key_share.key_share_name s

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Message}::new]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Message.new
  (context : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result signer.values.Message error.Error)
  := do
  let i := Slice.len context
  if i > 255#usize
  then ok (core.result.Result.Err error.Error.ContextTooLong)
  else
    let i1 := Slice.len context
    let i2 ← 2#usize + i1
    let i3 := Slice.len message
    let i4 ← i2 + i3
    let formed := alloc.vec.Vec.with_capacity Std.U8 i4
    let i5 := Slice.len context
    let i6 ← lift (UScalar.cast .U8 i5)
    let s ← lift (Array.to_slice (Array.make 2#usize [ 0#u8, i6 ]))
    let formed1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 formed s
    let formed2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 formed1 context
    let formed3 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 formed2 message
    ok (core.result.Result.Ok formed3)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Title}::as_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Title.as_bytes
  (self : signer.values.Title) : Result (Array Std.U8 64#usize) := do
  ok self

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Committee}::from_bytes]: loop body 0:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.values.Committee.from_bytes_loop.body
  (committee : key_share.Committee) (iter : core.ops.range.Range Std.U8) :
  Result (ControlFlow (core.ops.range.Range Std.U8) (core.result.Result
    signer.values.Committee error.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done (core.result.Result.Ok committee))
  | some below =>
    let i ← below + 1#u8
    let r ← key.kem_exchange.host committee i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont iter1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          signer.values.Committee error.Error.Insts.CoreConvertFromEnd residual
      ok (done r1)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Committee}::from_bytes]: loop 0:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.values.Committee.from_bytes_loop
  (iter : core.ops.range.Range Std.U8) (committee : key_share.Committee) :
  Result (core.result.Result signer.values.Committee error.Error)
  := do
  loop
    (fun iter1 => signer.values.Committee.from_bytes_loop.body committee iter1)
    iter

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Committee}::from_bytes]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Committee.from_bytes
  (bytes : Slice Std.U8) :
  Result (core.result.Result signer.values.Committee error.Error)
  := do
  let o ← key_share.Committee.read bytes
  let r ← core.option.Option.ok_or o error.Error.BadCommittee
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← key_share.Committee.n val
    let i1 ← lift (UScalar.cast .U8 i)
    signer.values.Committee.from_bytes_loop { start := 0#u8, «end» := i1 } val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.values.Committee (core.convert.FromSame error.Error) residual

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Committee}::bears]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Committee.bears
  (self : signer.values.Committee) (title : signer.values.Title) :
  Result (core.result.Result Unit error.Error)
  := do
  let t ← signer.values.Committee.title self
  let b ← signer.values.Title.Insts.CoreCmpPartialEqTitle.eq t title
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err error.Error.NotMeant)

/-- [moulin_majority_full::signer::values::sent]: loop body 0:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.values.sent_loop.body
  (reports : Slice (Std.U8 × signer.values.Report)) (party : Std.U8)
  (report : signer.values.Report) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done false)
  | some k =>
    let (i, _) ← Slice.index_usize reports k
    if i = party
    then
      let (_, r) ← Slice.index_usize reports k
      let b ← signer.values.Report.Insts.CoreCmpPartialEqReport.eq r report
      if b
      then ok (done true)
      else ok (cont iter1)
    else ok (cont iter1)

/-- [moulin_majority_full::signer::values::sent]: loop 0:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.values.sent_loop
  (iter : core.ops.range.Range Std.Usize)
  (reports : Slice (Std.U8 × signer.values.Report)) (party : Std.U8)
  (report : signer.values.Report) :
  Result Bool
  := do
  loop
    (fun iter1 => signer.values.sent_loop.body reports party report iter1)
    iter

/-- [moulin_majority_full::signer::values::sent]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.sent
  (reports : Slice (Std.U8 × signer.values.Report)) (party : Std.U8)
  (report : signer.values.Report) :
  Result Bool
  := do
  let i := Slice.len reports
  signer.values.sent_loop { start := 0#usize, «end» := i } reports party report

/-- [moulin_majority_full::signer::values::senders]: loop body 0:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.values.senders_loop.body
  (reports : Slice (Std.U8 × signer.values.Report))
  (report : signer.values.Report) (iter : core.ops.range.Range Std.U8)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done count)
  | some below =>
    let i ← below + 1#u8
    let b ← signer.values.sent reports i report
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [moulin_majority_full::signer::values::senders]: loop 0:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.values.senders_loop
  (iter : core.ops.range.Range Std.U8)
  (reports : Slice (Std.U8 × signer.values.Report))
  (report : signer.values.Report) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => signer.values.senders_loop.body reports report
      iter1 count1)
    (iter, count)

/-- [moulin_majority_full::signer::values::senders]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.senders
  (committee : signer.values.Committee)
  (reports : Slice (Std.U8 × signer.values.Report))
  (report : signer.values.Report) :
  Result Std.Usize
  := do
  let i ← signer.values.Committee.parties committee
  signer.values.senders_loop { start := 0#u8, «end» := i } reports report
    0#usize

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Reported}::agreed]: loop body 0:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.signer.values.Reported.agreed_loop.body
  (reports : Slice (Std.U8 × signer.values.Report))
  (iter : core.ops.range.Range Std.Usize) (committee : signer.values.Committee)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    signer.values.Committee) (core.result.Result signer.values.Reported
    error.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Err error.Error.ReportsDisagree))
  | some k =>
    let (_, r) ← Slice.index_usize reports k
    let i ← signer.values.senders committee reports r
    let i1 ← key_share.Committee.t committee
    if i >= i1
    then
      let (_, r1) ← Slice.index_usize reports k
      let o1 ← signer.values.Reported.on committee r1
      match o1 with
      | none => ok (cont (iter1, committee))
      | some agreed => ok (done (core.result.Result.Ok agreed))
    else ok (cont (iter1, committee))

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Reported}::agreed]: loop 0:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.signer.values.Reported.agreed_loop
  (iter : core.ops.range.Range Std.Usize) (committee : signer.values.Committee)
  (reports : Slice (Std.U8 × signer.values.Report)) :
  Result (core.result.Result signer.values.Reported error.Error)
  := do
  loop
    (fun (iter1, committee1) => signer.values.Reported.agreed_loop.body reports
      iter1 committee1)
    (iter, committee)

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Reported}::agreed]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Reported.agreed
  (committee : signer.values.Committee)
  (reports : Slice (Std.U8 × signer.values.Report)) :
  Result (core.result.Result signer.values.Reported error.Error)
  := do
  let i := Slice.len reports
  signer.values.Reported.agreed_loop { start := 0#usize, «end» := i } committee
    reports

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::Reported}::holding]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.Reported.impl.holding
  (self : signer.values.Reported) : Result signer.values.Holding := do
  ok self.holding

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::GroupKey}::trust]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.GroupKey.trust
  (committee : signer.values.Committee)
  (reports : Slice (Std.U8 × signer.values.Report))
  (certificate : signer.values.Signature) (title : signer.values.Title) :
  Result (core.result.Result signer.values.GroupKey error.Error)
  := do
  let r ← signer.values.Committee.bears committee title
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← signer.values.Reported.agreed committee reports
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val.report
      let s1 ← signer.values.Committee.as_bytes committee
      let o ← key_share.public_key s s1
      let r2 ← core.option.Option.ok_or o error.Error.ReportsDisagree
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 := alloc.vec.Vec.deref certificate
        signer.values.GroupKey.certified val s2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          signer.values.GroupKey (core.convert.FromSame error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signer.values.GroupKey (core.convert.FromSame error.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.values.GroupKey (core.convert.FromSame error.Error) residual

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::GroupKey}::reshared]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.GroupKey.reshared
  (committee : signer.values.Committee)
  (reports : Slice (Std.U8 × signer.values.Report))
  (certificate : signer.values.Signature) (trusted : signer.values.GroupKey)
  (title : signer.values.Title) :
  Result (core.result.Result signer.values.GroupKey error.Error)
  := do
  let r ← signer.values.Committee.bears committee title
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref trusted
    let r2 ← signer.values.Committee.bears r1.committee title
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r3 ← signer.values.Reported.agreed committee reports
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val.report
        let s1 ← signer.values.Committee.as_bytes committee
        let r4 ←
          signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref trusted
        let s2 := alloc.vec.Vec.deref r4.report
        let o ← key_share.reshared_key s s1 s2
        let r5 ← core.option.Option.ok_or o error.Error.ReportsDisagree
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s3 := alloc.vec.Vec.deref certificate
          signer.values.GroupKey.certified val s3
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            signer.values.GroupKey (core.convert.FromSame error.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          signer.values.GroupKey (core.convert.FromSame error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signer.values.GroupKey (core.convert.FromSame error.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.values.GroupKey (core.convert.FromSame error.Error) residual

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::GroupKey}::to_stored]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.GroupKey.to_stored
  (self : signer.values.GroupKey) : Result (alloc.vec.Vec Std.U8) := do
  let r ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref self
  let s ← signer.values.Committee.as_bytes r.committee
  let r1 ← signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref self
  let s1 := alloc.vec.Vec.deref r1.report
  let v := self.certificate
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← hash.encode s3
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s4
  let s5 := alloc.vec.Vec.deref v1
  alloc.slice.Slice.to_vec core.clone.CloneU8 s5

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::GroupKey}::from_stored]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.GroupKey.from_stored
  (stored : Slice Std.U8) :
  Result (core.result.Result signer.values.GroupKey error.Error)
  := do
  let o ← hash.spans stored 3#usize
  let r ← core.option.Option.ok_or o error.Error.BadKeyFile
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span) val
        0#usize
    let s1 ← hash.Span.of s stored
    let r1 ← signer.values.Committee.from_bytes s1
    let o1 ← core.result.Result.ok r1
    let r2 ← core.option.Option.ok_or o1 error.Error.BadKeyFile
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span)
          val 1#usize
      let s3 ← hash.Span.of s2 stored
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      let o2 ← signer.values.Reported.on val1 v
      let r3 ← core.option.Option.ok_or o2 error.Error.BadKeyFile
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Span)
            val 2#usize
        let s5 ← hash.Span.of s4 stored
        signer.values.GroupKey.certified val2 s5
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          signer.values.GroupKey (core.convert.FromSame error.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        signer.values.GroupKey (core.convert.FromSame error.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.values.GroupKey (core.convert.FromSame error.Error) residual

/-- [moulin_majority_full::signer::values::{moulin_majority_full::signer::values::GroupKey}::key_hash]:
    Source: 'moulin/majority-full/src/signer/values.rs' -/
def _root_.moulin_majority_full.signer.values.GroupKey.key_hash
  (self : signer.values.GroupKey) : Result (Array Std.U8 64#usize) := do
  ok self.hash

end moulin_majority_full
