-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.Forms
import Rust.ChainLocked.Funs.SchemeSrcKeys
import Rust.ChainLocked.Funs.SchemeSrcList
import Rust.ChainLocked.Funs.Session
import Rust.ChainLocked.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::judge::signature]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.signature
  (bytes1 : Slice Std.U8) : Result (Option chain_scheme.keys.Signature) := do
  let b ← bytes.bytes.Bytes.copy_from_slice bytes1
  chain_scheme.keys.Signature.new b

/-- [chain_locked::judge::unsigned]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.unsigned
  (vote : forms.Vote) : Result (Option chain_scheme.keys.Signature) := do
  let i ← forms.Vote.form vote
  if i = forms.PLAIN
  then
    let o ← forms.Vote.content vote chain_core.SIGNATURE
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      judge.signature s
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        chain_scheme.keys.Signature residual
  else ok none

/-- [chain_locked::judge::plain]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.plain
  {K : Type} (extKeysInst : ext.Keys K) (keys : K) (signer : Std.Usize)
  (body : Slice Std.U8) (vote : forms.Vote) :
  Result (Option held.Held)
  := do
  let o ← judge.unsigned vote
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      chain_scheme.keys.Signature.Insts.CoreConvertAsRefSliceU8.as_ref val
    let b ← extKeysInst.verify keys signer body s
    if b
    then ok (some (held.Held.Plain val))
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      held.Held residual

/-- [chain_locked::judge::sign]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.sign
  {K : Type} (extKeysInst : ext.Keys K) (keys : K) (body : Slice Std.U8) :
  Result (Option (forms.Vote × held.Held))
  := do
  let o ← extKeysInst.sign keys body
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      chain_scheme.keys.Signature.Insts.CoreConvertAsRefSliceU8.as_ref val
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let v ← forms.Vote.of forms.PLAIN s s1
    ok (some (v, held.Held.Plain val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (forms.Vote × held.Held) residual

/-- [chain_locked::judge::listed]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.listed
  {C : Type} (extChecksInst : ext.Checks C) (checks : C) (body : Slice Std.U8)
  (certificate : forms.Certificate) :
  Result Bool
  := do
  match certificate with
  | forms.Certificate.List list => extChecksInst.quorum checks body list
  | forms.Certificate.Salted _ _ => ok false
  | forms.Certificate.Signed _ => ok false

/-- [chain_locked::judge::bodies]: loop body 0:
    Source: 'locked/src/judge.rs' -/
@[rust_loop_body]
def _root_.chain_locked.judge.bodies_loop.body
  (claim : freshet.notarization.Claim) (signers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize signers j
    let i1 ← i + 1#usize
    let v ← freshet.notarization.Claim.statement claim i1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [chain_locked::judge::bodies]: loop 0:
    Source: 'locked/src/judge.rs' -/
@[rust_loop]
def _root_.chain_locked.judge.bodies_loop
  (iter : core.ops.range.Range Std.Usize) (claim : freshet.notarization.Claim)
  (signers : Slice Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => judge.bodies_loop.body claim signers iter1 out1)
    (iter, out)

/-- [chain_locked::judge::bodies]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.bodies
  (claim : freshet.notarization.Claim) (signers : Slice Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len signers
  judge.bodies_loop { start := 0#usize, «end» := i } claim signers
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [chain_locked::judge::{chain_locked::held::Scope}::row]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.Scope.row
  {K : Type} (extKeysInst : ext.Keys K) (self : held.Scope) (keys : K)
  (message : Slice Std.U8) (signer : Std.Usize) (vote : forms.Vote) :
  Result (Option held.Held)
  := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
  let i ← freshet.setting.Setting.first_len s.setting
  let i1 ← chain_core.SIGNATURE + i
  let o ← forms.Vote.content vote i1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let signed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        val { «end» := chain_core.SIGNATURE }
    let row ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) val { start := chain_core.SIGNATURE }
    let s1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
    let a ← session.Session.tab s1
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) row
        { «end» := 32#usize }
    let body ← freshet.notarization.statement a s2 message
    let s3 := alloc.vec.Vec.deref body
    let b ← extKeysInst.verify keys signer s3 signed
    if b
    then
      let o1 ← judge.signature signed
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 row
        ok (some (held.Held.Row val1 v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          held.Held residual
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      held.Held residual

/-- [chain_locked::judge::{chain_locked::held::Scope}::test]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.Scope.test
  {K : Type} (extKeysInst : ext.Keys K) (self : held.Scope) (keys : K)
  (finalize : Bool) (message : Slice Std.U8) (signer : Std.Usize)
  (body : Slice Std.U8) (vote : forms.Vote) :
  Result (Option held.Held)
  := do
  let form ← forms.Vote.form vote
  if form = forms.SALTED
  then
    if finalize
    then
      if form = forms.SIGNED
      then
        let s ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
        if signer < s.setting.n
        then
          let s1 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
          let i ← freshet.setting.Setting.second_len s1.setting
          let o ← forms.Vote.content vote i
          let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (some (held.Held.Share val))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              held.Held residual
        else judge.plain extKeysInst keys signer body vote
      else judge.plain extKeysInst keys signer body vote
    else judge.Scope.row extKeysInst self keys message signer vote
  else
    if form = forms.SIGNED
    then
      if finalize
      then
        let s ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
        if signer < s.setting.n
        then
          let s1 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
          let i ← freshet.setting.Setting.second_len s1.setting
          let o ← forms.Vote.content vote i
          let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (some (held.Held.Share val))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              held.Held residual
        else judge.plain extKeysInst keys signer body vote
      else judge.plain extKeysInst keys signer body vote
    else judge.plain extKeysInst keys signer body vote

/-- [chain_locked::judge::{chain_locked::held::Scope}::cast]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.Scope.cast
  {K : Type} (extKeysInst : ext.Keys K) (self : held.Scope) (keys : K)
  (finalize : Bool) (message : Slice Std.U8) (body : Slice Std.U8)
  (made : Option (alloc.vec.Vec Std.U8)) :
  Result (Option (forms.Vote × held.Held))
  := do
  match made with
  | none => judge.sign extKeysInst keys body
  | some made1 =>
    if finalize
    then
      let s := alloc.vec.Vec.deref made1
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v ← forms.Vote.of forms.SIGNED s s1
      ok (some (v, held.Held.Share made1))
    else
      let row ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) made1
      let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
      let a ← session.Session.tab s
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) row
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v { «end» := 32#usize }
      let v1 ← freshet.notarization.statement a s1 message
      let s2 := alloc.vec.Vec.deref v1
      let o ← extKeysInst.sign keys s2
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s3 ←
          chain_scheme.keys.Signature.Insts.CoreConvertAsRefSliceU8.as_ref val
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) row
        let s4 := alloc.vec.Vec.deref v2
        let v3 ← forms.Vote.of forms.SALTED s3 s4
        let v4 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) row
        let s5 := alloc.vec.Vec.deref v4
        let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
        ok (some (v3, held.Held.Row val v5))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (forms.Vote × held.Held) residual

/-- [chain_locked::judge::{chain_locked::held::Scope}::opened]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.Scope.opened
  {C : Type} (extChecksInst : ext.Checks C) (self : held.Scope) (checks : C)
  (message : Slice Std.U8) (list : chain_scheme.list.List)
  (opened : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Std.U8) × freshet.notarization.Opened))
  := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
  let s1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
  let a ← session.Session.tab s1
  let s2 ← lift (Array.to_slice a)
  let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  let head1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head opened
  let s3 := alloc.vec.Vec.deref head1
  let r ← freshet.notarization.Claim.read s.setting message s3
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← chain_scheme.list.List.bytes list
    let s4 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    let o1 ← chain_core.list.signers s.setting.n s.setting.t s4
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s5 := alloc.vec.Vec.deref val1
      let s6 := alloc.vec.Vec.deref val1
      let v ← judge.bodies val s6
      let s7 := alloc.vec.Vec.deref v
      let b1 ← extChecksInst.each checks s5 s7 list
      if b1
      then let o2 ← freshet.notarization.Claim.accept val
           ok (some (head1, o2))
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × freshet.notarization.Opened) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × freshet.notarization.Opened) residual

/-- [chain_locked::judge::{chain_locked::held::Scope}::accepts]:
    Source: 'locked/src/judge.rs' -/
def _root_.chain_locked.judge.Scope.accepts
  {C : Type} (extChecksInst : ext.Checks C) (self : held.Scope) (checks : C)
  (finalize : Bool) (message : Slice Std.U8) (body : Slice Std.U8)
  (certificate : forms.Certificate) :
  Result (Bool × (Option ((alloc.vec.Vec Std.U8) ×
    freshet.notarization.Opened)))
  := do
  match certificate with
  | forms.Certificate.List list =>
    let b ← extChecksInst.quorum checks body list
    ok (b, none)
  | forms.Certificate.Salted list bytes1 =>
    let opened ←
      if finalize
      then ok none
      else
        do
        let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
        judge.Scope.opened extChecksInst self checks message list s
    let b := core.option.Option.is_some opened
    ok (b, opened)
  | forms.Certificate.Signed bytes1 =>
    if finalize
    then
      let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
      let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
      let b ← freshet.card.Carded.verify s.carded message s1
      ok (b, none)
    else ok (false, none)

end chain_locked
