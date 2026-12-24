-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Chain.Types
import Rust.Chain.Ext
import Rust.Chain.Funs.Bytes
import Rust.Chain.Funs.Committee
import Rust.Chain.Funs.Vote
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

variable [X : Ext]

/-- [chain_core::evidence::rivals]:
    Source: 'core/src/evidence.rs' -/
def _root_.chain_core.evidence.rivals (a : vote.Proposal) (b : vote.Proposal) : Result Bool := do
  if a.epoch = b.epoch
  then
    if a.view = b.view
    then
      if a.parent != b.parent
      then ok true
      else
        let s := alloc.vec.Vec.deref a.payload
        let s1 := alloc.vec.Vec.deref b.payload
        let b1 ← bytes.same s s1
        ok (¬ b1)
    else ok false
  else ok false

/-- [chain_core::evidence::conflict]:
    Source: 'core/src/evidence.rs' -/
def _root_.chain_core.evidence.conflict (a : vote.Subject) (b : vote.Subject) : Result Bool := do
  match a with
  | vote.Subject.Notarize p =>
    match b with
    | vote.Subject.Notarize r => evidence.rivals p r
    | vote.Subject.Nullify _ _ => ok false
    | vote.Subject.Finalize _ => ok false
  | vote.Subject.Nullify epoch view =>
    match b with
    | vote.Subject.Notarize _ => ok false
    | vote.Subject.Nullify _ _ => ok false
    | vote.Subject.Finalize r =>
      if r.epoch = epoch
      then ok (r.view = view)
      else ok false
  | vote.Subject.Finalize p =>
    match b with
    | vote.Subject.Notarize _ => ok false
    | vote.Subject.Nullify epoch view =>
      if p.epoch = epoch
      then ok (p.view = view)
      else ok false
    | vote.Subject.Finalize r => evidence.rivals p r

/-- [chain_core::evidence::check]:
    Source: 'core/src/evidence.rs' -/
def _root_.chain_core.evidence.check
  (committee1 : committee.Committee) (domain : Array Std.U8 48#usize)
  (index : Std.Usize) (first : vote.Subject) (first_signature : Slice Std.U8)
  (second : vote.Subject) (second_signature : Slice Std.U8) :
  Result Bool
  := do
  let i ← committee.Committee.size committee1
  if index >= i
  then ok false
  else
    let b ← evidence.conflict first second
    if b
    then
      let s ← committee.Committee.impl.members committee1
      let m ← Slice.index_usize s index
      let s1 ← lift (Array.to_slice m.key)
      let v ← vote.body first
      let s2 := alloc.vec.Vec.deref v
      let v1 ← vote.message domain index s2
      let s3 := alloc.vec.Vec.deref v1
      let b1 ← ext.verify s1 s3 first_signature
      if b1
      then
        let s4 ← lift (Array.to_slice m.key)
        let v2 ← vote.body second
        let s5 := alloc.vec.Vec.deref v2
        let v3 ← vote.message domain index s5
        let s6 := alloc.vec.Vec.deref v3
        ext.verify s4 s6 second_signature
      else ok false
    else ok false

end chain_core
