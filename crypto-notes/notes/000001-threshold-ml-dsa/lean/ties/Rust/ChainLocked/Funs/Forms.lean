-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.SchemeSrcList
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::forms::zeros]: loop body 0:
    Source: 'locked/src/forms.rs' -/
@[rust_loop_body]
def _root_.chain_locked.forms.zeros_loop.body
  (bytes1 : Slice Std.U8) (most : Std.Usize) (count : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if count < most
  then
    let i := Slice.len bytes1
    if count < i
    then
      let i1 := Slice.len bytes1
      let i2 ← i1 - 1#usize
      let i3 ← i2 - count
      let i4 ← Slice.index_usize bytes1 i3
      if i4 = 0#u8
      then let count1 ← count + 1#usize
           ok (cont count1)
      else ok (done count)
    else ok (done count)
  else ok (done count)

/-- [chain_locked::forms::zeros]: loop 0:
    Source: 'locked/src/forms.rs' -/
@[rust_loop]
def _root_.chain_locked.forms.zeros_loop
  (bytes1 : Slice Std.U8) (most : Std.Usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun count1 => forms.zeros_loop.body bytes1 most count1)
    count

/-- [chain_locked::forms::zeros]:
    Source: 'locked/src/forms.rs' -/
@[reducible]
def _root_.chain_locked.forms.zeros
  (bytes1 : Slice Std.U8) (most : Std.Usize) : Result Std.Usize := do
  forms.zeros_loop bytes1 most 0#usize

/-- [chain_locked::forms::VOTE]
    Source: 'locked/src/forms.rs' -/
@[global_simps, irreducible]
def _root_.chain_locked.forms.VOTE : Result Std.Usize := do
  let i ← 1#usize + chain_core.SIGNATURE
  let i1 ← i + 48#usize
  let i2 ← 26#usize * 43#usize
  let i3 ← i1 + i2
  let i4 ← 10#usize * 128#usize
  i3 + i4

/-- [chain_locked::forms::SIGNED]
    Source: 'locked/src/forms.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.forms.SIGNED : Std.U8 := 2#u8

/-- [chain_locked::forms::SALTED]
    Source: 'locked/src/forms.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.forms.SALTED : Std.U8 := 1#u8

/-- [chain_locked::forms::PLAIN]
    Source: 'locked/src/forms.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.forms.PLAIN : Std.U8 := 0#u8

/-- [chain_locked::forms::opened_size]:
    Source: 'locked/src/forms.rs' -/
def _root_.chain_locked.forms.opened_size (n : Std.Usize) : Result Std.Usize := do
  let i ← chain_core.committee.faults n
  let i1 ← i + 1#usize
  26#usize * i1

/-- [chain_locked::forms::{chain_locked::forms::Vote}::trimmed]:
    Source: 'locked/src/forms.rs' -/
def _root_.chain_locked.forms.Vote.trimmed (bytes1 : Slice Std.U8) : Result forms.Vote := do
  let i := Slice.len bytes1
  let i1 := Slice.len bytes1
  let i2 ← forms.zeros bytes1 i1
  let i3 ← i - i2
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes1 { «end» := i3 }
  let b ← bytes.bytes.Bytes.copy_from_slice s
  ok b

/-- [chain_locked::forms::{chain_locked::forms::Vote}::of]:
    Source: 'locked/src/forms.rs' -/
def _root_.chain_locked.forms.Vote.of
  (form : Std.U8) (first : Slice Std.U8) (second : Slice Std.U8) :
  Result forms.Vote
  := do
  let bytes1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) form
  let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 first
  let bytes3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes2 second
  let i := alloc.vec.Vec.len bytes3
  let i1 ← forms.VOTE
  massert (i <= i1)
  let s := alloc.vec.Vec.deref bytes3
  forms.Vote.trimmed s

/-- [chain_locked::forms::{chain_locked::forms::Vote}::form]:
    Source: 'locked/src/forms.rs' -/
def _root_.chain_locked.forms.Vote.form (self : forms.Vote) : Result Std.U8 := do
  let b ← bytes.bytes.Bytes.is_empty self
  if b
  then ok forms.PLAIN
  else
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref self
    Slice.index_usize s 0#usize

/-- [chain_locked::forms::{chain_locked::forms::Vote}::content]:
    Source: 'locked/src/forms.rs' -/
def _root_.chain_locked.forms.Vote.content
  (self : forms.Vote) (len : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← bytes.bytes.Bytes.is_empty self
  let content ←
    if b
    then ok (alloc.vec.Vec.new Std.U8)
    else
      do
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref self
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
          { start := 1#usize }
      alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let i := alloc.vec.Vec.len content
  if i > len
  then ok none
  else
    let content1 ← alloc.vec.Vec.resize core.clone.CloneU8 content len 0#u8
    ok (some content1)

/-- [chain_locked::forms::{impl core::clone::Clone for chain_locked::forms::Certificate}::clone]:
    Source: 'locked/src/forms.rs' -/
def _root_.chain_locked.forms.Certificate.Insts.CoreCloneClone.clone
  (self : forms.Certificate) : Result forms.Certificate := do
  match self with
  | forms.Certificate.List __self_0 =>
    let l ← chain_scheme.list.List.Insts.CoreCloneClone.clone __self_0
    ok (forms.Certificate.List l)
  | forms.Certificate.Salted __self_0 __self_1 =>
    let l ← chain_scheme.list.List.Insts.CoreCloneClone.clone __self_0
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_1
    ok (forms.Certificate.Salted l b)
  | forms.Certificate.Signed __self_0 =>
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_0
    ok (forms.Certificate.Signed b)

/-- [chain_locked::forms::{impl core::cmp::PartialEq<chain_locked::forms::Certificate> for chain_locked::forms::Certificate}::eq]:
    Source: 'locked/src/forms.rs' -/
def _root_.chain_locked.forms.Certificate.Insts.CoreCmpPartialEqCertificate.eq
  (self : forms.Certificate) (other : forms.Certificate) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | forms.Certificate.List __self_0 =>
      match other with
      | forms.Certificate.List __arg1_0 =>
        chain_scheme.list.List.Insts.CoreCmpPartialEqList.eq __self_0 __arg1_0
      | forms.Certificate.Salted _ _ => fail panic
      | forms.Certificate.Signed _ => fail panic
    | forms.Certificate.Salted __self_0 __self_1 =>
      match other with
      | forms.Certificate.List _ => fail panic
      | forms.Certificate.Salted __arg1_0 __arg1_1 =>
        let b ←
          chain_scheme.list.List.Insts.CoreCmpPartialEqList.eq __self_0
            __arg1_0
        if b
        then bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_1 __arg1_1
        else ok false
      | forms.Certificate.Signed _ => fail panic
    | forms.Certificate.Signed __self_0 =>
      match other with
      | forms.Certificate.List _ => fail panic
      | forms.Certificate.Salted _ _ => fail panic
      | forms.Certificate.Signed __arg1_0 =>
        bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_0 __arg1_0
  else ok false

/-- Trait implementation: [chain_locked::forms::{impl core::cmp::PartialEq<chain_locked::forms::Certificate> for chain_locked::forms::Certificate}]
    Source: 'locked/src/forms.rs' -/
@[reducible]
impl_def forms.Certificate.Insts.CoreCmpPartialEqCertificate :
  core.cmp.PartialEq forms.Certificate forms.Certificate := {
  eq := forms.Certificate.Insts.CoreCmpPartialEqCertificate.eq
  ne := core.cmp.PartialEq.ne.trait_default
    forms.Certificate.Insts.CoreCmpPartialEqCertificate
}

/-- [chain_locked::forms::{chain_locked::forms::Certificate}::bytes]:
    Source: 'locked/src/forms.rs' -/
def _root_.chain_locked.forms.Certificate.bytes
  (self : forms.Certificate) : Result (alloc.vec.Vec Std.U8) := do
  match self with
  | forms.Certificate.List list =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) forms.PLAIN
    let b ← chain_scheme.list.List.bytes list
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  | forms.Certificate.Salted list opened =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) forms.SALTED
    let b ← chain_scheme.list.List.bytes list
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref opened
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let i := alloc.vec.Vec.len out2
    let i1 ← bytes.bytes.Bytes.len opened
    let i2 ← chain_core.SIGNATURE - i1
    let i3 ← i + i2
    alloc.vec.Vec.resize core.clone.CloneU8 out2 i3 0#u8
  | forms.Certificate.Signed bytes1 =>
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) forms.SIGNED
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [chain_locked::forms::unpadded]:
    Source: 'locked/src/forms.rs' -/
def _root_.chain_locked.forms.unpadded
  (n : Std.Usize) (padded : Slice Std.U8) : Result (Option Std.Usize) := do
  let size ← forms.opened_size n
  if size > chain_core.SIGNATURE
  then ok none
  else
    let i ← chain_core.SIGNATURE - size
    let i1 ← forms.zeros padded i
    let i2 ← chain_core.SIGNATURE - size
    if i1 < i2
    then ok none
    else ok (some size)

end chain_locked
