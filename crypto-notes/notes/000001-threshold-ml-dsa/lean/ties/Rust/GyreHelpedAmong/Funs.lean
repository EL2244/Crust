-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedAmong.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::sign::among::within]: loop body 0:
    Source: 'gyre-helped/src/sign/among.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.sign.among.within_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some q =>
    if all
    then
      let i ← Slice.index_usize a q
      let i1 ← hand_off.place_of b i
      let i2 := Slice.len b
      ok (cont (iter1, i1 < i2))
    else ok (cont (iter1, false))

/-- [gyre_helped::sign::among::within]: loop 0:
    Source: 'gyre-helped/src/sign/among.rs' -/
@[rust_loop]
def _root_.gyre_helped.sign.among.within_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => sign.among.within_loop.body a b iter1 all1)
    (iter, all)

/-- [gyre_helped::sign::among::within]:
    Source: 'gyre-helped/src/sign/among.rs' -/
def _root_.gyre_helped.sign.among.within
  (a : Slice Std.U32) (b : Slice Std.U32) : Result Bool := do
  let i := Slice.len a
  sign.among.within_loop { start := 0#usize, «end» := i } a b true

/-- [gyre_helped::sign::among::{gyre_helped::sign::Signer}::held_for_others]:
    Source: 'gyre-helped/src/sign/among.rs' -/
def _root_.gyre_helped.sign.among.Signer.held_for_others
  (self : sign.Signer) (signers : Slice Std.U32) (incoming : Slice Std.U8) :
  Result Bool
  := do
  let r ← wire.Reader.new incoming
  let (r1, _) ← sign.read_name r
  match r1 with
  | core.result.Result.Ok t =>
    let (label, group, lane) := t
    let i ← sign.Signer.find self label group lane
    let i1 := alloc.vec.Vec.len self.attempts
    if i = i1
    then ok false
    else
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          sign.Attempt) self.attempts i
      let s := alloc.vec.Vec.deref a.share.signers
      let b ← sign.among.within s signers
      let b1 : Bool ←
        if b
        then
          let s1 := alloc.vec.Vec.deref a.share.signers
          sign.among.within signers s1
        else ok false
      ok (¬ b1)
  | core.result.Result.Err _ => ok false

/-- [gyre_helped::sign::among::{gyre_helped::sign::Signer}::round1_among]:
    Source: 'gyre-helped/src/sign/among.rs' -/
def _root_.gyre_helped.sign.among.Signer.round1_among
  (self : sign.Signer) («public» : key.Public) (signers : Slice Std.U32)
  (formatted : Slice Std.U8) (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) wire.Abort) × sign.Signer)
  := do
  let b ← sign.among.Signer.held_for_others self signers incoming
  if b
  then ok (core.result.Result.Err wire.Abort.Message, self)
  else sign.Signer.round1 self «public» formatted incoming

end gyre_helped
