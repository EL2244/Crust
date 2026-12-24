-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Session
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::wanted::read_want]:
    Source: 'rime/src/wanted.rs' -/
def _root_.rime.wanted.read_want
  (b : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) (refusal : Abort) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← pack.Reader.new refusal
  let (r1, r2) ← pack.Reader.skip r b «at»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r3, _) ← pack.Reader.codes r2 b 1#usize count
    ok r3
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::wanted::no_pick]:
    Source: 'rime/src/wanted.rs' -/
def _root_.rime.wanted.no_pick : Result (Option steer.Pick) := do
  ok none

/-- [rime::wanted::keep]: loop body 0:
    Source: 'rime/src/wanted.rs' -/
@[rust_loop_body]
def _root_.rime.wanted.keep_loop.body
  (want : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (picks : Slice (Option steer.Pick)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    steer.Pick))) (Slice (Option steer.Pick)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done picks)
  | some k =>
    let i ← Slice.index_usize want k
    if i = 0#u8
    then
      let o1 ← wanted.no_pick
      let (o2, index_mut_back) ← Slice.index_mut_usize picks k
      let picks1 := index_mut_back o2
      let s ← Slice.update picks1 k o1
      ok (cont (iter1, s))
    else ok (cont (iter1, picks))

/-- [rime::wanted::keep]: loop 0:
    Source: 'rime/src/wanted.rs' -/
@[rust_loop]
def _root_.rime.wanted.keep_loop
  (iter : core.ops.range.Range Std.Usize) (want : Slice Std.U8)
  (picks : Slice (Option steer.Pick)) :
  Result (Slice (Option steer.Pick))
  := do
  loop
    (fun (iter1, picks1) => wanted.keep_loop.body want iter1 picks1)
    (iter, picks)

/-- [rime::wanted::keep]:
    Source: 'rime/src/wanted.rs' -/
def _root_.rime.wanted.keep
  (want : Slice Std.U8) (picks : Slice (Option steer.Pick)) :
  Result (Slice (Option steer.Pick))
  := do
  let i := Slice.len picks
  wanted.keep_loop { start := 0#usize, «end» := i } want picks

/-- [rime::wanted::{rime::session::Signer}::sign_wanted]:
    Source: 'rime/src/wanted.rs' -/
def _root_.rime.wanted.Signer.sign_wanted
  (self : session.Signer) (r : session.Revealed) (request : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × wanted.Picks) Abort)
  := do
  let len ← core.num.Usize.div_ceil self.g.row.attempts 8#usize
  let b ← params.Suite.shaped self.g.row.suite
  if (¬ self.g.row.wanted) || b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i := Slice.len request
    if i < len
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i1 := Slice.len request
      let «at» ← i1 - len
      let r1 ←
        wanted.read_want request «at» self.g.row.attempts Abort.Malformed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
            { «end» := «at» }
        let r2 ← session.Signer.steer self r s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (all, lb) := val1
          let s1 := alloc.vec.Vec.deref val
          let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
          let s3 ← wanted.keep s1 s2
          let all1 := deref_mut_back s3
          let s4 := alloc.vec.Vec.deref all1
          let value ← session.Signer.signed self r lb s4
          ok (core.result.Result.Ok (value,
            {
              gid := self.g.gid,
              mu := r.mu,
              cms := r.cms,
              sum := r.sum,
              all := all1
            }))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec Std.U8) × wanted.Picks) (core.convert.FromSame
            Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec Std.U8) × wanted.Picks) (core.convert.FromSame Abort)
          residual

end rime
