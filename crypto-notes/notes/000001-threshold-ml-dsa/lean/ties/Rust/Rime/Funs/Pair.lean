-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Coordinator
import Rust.Rime.Funs.Gate
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Session
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::pair::serves]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.serves (row : params.Row) : Result Bool := do
  let f ← params.Row.form row
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Masked
  let f1 ← params.Row.form row
  let b1 ← params.Form.Insts.CoreCmpPartialEqForm.eq f1 params.Form.Flags
  ok ((row.t = 2#u16) && (b || b1))

/-- [rime::pair::value_len]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.value_len (bound : Bool) : Result Std.Usize := do
  let i ← lift (core.convert.num.FromUsizeBool.from bound)
  let i1 ← gate.PASS * i
  gate.GATE + i1

/-- [rime::pair::{rime::session::Signer}::read_pair]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.Signer.read_pair
  (self : session.Signer) (c : session.Committed) (request : Slice Std.U8) :
  Result (core.result.Result (session.Pending × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let len ← pair.value_len self.g.row.bound
  let i := Slice.len request
  let b ← pair.serves self.g.row
  if (i < len) || (¬ b)
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len request
    let «at» ← i1 - len
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
        { «end» := «at» }
    let r ← session.Signer.read_reveal self c s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
          { start := «at» }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      ok (core.result.Result.Ok (val, v))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Pending × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual

/-- [rime::pair::ordered]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.ordered
  (first : Bool) (mine : Slice Std.U8) (theirs : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if first
  then pack.join mine theirs
  else pack.join theirs mine

/-- [rime::pair::{rime::session::Signer}::reveal_early]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.Signer.reveal_early
  (self : session.Signer) (q : session.Pending) (gid : Array Std.U8 64#usize)
  (signers : Std.U16) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (other : Slice Std.U8) :
  Result (core.result.Result (session.Revealed × (wipe.Wiped (alloc.vec.Vec
    Std.U8)) × (wipe.Wiped (alloc.vec.Vec Std.U8))) Abort)
  := do
  let i := Slice.len other
  let i1 ← pair.value_len self.g.row.bound
  if (i != i1) || (self.g.row.t != 2#u16)
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← session.Pending.impl.signers q
    let i3 ← sets.place i2 self.share.i
    let r ← session.Signer.reveal self q gid signers ctx msg
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, value) := val
      let (b, v) ←
        if self.g.row.bound
        then
          do
          let s := alloc.vec.Vec.deref value
          let v1 ← gate.clear_other other s
          ok (true, v1)
        else
          do
          let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 other
          ok (false, v1)
      let theirs ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let v1 ←
        if b
        then let s := alloc.vec.Vec.deref value
             gate.clear_other s other
        else alloc.vec.CloneVec.clone core.clone.CloneU8 value
      let mine ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) mine { «end» := 48#usize }
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) theirs { «end» := 48#usize }
      let v2 ← pair.ordered (i3 = 0#usize) s s1
      let sds ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
      let a ←
        session.Signer.handle
          {
            self
              with
              g := { self.g with row := { self.g.row with bound := b } }
          } r1
      let s2 ← lift (Array.to_slice a)
      let s3 := alloc.vec.Vec.deref sds
      let v3 ← pack.join s2 s3
      let head ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v3
      let s4 := alloc.vec.Vec.deref head
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) theirs { start := 48#usize }
      let v4 ← pack.join s4 s5
      let request ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v4
      let w ←
        wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) value
      ok (core.result.Result.Ok (r1, w, request))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Revealed × (wipe.Wiped (alloc.vec.Vec Std.U8)) × (wipe.Wiped
        (alloc.vec.Vec Std.U8))) (core.convert.FromSame Abort) residual

/-- [rime::pair::{rime::session::Signer}::reveal_and_sign]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.Signer.reveal_and_sign
  (self : session.Signer) (q : session.Pending) (gid : Array Std.U8 64#usize)
  (signers : Std.U16) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (other : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let r ← pair.Signer.reveal_early self q gid signers ctx msg other
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, value, request) := val
    let s := alloc.vec.Vec.deref value
    let s1 := alloc.vec.Vec.deref request
    let r2 ← session.Signer.sign self r1 s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s2 := alloc.vec.Vec.deref val1
      let v ← pack.join s s2
      ok (core.result.Result.Ok v)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual

/-- [rime::pair::{rime::session::Signer}::reveal_and_flag]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.Signer.reveal_and_flag
  (self : session.Signer) (q : session.Pending) (gid : Array Std.U8 64#usize)
  (signers : Std.U16) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (other : Slice Std.U8) :
  Result (core.result.Result (session.Flagged × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← pair.Signer.reveal_early self q gid signers ctx msg other
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, value, request) := val
    let s := alloc.vec.Vec.deref request
    let r2 ← session.Signer.flag self r1 s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (flagged, bits) := val1
      let s1 := alloc.vec.Vec.deref value
      let s2 := alloc.vec.Vec.deref bits
      let v ← pack.join s1 s2
      ok (core.result.Result.Ok (flagged, v))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (session.Flagged × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [rime::pair::{rime::coordinator::Session}::peer_reveal_len]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.Session.peer_reveal_len
  (self : coordinator.Session) : Result Std.Usize := do
  let b ← coordinator.Session.is_bound self
  pair.value_len b

/-- [rime::pair::{rime::coordinator::Session}::pair_request]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.Session.pair_request
  (self : coordinator.Session) (g : group.Group) (own : Std.U16)
  (reveal_request : Slice Std.U8) (own_value : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let b ← pair.serves g.row
  if b
  then
    let i ← pair.Session.peer_reveal_len self
    let r ← coordinator.Session.test_early self g own own_value i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ← pack.join reveal_request own_value
      ok (core.result.Result.Ok v)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime::pair::{rime::coordinator::Session}::split_reply]:
    Source: 'rime/src/pair.rs' -/
def _root_.rime.pair.Session.split_reply
  (self : coordinator.Session) (peer : Std.U16) (reply : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let a ← pack.sender peer reply
  let r ← pack.Reader.new a
  let i ← pair.Session.peer_reveal_len self
  let (r1, r2) ← pack.Reader.take r reply i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, _) ← pack.Reader.rest r2 reply
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

end rime
