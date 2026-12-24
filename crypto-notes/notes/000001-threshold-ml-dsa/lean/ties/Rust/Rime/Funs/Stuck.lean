-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Session
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::stuck::unless_stuck]:
    Source: 'rime/src/stuck.rs' -/
def _root_.rime.stuck.unless_stuck
  {S : Type} {O : Type} (request : Slice Std.U8)
  (made : core.result.Result (S × O × (alloc.vec.Vec Std.U8)) Abort) :
  Result (core.result.Result (S × O × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch made
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, _, reply) := val
    let i := Slice.len request
    if i >= 64#usize
    then
      let i1 := alloc.vec.Vec.len reply
      if i1 >= 64#usize
      then
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
            { «end» := 64#usize }
        let i2 := alloc.vec.Vec.len reply
        let i3 ← i2 - 64#usize
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) reply { start := i3 }
        let b ← wipe.same s s1
        let b1 ← ct.open core.core.marker.CopyBool b
        if b1
        then
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) reply
          ok (core.result.Result.Err Abort.Refused)
        else ok (core.result.Result.Ok val)
      else ok (core.result.Result.Ok val)
    else ok (core.result.Result.Ok val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (S × O × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual

/-- [rime::stuck::{rime::session::Signer}::hedged]:
    Source: 'rime/src/stuck.rs' -/
def _root_.rime.stuck.Signer.hedged
  (self : session.Signer) (o : session.Offer) (request : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let f ← params.Row.form self.g.row
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Open
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let f1 ← params.Row.form self.g.row
    let b1 ← params.Form.Insts.CoreCmpPartialEqForm.eq f1 params.Form.Clear
    if b1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i := Slice.len request
      if i < 96#usize
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let b2 ← session.Signer.owns self o.owner
        if b2
        then
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) request
              { «end» := 64#usize }
          let s1 ← lift (Array.to_slice o.hd)
          let b3 ← wipe.same s s1
          if b3
          then
            let s2 ←
              lift (Array.to_slice
                (Array.make 5#usize [ 104#u8, 101#u8, 100#u8, 103#u8, 101#u8 ]))
            let f2 ← frame.hk s2
            let a := self.seed
            let s3 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
            let f3 ← frame.Framed.part f2 s3
            let s4 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
                { start := 64#usize, «end» := 96#usize }
            let f4 ← frame.Framed.part f3 s4
            let s5 ← lift (Array.to_slice fresh)
            let f5 ← frame.Framed.part f4 s5
            let salt ← frame.Framed.public 32#usize f5
            let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 request
            let (s6, index_mut_back) ←
              alloc.vec.Vec.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
                { start := 64#usize, «end» := 96#usize }
            let s7 ← lift (Array.to_slice salt)
            let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
            let out1 := index_mut_back s8
            ok (core.result.Result.Ok out1)
          else ok (core.result.Result.Err Abort.Refused)
        else ok (core.result.Result.Err Abort.Refused)

end rime
