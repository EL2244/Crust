-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.Forms
import Rust.ChainLocked.Funs.RelaySrcLayout
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::cut::shorten]:
    Source: 'locked/src/cut.rs' -/
def _root_.chain_locked.cut.shorten (message : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i ← forms.VOTE
  let count ← forms.zeros message i
  let i1 := Slice.len message
  let i2 ← i1 - count
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) message { «end» := i2 }
  let short ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i3 ← lift (UScalar.cast .U16 count)
  let a ← lift (core.num.U16.to_be_bytes i3)
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 short s1

/-- [chain_locked::cut::restore]:
    Source: 'locked/src/cut.rs' -/
def _root_.chain_locked.cut.restore
  (short : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let i := Slice.len short
  if i < 2#usize
  then ok none
  else
    let i1 := Slice.len short
    let kept ← i1 - 2#usize
    let i2 ← Slice.index_usize short kept
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← 256#usize * i3
    let i5 ← kept + 1#usize
    let i6 ← Slice.index_usize short i5
    let i7 ← lift (UScalar.cast .Usize i6)
    let count ← i4 + i7
    let i8 ← forms.VOTE
    if count > i8
    then ok none
    else
      let i9 ← kept + count
      let whole := alloc.vec.Vec.with_capacity Std.U8 i9
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) short
          { «end» := kept }
      let whole1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 whole s
      let i10 ← kept + count
      let whole2 ← alloc.vec.Vec.resize core.clone.CloneU8 whole1 i10 0#u8
      ok (some whole2)

/-- [chain_locked::cut::frame]:
    Source: 'locked/src/cut.rs' -/
def _root_.chain_locked.cut.frame
  (n : Std.Usize) (body : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← core.slice.Slice.is_empty body
  if b
  then ok none
  else
    let i ← Slice.index_usize body 0#usize
    if i = forms.SIGNED
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
          { «end» := 1#usize }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ok (some v)
    else
      let i1 ← Slice.index_usize body 0#usize
      if i1 = forms.SALTED
      then
        let i2 := Slice.len body
        let o ← lift (Usize.checked_sub i2 chain_core.SIGNATURE)
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
              { «end» := val }
          ext.frame n s
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U8) residual
      else ext.frame n body

/-- [chain_locked::cut::shape]:
    Source: 'locked/src/cut.rs' -/
def _root_.chain_locked.cut.shape
  (n : Std.Usize) (frame : Slice Std.U8) :
  Result (Option chain_relay.layout.Shape)
  := do
  let b ← core.slice.Slice.is_empty frame
  if b
  then ok none
  else
    let i ← Slice.index_usize frame 0#usize
    if i = forms.PLAIN
    then ext.shape n frame
    else
      let i1 ← Slice.index_usize frame 0#usize
      if i1 = forms.SALTED
      then
        let o ← ext.shape n frame
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let v ← alloc.vec.Vec.push val.signers chain_relay.layout.NOBODY
          ok (some { val with signers := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            chain_relay.layout.Shape residual
      else
        let i2 ← Slice.index_usize frame 0#usize
        if i2 = forms.SIGNED
        then
          let i3 := Slice.len frame
          if i3 = 1#usize
          then
            let s ←
              lift (Array.to_slice
                (Array.make 1#usize [ chain_relay.layout.NOBODY ]))
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
            let i4 ← freshet.FINAL_LEN
            ok (some
              { signers := v, part := i4, head := 1#usize, tail := 0#usize })
          else ok none
        else ok none

/-- [chain_locked::cut::part]:
    Source: 'locked/src/cut.rs' -/
def _root_.chain_locked.cut.part (vote : Slice Std.U8) : Result (Option (Slice Std.U8)) := do
  let i := Slice.len vote
  if i > chain_core.SIGNATURE
  then
    let i1 := Slice.len vote
    let i2 ← forms.VOTE
    let i3 ← i2 + 2#usize
    if i1 <= i3
    then
      let i4 ← Slice.index_usize vote 0#usize
      if i4 != forms.SIGNED
      then
        let i5 ← 1#usize + chain_core.SIGNATURE
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) vote
            { start := 1#usize, «end» := i5 }
        ok (some s)
      else ok none
    else ok none
  else ok none

end chain_locked
