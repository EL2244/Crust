-- Written by code/translate.sh from the crate graupel-reshare. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelReshareStored.Types
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_reshare

variable [X : graupel_reshare.Ext]

/-- [graupel_reshare::dealt::{graupel_reshare::NewStored}::sealed]:
    Source: 'graupel/reshare/src/dealt.rs' -/
def _root_.graupel_reshare.dealt.NewStored.sealed
  (self : NewStored) («name» : Array Std.U8 129#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let tags ← NewStored.encode self
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) tags
  let i := alloc.vec.Vec.len v
  let i1 ← graupel.mark.NAME
  let i2 ← i1 + i
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i2
  let record ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) record
  let s ← lift (Array.to_slice «name»)
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
  let record1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) record1
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) tags
  let s1 := alloc.vec.Vec.deref v5
  let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s1
  let record2 := deref_mut_back1 v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) record2
  let s2 := alloc.vec.Vec.deref v7
  graupel.stored.seal s2

/-- [graupel_reshare::dealt::{graupel_reshare::NewStored}::unseal]:
    Source: 'graupel/reshare/src/dealt.rs' -/
def _root_.graupel_reshare.dealt.NewStored.unseal
  (bytes : Slice Std.U8) («name» : Array Std.U8 129#usize) :
  Result (core.result.Result NewStored graupel.Abort)
  := do
  let r ← graupel.stored.open bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len val
    let i1 ← graupel.mark.NAME
    if i < i1
    then ok (core.result.Result.Err graupel.Abort.BadTask)
    else
      let i2 ← graupel.mark.NAME
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) val
          { «end» := i2 }
      let b ←
        Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s «name»
      if b
      then ok (core.result.Result.Err graupel.Abort.BadTask)
      else
        let i3 ← graupel.mark.NAME
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) val
            { start := i3 }
        let r1 ← NewStored.decode s1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i4 ← graupel.mark.NAME
          let i5 ← i4 - 1#usize
          let i6 ← Array.index_usize «name» i5
          if val1.party = i6
          then ok (core.result.Result.Ok val1)
          else ok (core.result.Result.Err graupel.Abort.BadTask)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            NewStored (core.convert.FromSame graupel.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      NewStored (core.convert.FromSame graupel.Abort) residual

end graupel_reshare
