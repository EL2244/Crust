-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaCopy.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : yedoma.Ext]

/-- [yedoma::import::copy::keep]:
    Source: 'yedoma/src/import/copy.rs' -/
def _root_.yedoma.import.copy.keep
  (sk : Slice Std.U8) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i := Slice.len sk
  let i1 ← i + 64#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 sk
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let v4 ← seed_engine.hash.end (Rust.toStr "yedoma/kept") v3
  ok (deref_mut_back1 v4)

/-- [yedoma::import::copy::test_copy]:
    Source: 'yedoma/src/import/copy.rs' -/
def _root_.yedoma.import.copy.test_copy
  (profile1 : profile.Profile) (kept : Slice Std.U8)
  (tr : Array Std.U8 64#usize) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let b ← profile.Profile.valid profile1
  if b
  then
    let o ← seed_engine.hash.whole (Rust.toStr "yedoma/kept") kept
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
    | some len =>
      let sk ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) kept
          { «end» := len }
      let i := Slice.len sk
      let i1 ← mldsa.params.Set.sk_len mldsa.params.Set.MlDsa65
      if i != i1
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let parts ← mldsa.encode.sk_decode mldsa.params.Set.MlDsa65 sk
        let a := Array.repeat 64#usize 0#u8
        let r ← yedoma.import.checked profile1 a parts
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let b1 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
              val.tr tr
          if b1
          then ok (core.result.Result.Ok ())
          else ok (core.result.Result.Err seed_engine.Abort.Order)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

end yedoma
