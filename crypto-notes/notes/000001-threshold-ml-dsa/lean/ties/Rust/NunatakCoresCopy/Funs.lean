-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCoresCopy.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : nunatak_cores.Ext]

/-- [nunatak_cores::import::copy::ended]:
    Source: 'nunatak-cores/src/import/copy.rs' -/
def _root_.nunatak_cores.import.copy.ended
  (label : Str) (key1 : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len key1
  let i1 ← i + 64#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 key1
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let v4 ← seed_engine.hash.end label v3
  ok (deref_mut_back1 v4)

/-- [nunatak_cores::import::copy::keep]:
    Source: 'nunatak-cores/src/import/copy.rs' -/
def _root_.nunatak_cores.import.copy.keep
  (sk : Slice Std.U8) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  nunatak_cores.import.copy.ended (Rust.toStr "nunatak-cores/owner-key") sk

/-- [nunatak_cores::import::copy::keep_link]:
    Source: 'nunatak-cores/src/import/copy.rs' -/
def _root_.nunatak_cores.import.copy.keep_link
  (key1 : Slice Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  nunatak_cores.import.copy.ended (Rust.toStr "nunatak-cores/link-key") key1

/-- [nunatak_cores::import::copy::read_link]:
    Source: 'nunatak-cores/src/import/copy.rs' -/
def _root_.nunatak_cores.import.copy.read_link
  (kept : Slice Std.U8) :
  Result (core.result.Result (Slice Std.U8) seed_engine.Abort)
  := do
  let o ← seed_engine.hash.whole (Rust.toStr "nunatak-cores/link-key") kept
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | some len =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) kept
        { «end» := len }
    ok (core.result.Result.Ok s)

/-- [nunatak_cores::import::copy::test_copy]:
    Source: 'nunatak-cores/src/import/copy.rs' -/
def _root_.nunatak_cores.import.copy.test_copy
  (profile1 : profile.Profile) (kept : Slice Std.U8)
  (tr : Array Std.U8 64#usize) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let b ← profile.Profile.valid profile1
  if b
  then
    let r ← nunatak_cores.import.secret_key kept
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let parts ← mldsa.encode.sk_decode mldsa.params.Set.MlDsa65 val
      let a := Array.repeat 64#usize 0#u8
      let r1 ← nunatak_cores.import.group_of profile1 a parts
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 val1.tr tr
        if b1
        then ok (core.result.Result.Ok ())
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

end nunatak_cores
