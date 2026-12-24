-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::widen::per]:
    Source: 'moulin/majority-full/src/packed/widen.rs' -/
def _root_.moulin_majority_full.packed.widen.per
  (count : Std.Usize) (width : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil count width

/-- [moulin_majority_full::packed::widen::widen]:
    Source: 'moulin/majority-full/src/packed/widen.rs' -/
def _root_.moulin_majority_full.packed.widen.widen
  (f : Std.Usize) (least : Std.Usize) (allowed : Slice Std.U8) (wide : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Std.Usize × Std.Usize)
  := do
  let w ← if wide
          then ok (Slice.len allowed)
          else ok least
  let i := Slice.len allowed
  let signers ← if w < i
                then ok w
                else ok (Slice.len allowed)
  let i1 := Slice.len allowed
  let i2 ← i1 + 1#usize
  let i3 ← 2#usize * f
  let most ←
    if i2 < i3
    then ok 0#usize
    else
      do
      let i4 := Slice.len allowed
      let i5 ← i4 + 1#usize
      let i6 ← 2#usize * f
      let i7 ← i5 - i6
      i7 / 2#usize
  if f < 3#usize
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) allowed
        { «end» := signers }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (v, 1#usize, w)
  else
    if most < 2#usize
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) allowed
          { «end» := signers }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ok (v, 1#usize, w)
    else
      let i4 ← packed.widen.per 256#usize most
      let k ← packed.widen.per 256#usize i4
      let i5 ← f + k
      let i6 ← 2#usize * i5
      let wanted ← i6 - 1#usize
      let count ← if signers > wanted
                  then ok signers
                  else ok wanted
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) allowed
          { «end» := count }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ok (v, k, w)

end moulin_majority_full
