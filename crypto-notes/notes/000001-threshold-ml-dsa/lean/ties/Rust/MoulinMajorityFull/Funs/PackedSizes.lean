-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Audit
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.PackedSizes
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::sizes::per]:
    Source: 'moulin/majority-full/src/packed/sizes.rs' -/
def _root_.moulin_majority_full.packed.sizes.per
  (count : Std.Usize) (width : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil count width

/-- [moulin_majority_full::packed::sizes::{moulin_majority_full::packed::sizes::PackedSizes}::new]:
    Source: 'moulin/majority-full/src/packed/sizes.rs' -/
def _root_.moulin_majority_full.packed.sizes.PackedSizes.new
  (attempts : Std.Usize) (k : Std.Usize) :
  Result packed.sizes.PackedSizes
  := do
  let c ← packed.sizes.per 256#usize k
  let groups ← packed.sizes.per attempts k
  let i ← 11#usize * c
  let polynomials ← i * attempts
  let i1 ← 11#usize * c
  let i2 ← audit.candidates task.Kind.Packed attempts
  let cx ← i1 * i2
  let i3 ← 22#usize * polynomials
  let i4 ← 764#usize * groups
  let signs ← i3 + i4
  let i5 ← 3#usize * polynomials
  let i6 ← 1929#usize * groups
  let masks ← i5 + i6
  let i7 ← 82#usize * polynomials
  let i8 ← 3457#usize * groups
  let i9 ← i7 + i8
  let i10 ← i9 + c
  let first ← i10 + 1#usize
  let i11 ← 2816#usize * attempts
  if first > i11
  then ok { c, groups, polynomials, cx, signs, masks, products := first }
  else
    let products ← 2816#usize * attempts
    ok { c, groups, polynomials, cx, signs, masks, products }

end moulin_majority_full
