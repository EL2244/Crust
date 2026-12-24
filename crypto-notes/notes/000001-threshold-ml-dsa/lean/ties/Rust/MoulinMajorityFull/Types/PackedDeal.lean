-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedProgram
import Rust.MoulinMajorityFull.Types.PackedSums
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::deal::PackedDeals]
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
structure packed.deal.PackedDeals where
  parties : alloc.vec.Vec Std.U8
  plain : packed.sums.Layout
  kept : packed.sums.Layout
  kept_q : packed.sums.Layout
  covers : packed.sums.Layout
  k : Std.Usize
  width : Std.Usize
  mixing : Std.Usize
  tied : Std.Usize
  cx : Std.Usize
  signs : Std.Usize
  attempts : Std.Usize

/-- [moulin_majority_full::packed::deal::PackedPoints]
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
structure packed.deal.PackedPoints where
  plain : secret.Secret (alloc.vec.Vec field.Fp)
  kept : secret.Secret (alloc.vec.Vec field.Fp)
  kept_q : secret.Secret (alloc.vec.Vec field.Fq)
  covers : secret.Secret (alloc.vec.Vec field.Fp)
  layout : packed.program.Layout

/-- [moulin_majority_full::packed::deal::Made]
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
structure packed.deal.Made where
  plain : secret.Secret (alloc.vec.Vec field.Fp)
  kept : secret.Secret (alloc.vec.Vec field.Fp)
  kept_q : secret.Secret (alloc.vec.Vec field.Fq)
  covers : secret.Secret (alloc.vec.Vec field.Fp)

/-- [moulin_majority_full::packed::deal::Decoded]
    Source: 'moulin/majority-full/src/packed/deal.rs' -/
structure packed.deal.Decoded where
  plain : alloc.vec.Vec field.Fp
  kept : alloc.vec.Vec field.Fp
  kept_q : alloc.vec.Vec field.Fq
  told : alloc.vec.Vec field.Fp

end moulin_majority_full
