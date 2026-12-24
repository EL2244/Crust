-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedShape
import Rust.MoulinMajorityFull.Types.PackedSlots
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::given::GivenTable]
    Source: 'moulin/majority-full/src/packed/given.rs' -/
structure packed.given.GivenTable (F : Type) where
  count : Std.Usize
  width : Std.Usize
  f : Std.Usize
  weights : alloc.vec.Vec F

/-- [moulin_majority_full::packed::given::Gives]
    Source: 'moulin/majority-full/src/packed/given.rs' -/
structure packed.given.Gives where
  shape : packed.shape.Shape
  reader : packed.slots.SlotReader field.Fp
  to_parties : packed.given.GivenTable field.Fp
  to_signers : packed.given.GivenTable field.Fp

end moulin_majority_full
