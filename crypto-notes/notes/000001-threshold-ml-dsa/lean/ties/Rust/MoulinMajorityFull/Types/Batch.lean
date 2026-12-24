-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Audit
import Rust.MoulinMajorityFull.Types.Circuit
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.Open
import Rust.MoulinMajorityFull.Types.PackedGiven
import Rust.MoulinMajorityFull.Types.PackedProgram
import Rust.MoulinMajorityFull.Types.PackedShape
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Secret
import Rust.MoulinMajorityFull.Types.Signing
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::batch::Ready]
    Source: 'moulin/majority-full/src/batch.rs' -/
structure batch.Ready where
  base : link.Base
  key_share : Array Std.U8 64#usize
  attempts : signing.Attempts

/-- [moulin_majority_full::batch::Prepared]
    Source: 'moulin/majority-full/src/batch.rs' -/
@[discriminant isize]
inductive batch.Prepared where
| Ready : batch.Ready → batch.Prepared
| Helped : alloc.vec.Vec Std.U8 → batch.Prepared

/-- [moulin_majority_full::batch::CoordinatorPart]
    Source: 'moulin/majority-full/src/batch.rs' -/
structure batch.CoordinatorPart where
  fresh : Array (Array Std.U8 64#usize) 2#usize
  first : link.received.Received

/-- Trait declaration: [moulin_majority_full::batch::Preparing]
    Source: 'moulin/majority-full/src/batch.rs' -/
structure batch.Preparing (Self : Type) where
  openOpenerInst : open.Opener Self
  audit : Self → moulin_majority_full.audit.Drawn → moulin_majority_full.audit.Rounding → link.received.Received → Slice
    field.Fq → link.received.Received → Result ((core.result.Result Unit End) ×
    Self)

/-- [moulin_majority_full::batch::Circuit]
    Source: 'moulin/majority-full/src/batch.rs' -/
structure batch.Circuit where
  blocks : alloc.vec.Vec circuit.Block
  coins : alloc.vec.Vec circuit.Coin

/-- [moulin_majority_full::batch::Revealed]
    Source: 'moulin/majority-full/src/batch.rs' -/
structure batch.Revealed where
  number : Std.Usize
  nx : Std.Usize
  u : program.Masked
  coin : program.Masked

/-- [moulin_majority_full::batch::Outputs]
    Source: 'moulin/majority-full/src/batch.rs' -/
structure batch.Outputs where
  m : secret.Secret (alloc.vec.Vec field.Fp)
  attempts : alloc.vec.Vec (Option (Std.Usize × (alloc.vec.Vec field.Fp) ×
    signing.Attempt))

/-- Trait declaration: [moulin_majority_full::packed::prepare::Images]
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
structure packed.prepare.Images (Self : Type) where
  images : Self → Slice field.Fq → Result (alloc.vec.Vec field.Fq)

/-- [moulin_majority_full::packed::prepare::Ground]
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
structure packed.prepare.Ground where
  shape : packed.shape.Shape
  own : alloc.vec.Vec Std.U8
  tables : Option (alloc.sync.Arc packed.given.Gives)

/-- [moulin_majority_full::packed::prepare::Flow]
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
structure packed.prepare.Flow where
  packed : moulin_majority_full.packed.program.Packed
  ground : moulin_majority_full.packed.prepare.Ground
  on : audit.Rounding
  attempts : Std.Usize
  cx : secret.Secret (alloc.vec.Vec field.Fp)
  mq : secret.Secret (alloc.vec.Vec field.Fq)
  m : program.Wires
  dy : alloc.vec.Vec field.Fq

/-- [moulin_majority_full::packed::prepare::Made]
    Source: 'moulin/majority-full/src/packed/prepare.rs' -/
structure packed.prepare.Made where
  nx : program.Wires
  revealed : alloc.vec.Vec field.Fp

end moulin_majority_full
