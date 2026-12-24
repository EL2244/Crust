-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::key::Made]
    Source: 'moulin/majority-full/src/key.rs' -/
structure key.Made where
  tied : secret.Secret (alloc.vec.Vec field.Fp)
  gm : secret.Secret (alloc.vec.Vec field.Fp)
  bits : secret.Secret (alloc.vec.Vec field.Fp)
  mb : secret.Secret (alloc.vec.Vec field.Fp)
  omega : secret.Secret (alloc.vec.Vec field.Fp)
  mq : secret.Secret (alloc.vec.Vec field.Fq)

/-- [moulin_majority_full::key::Fourth]
    Source: 'moulin/majority-full/src/key.rs' -/
structure key.Fourth where
  sources : program.Wires
  squares : program.Wires
  qm_bits : program.Wires
  candidates : alloc.vec.Vec program.Wires
  paired : alloc.vec.Vec program.Wires

/-- [moulin_majority_full::key::Outputs]
    Source: 'moulin/majority-full/src/key.rs' -/
structure key.Outputs where
  tied : program.Masked
  half : program.Masked
  bits : program.Masked

end moulin_majority_full
