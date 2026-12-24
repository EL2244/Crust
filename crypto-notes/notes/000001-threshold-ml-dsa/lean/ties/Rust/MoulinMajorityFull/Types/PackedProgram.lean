-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedReveal
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::program::Ends]
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[discriminant isize]
inductive packed.program.Ends where
| Roots : packed.program.Ends
| Receives : packed.program.Ends
| Mixed : program.Wires → packed.program.Ends
| Bits : packed.program.Ends
| Kept : Std.Usize → packed.program.Ends
| Clear : Std.Usize → packed.program.Ends

/-- [moulin_majority_full::packed::program::Layout]
    Source: 'moulin/majority-full/src/packed/program.rs' -/
structure packed.program.Layout where
  k : Std.Usize
  attempts : Std.Usize
  width : Std.Usize
  mixing : Std.Usize
  tied : Std.Usize
  cx : Std.Usize
  covers : Std.Usize
  plain : Std.Usize
  kept : Std.Usize
  signs : Std.Usize

/-- [moulin_majority_full::packed::program::Packed]
    Source: 'moulin/majority-full/src/packed/program.rs' -/
structure packed.program.Packed where
  wide : program.Program
  summed : program.Program
  layout : packed.program.Layout
  covers : secret.Secret (alloc.vec.Vec field.Fp)
  kept_q : secret.Secret (alloc.vec.Vec field.Fq)
  kept : secret.Secret (alloc.vec.Vec field.Fp)
  zeros : Std.Usize
  ties : Std.Usize
  served : alloc.vec.Vec Std.U64
  named : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
    packed.program.Ends)
  next : Std.Usize
  in_transit : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
    packed.program.Ends)
  places : Std.Usize
  reveals : alloc.vec.Vec packed.reveal.Reveal
  given : secret.Secret (alloc.vec.Vec field.Fp)
  given_kept : secret.Secret (alloc.vec.Vec field.Fp)
  delta : program.Wires
  clear : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))
  outs : alloc.vec.Vec program.Wires
  reads : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))
  outputs : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))
  closed : Bool

end moulin_majority_full
