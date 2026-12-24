-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::quorum::Quorum]
    Source: 'moulin/majority-full/src/quorum.rs' -/
structure quorum.Quorum where
  kind : task.Kind
  old : alloc.vec.Vec Std.U8
  new : Std.Usize
  f : Std.Usize
  new_f : Std.Usize
  k : Std.Usize
  w : Std.Usize
  spare : Array Std.U8 7#usize

/-- [moulin_majority_full::quorum::Side]
    Source: 'moulin/majority-full/src/quorum.rs' -/
@[discriminant isize]
inductive quorum.Side where
| Coordinator : quorum.Side
| Rounders : quorum.Side
| Dealers : quorum.Side
| Signers : quorum.Side
| Old : quorum.Side
| New : quorum.Side
| All : quorum.Side

/-- [moulin_majority_full::packed::reveal::Kind]
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
@[discriminant u64]
inductive packed.reveal.Kind where
| Square : packed.reveal.Kind
| Masked : packed.reveal.Kind
| Mixed : packed.reveal.Kind
| Nx : packed.reveal.Kind
| Tie : packed.reveal.Kind
| Good : packed.reveal.Kind

end moulin_majority_full
