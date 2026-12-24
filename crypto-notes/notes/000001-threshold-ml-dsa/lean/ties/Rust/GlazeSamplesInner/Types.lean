-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeSamples.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
import Rust.GlazeJoinedSign.Funs
import Rust.GlazeJoinedPool.Funs
import Rust.GlazeLastingStreams.Funs
import Rust.GlazeLastingRing.Funs
import Rust.GlazeLastingTrees.Funs
import Rust.GlazeLastingStore.Funs
import Rust.GlazeLastingMatrix.Funs
import Rust.GlazeLastingCoin.Funs
import Rust.GlazeLastingRelation.Funs
import Rust.GlazeLastingSession.Funs
import Rust.GlazeLastingPool.Funs
import Rust.GlazeLastingSign.Funs
import Rust.GlazeLastingTransfers.Funs
import Rust.GlazeLastingSetup.Funs
import Rust.GlazeSamplesTags.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::inner::primes::Batch]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Batch := Array (Array Std.U32 8#usize) 4#usize

/-- [glaze_lasting_samples::inner::primes::Pairs]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Pairs := Array (Array Std.U64 4#usize) 4#usize

/-- [glaze_lasting_samples::inner::primes::Factor]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Factor := Array (Array Std.U32 8#usize) 2#usize

/-- [glaze_lasting_samples::inner::primes::Totals]
    Source: 'glaze/lasting-samples/src/inner/primes.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.primes.Totals :=
  Array (Array (Array Std.U64 4#usize) 2#usize) 4#usize

/-- [glaze_lasting_samples::inner::Part]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
structure inner.Part where
  first : Std.Usize
  count : Std.Usize

/-- [glaze_lasting_samples::inner::Vectors]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
structure inner.Vectors where
  rank : Std.Usize
  all : inner.Part
  numbers : alloc.vec.Vec Std.Usize
  hat : alloc.vec.Vec (Array Std.U64 4#usize)

/-- [glaze_lasting_samples::inner::Piece]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
structure inner.Piece where
  vector : Std.Usize
  «from» : Std.Usize
  «to» : Std.Usize

end glaze_lasting_samples
