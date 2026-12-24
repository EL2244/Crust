-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Rounds
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::commit::committed]:
    Source: 'moulin/majority-full/src/packed/commit.rs' -/
def _root_.moulin_majority_full.packed.commit.committed
  (quorum1 : quorum.Quorum) : Result (alloc.vec.Vec wire.Field) := do
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq quorum1.kind task.Kind.Packed
  if b
  then rounds.between wire.Name.Committed quorum.Side.Old quorum.Side.Signers
  else rounds.empty wire.Name.Committed

/-- [moulin_majority_full::packed::commit::kept]:
    Source: 'moulin/majority-full/src/packed/commit.rs' -/
def _root_.moulin_majority_full.packed.commit.kept (quorum1 : quorum.Quorum) : Result quorum.Quorum := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      quorum1.old { «end» := quorum1.w }
  let old ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i := alloc.vec.Vec.len old
  let a := Array.repeat 7#usize 0#u8
  ok
    {
      quorum1
        with
        kind := task.Kind.Batch,
        old,
        new := 0#usize,
        new_f := 0#usize,
        k := 1#usize,
        w := i,
        spare := a
    }

end moulin_majority_full
