-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::wire::CAPSULE]
    Source: 'varve/src/wire.rs' -/
@[global_simps, irreducible] def _root_.varve.wire.CAPSULE : Std.Usize := 1568#usize

/-- [varve::wire::length_at]:
    Source: 'varve/src/wire.rs' -/
def _root_.varve.wire.length_at
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.Usize := do
  let i ← Slice.index_usize bytes «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize bytes i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize bytes i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize bytes i5
  let i7 ←
    lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i, i2, i4, i6 ]))
  ok (UScalar.cast .Usize i7)

/-- [varve::wire::DIGEST]
    Source: 'varve/src/wire.rs' -/
@[global_simps, irreducible] def _root_.varve.wire.DIGEST : Std.Usize := 48#usize

/-- [varve::wire::digest_at]:
    Source: 'varve/src/wire.rs' -/
def _root_.varve.wire.digest_at
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 48#usize)
  := do
  let out := Array.repeat 48#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + wire.DIGEST
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [varve::wire::KEY]
    Source: 'varve/src/wire.rs' -/
@[global_simps, irreducible] def _root_.varve.wire.KEY : Std.Usize := 32#usize

/-- [varve::wire::key_at]:
    Source: 'varve/src/wire.rs' -/
def _root_.varve.wire.key_at
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + wire.KEY
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [varve::wire::same]:
    Source: 'varve/src/wire.rs' -/
def _root_.varve.wire.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b

/-- [varve::wire::VERIFYING]
    Source: 'varve/src/wire.rs' -/
@[global_simps, irreducible] def _root_.varve.wire.VERIFYING : Std.Usize := 2592#usize

/-- [varve::wire::SIGNATURE]
    Source: 'varve/src/wire.rs' -/
@[global_simps, irreducible] def _root_.varve.wire.SIGNATURE : Std.Usize := 3309#usize

/-- [varve::wire::wipe_stack]:
    Source: 'varve/src/wire.rs' -/
def _root_.varve.wire.wipe_stack : Result (mldsa.wipe.StackWipe 524288#usize) := do
  ok ()

end varve
