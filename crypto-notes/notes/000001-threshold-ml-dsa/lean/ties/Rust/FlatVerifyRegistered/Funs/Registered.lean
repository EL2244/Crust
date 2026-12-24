-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.AggregateHashSrcFrame
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::LOG_PLACES]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.registered.LOG_PLACES : Std.Usize := 6#usize

/-- [aggregate_flat_verify_registered::registered::LOG_ENTRY_WORDS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.LOG_ENTRY_WORDS : Std.Usize := 3#usize

/-- [aggregate_flat_verify_registered::registered::LEAF_WORDS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.registered.LEAF_WORDS : Std.Usize := 136#usize

/-- [aggregate_flat_verify_registered::registered::DEPTH]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.registered.DEPTH : Std.Usize := 23#usize

/-- [aggregate_flat_verify_registered::registered::LISTED_ENTRY_WORDS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.LISTED_ENTRY_WORDS : Result Std.Usize :=
  1#usize <<< registered.LOG_ENTRY_WORDS

/-- [aggregate_flat_verify_registered::registered::TREE]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.TREE : Std.U8 := aggregate_hash.frame.REGISTRY

/-- [aggregate_flat_verify_registered::registered::DIGEST_BITS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.DIGEST_BITS : Result Std.Usize :=
  ok (UScalar.cast .Usize fp.BITS)

/-- [aggregate_flat_verify_registered::registered::RING_BITS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.registered.RING_BITS : Std.Usize := 23#usize

/-- [aggregate_flat_verify_registered::registered::RING_COLUMNS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.RING_COLUMNS : Std.Usize := 148#usize

/-- [aggregate_flat_verify_registered::registered::field]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_registered.registered.field
  (column : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  if column < registered.RING_COLUMNS
  then let i ← registered.RING_BITS * column
       ok (i, registered.RING_BITS)
  else
    let before ← registered.RING_BITS * registered.RING_COLUMNS
    let i ← column - registered.RING_COLUMNS
    let i1 ← registered.DIGEST_BITS
    let i2 ← i1 * i
    let i3 ← before + i2
    let i4 ← registered.DIGEST_BITS
    ok (i3, i4)

/-- [aggregate_flat_verify_registered::registered::value]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_registered.registered.value
  (words1 : Slice Std.U64) (first : Std.Usize) (column : Std.Usize) :
  Result Std.U64
  := do
  let («at», bits) ← registered.field column
  let i ← «at» / 64#usize
  let i1 ← first + i
  let i2 ← Slice.index_usize words1 i1
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← «at» / 64#usize
  let i5 ← first + i4
  let i6 ← i5 + 1#usize
  let i7 ← Slice.index_usize words1 i6
  let i8 ← lift (UScalar.cast .U128 i7)
  let i9 ← i8 <<< 64#i32
  let pair ← lift (i3 ||| i9)
  let i10 ← «at» % 64#usize
  let i11 ← pair >>> i10
  let i12 ← lift (UScalar.cast .U64 i11)
  let i13 ← 1#u64 <<< bits
  let i14 ← i13 - 1#u64
  ok (i12 &&& i14)

/-- [aggregate_flat_verify_registered::registered::DIGEST_COLUMNS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.DIGEST_COLUMNS : Std.Usize := 128#usize

/-- [aggregate_flat_verify_registered::registered::digest_fields]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.digest_fields_loop.body
  (words1 : Slice Std.U64) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (digest : Array Std.U64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    128#usize)) (Array Std.U64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digest)
  | some c =>
    let i ← registered.RING_COLUMNS + c
    let i1 ← registered.value words1 first i
    let i2 ← fp.P
    let i3 ← i1 % i2
    let a ← Array.update digest c i3
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::registered::digest_fields]: loop 0:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.digest_fields_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  (first : Std.Usize) (digest : Array Std.U64 128#usize) :
  Result (Array Std.U64 128#usize)
  := do
  loop
    (fun (iter1, digest1) => registered.digest_fields_loop.body words1 first
      iter1 digest1)
    (iter, digest)

/-- [aggregate_flat_verify_registered::registered::digest_fields]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_registered.registered.digest_fields
  (words1 : Slice Std.U64) (first : Std.Usize) :
  Result (Array Std.U64 128#usize)
  := do
  let digest := Array.repeat 128#usize 0#u64
  registered.digest_fields_loop
    { start := 0#usize, «end» := registered.DIGEST_COLUMNS } words1 first
    digest

/-- [aggregate_flat_verify_registered::registered::ring_fields]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.ring_fields_loop.body
  (words1 : Slice Std.U64) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ring : Array Std.U32 148#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    148#usize)) (Array Std.U32 148#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ring)
  | some c =>
    let i ← registered.value words1 first c
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← i1 % fq.Q
    let a ← Array.update ring c i2
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::registered::ring_fields]: loop 0:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.ring_fields_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  (first : Std.Usize) (ring : Array Std.U32 148#usize) :
  Result (Array Std.U32 148#usize)
  := do
  loop
    (fun (iter1, ring1) => registered.ring_fields_loop.body words1 first iter1
      ring1)
    (iter, ring)

/-- [aggregate_flat_verify_registered::registered::ring_fields]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_registered.registered.ring_fields
  (words1 : Slice Std.U64) (first : Std.Usize) :
  Result (Array Std.U32 148#usize)
  := do
  let ring := Array.repeat 148#usize 0#u32
  registered.ring_fields_loop
    { start := 0#usize, «end» := registered.RING_COLUMNS } words1 first ring

/-- [aggregate_flat_verify_registered::registered::{aggregate_flat_verify_registered::registered::Leaf}::at]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_registered.registered.Leaf.at
  (words1 : Slice Std.U64) (first : Std.Usize) : Result registered.Leaf := do
  let a ← registered.ring_fields words1 first
  let a1 ← registered.digest_fields words1 first
  ok { ring := a, digest := a1 }

/-- [aggregate_flat_verify_registered::registered::LOG_COSET]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.registered.LOG_COSET : Std.Usize := 13#usize

/-- [aggregate_flat_verify_registered::registered::COSETS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.registered.COSETS : Std.Usize := 1023#usize

/-- [aggregate_flat_verify_registered::registered::position]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_registered.registered.position (word : Std.U64) : Result Std.U32 := do
  let i ← word >>> registered.LOG_COSET
  let i1 ← lift (UScalar.cast .U64 registered.COSETS)
  let k ← i % i1
  let i2 ← 1#u64 <<< registered.LOG_COSET
  let y ← word % i2
  let i3 ← k <<< registered.LOG_COSET
  let i4 ← lift (i3 ||| y)
  ok (UScalar.cast .U32 i4)

/-- [aggregate_flat_verify_registered::registered::MAX_KEYS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.MAX_KEYS : Result Std.Usize := 1#usize <<< 14#i32

/-- [aggregate_flat_verify_registered::registered::log_indices]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_registered.registered.log_indices
  (keys1 : Std.Usize) : Result (Option Std.Usize) := do
  if keys1 = 0#usize
  then ok none
  else
    let i ← registered.MAX_KEYS
    if keys1 > i
    then ok none
    else
      let i1 ← 1#usize <<< 6#i32
      if keys1 <= i1
      then ok (some 6#usize)
      else
        let i2 ← 1#usize <<< 8#i32
        if keys1 <= i2
        then ok (some 8#usize)
        else
          let i3 ← 1#usize <<< 10#i32
          if keys1 <= i3
          then ok (some 10#usize)
          else
            let i4 ← 1#usize <<< 12#i32
            if keys1 <= i4
            then ok (some 12#usize)
            else ok (some 14#usize)

/-- [aggregate_flat_verify_registered::registered::COLUMNS]
    Source: 'aggregate/flat-verify/src/registered.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.COLUMNS : Result Std.Usize :=
  registered.RING_COLUMNS + registered.DIGEST_COLUMNS

end aggregate_flat_verify_registered
