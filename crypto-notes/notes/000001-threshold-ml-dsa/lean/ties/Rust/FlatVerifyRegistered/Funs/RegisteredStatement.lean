-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Pins
import Rust.FlatVerifyRegistered.Funs.Primes
import Rust.FlatVerifyRegistered.Funs.Statement
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::statement::{aggregate_flat_verify_registered::registered::statement::Statement<'a>}::slots]:
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
def _root_.aggregate_flat_verify_registered.registered.statement.Statement.slots
  (self : registered.statement.Statement) : Result Std.Usize := do
  let i := Slice.len self.indices
  pins.Pin.slots self.pin.base i

/-- [aggregate_flat_verify_registered::registered::statement::{aggregate_flat_verify_registered::registered::statement::Statement<'a>}::words]:
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
def _root_.aggregate_flat_verify_registered.registered.statement.Statement.words
  (self : registered.statement.Statement) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← lift (UScalar.cast .U64 self.keys)
  let o ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i
  let o1 ← statement.put_words o self.bitmap
  let i1 := Slice.len self.indices
  let i2 ← lift (UScalar.cast .U64 i1)
  let o2 ← alloc.vec.Vec.push o1 i2
  let s ← lift (Array.to_slice self.name)
  let o3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 o2 s
  let s1 ← lift (Array.to_slice self.root)
  let o4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 o3 s1
  let s2 ← lift (Array.to_slice self.public)
  let o5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 o4 s2
  statement.put_words o5 self.ct

/-- [aggregate_flat_verify_registered::registered::statement::all_below]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.statement.all_below_loop.body
  (indices : Slice Std.Usize) (keys1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let i ← Slice.index_usize indices j
    if i >= keys1
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_flat_verify_registered::registered::statement::all_below]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.statement.all_below_loop
  (iter : core.ops.range.Range Std.Usize) (indices : Slice Std.Usize)
  (keys1 : Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => registered.statement.all_below_loop.body indices keys1 iter1)
    iter

/-- [aggregate_flat_verify_registered::registered::statement::all_below]:
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
def _root_.aggregate_flat_verify_registered.registered.statement.all_below
  (indices : Slice Std.Usize) (keys1 : Std.Usize) : Result Bool := do
  let i := Slice.len indices
  registered.statement.all_below_loop { start := 0#usize, «end» := i } indices
    keys1

/-- [aggregate_flat_verify_registered::registered::statement::{aggregate_flat_verify_registered::registered::statement::Statement<'a>}::new]:
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
def _root_.aggregate_flat_verify_registered.registered.statement.Statement.new
  (pin : pins.registered.RegisteredPin) (header : registered.header.Header)
  (bitmap : Slice Std.U8) (indices : Slice Std.Usize)
  («public» : Array Std.U64 27#usize) (ct : Slice Std.U8) :
  Result (core.result.Result registered.statement.Statement Refused)
  := do
  let room ← 1#usize <<< pin.base.n
  let b ← registered.statement.all_below indices header.keys
  let listed ← if b
               then ok (header.keys <= room)
               else ok false
  let b1 ← core.slice.Slice.is_empty indices
  if b1
  then ok (core.result.Result.Err Refused.Unsupported)
  else
    let i := Slice.len indices
    let i1 ← pins.Pin.slots pin.base i
    if i1 > room
    then ok (core.result.Result.Err Refused.Unsupported)
    else
      if listed
      then
        let i2 := Slice.len ct
        let i3 ← primes.ct_bytes pin.base
        if i2 != i3
        then
          ok (core.result.Result.Err (Refused.Proof check.Check.ObjectShort))
        else
          ok (core.result.Result.Ok
            {
              pin,
              keys := header.keys,
              «name» := header.name,
              root := header.root,
              bitmap,
              indices,
              «public»,
              ct
            })
      else ok (core.result.Result.Err Refused.Unsupported)

/-- [aggregate_flat_verify_registered::registered::statement::SHORT_MESSAGE_BYTES]
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.statement.SHORT_MESSAGE_BYTES : Std.Usize := 71#usize

/-- [aggregate_flat_verify_registered::registered::statement::MAX_MESSAGE_BYTES]
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.statement.MAX_MESSAGE_BYTES : Std.Usize := 207#usize

/-- [aggregate_flat_verify_registered::registered::statement::PUBLIC_WORDS]
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.statement.PUBLIC_WORDS : Std.Usize := 27#usize

/-- [aggregate_flat_verify_registered::registered::statement::public_words]:
    Source: 'aggregate/flat-verify/src/registered/statement.rs' -/
def _root_.aggregate_flat_verify_registered.registered.statement.public_words
  (message : Slice Std.U8) : Result (Option (Array Std.U64 27#usize)) := do
  let bytes := Array.repeat 208#usize 0#u8
  let i := Slice.len message
  if i > registered.statement.MAX_MESSAGE_BYTES
  then ok none
  else
    let i1 := Slice.len message
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
        { «end» := i1 }
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s message
    let i2 := Slice.len message
    let bytes1 := index_mut_back s1
    let i3 ← Array.index_usize bytes1 i2
    let i4 ← lift (i3 ^^^ 31#u8)
    let bytes2 ← Array.update bytes1 i2 i4
    let i5 := Slice.len message
    let (last, flag) ←
      if i5 > registered.statement.SHORT_MESSAGE_BYTES
      then ok (registered.statement.MAX_MESSAGE_BYTES, core.num.U64.MAX)
      else ok (registered.statement.SHORT_MESSAGE_BYTES, 0#u64)
    let i6 ← Array.index_usize bytes2 last
    let i7 ← lift (i6 ^^^ 128#u8)
    let bytes3 ← Array.update bytes2 last i7
    let «public» := Array.repeat 27#usize flag
    let i8 ← registered.statement.PUBLIC_WORDS - 1#usize
    let (s2, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) «public»
        { «end» := i8 }
    let s3 ← lift (Array.to_slice bytes3)
    let v ← statement.words s3
    let s4 := alloc.vec.Vec.deref v
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s2 s4
    let public1 := index_mut_back1 s5
    ok (some public1)

end aggregate_flat_verify_registered
