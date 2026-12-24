-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Mldsa
import Rust.FlatVerify203.Funs.Pins
import Rust.FlatVerify203.Funs.Primes
import Rust.FlatVerify203.Funs.Statement
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::object::cut]:
    Source: 'aggregate/flat-verify/src/object.rs' -/
def _root_.aggregate_flat_verify_203.object.cut
  (bytes : Slice Std.U8) (n : Std.Usize) :
  Result ((Slice Std.U8) × (Slice Std.U8))
  := do
  let i := Slice.len bytes
  if n <= i
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := n }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := n }
    ok (s, s1)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := 0#usize }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := 0#usize }
    ok (s, s1)

/-- [aggregate_flat_verify_203::object::{aggregate_flat_verify_203::object::Object<'a>}::split]:
    Source: 'aggregate/flat-verify/src/object.rs' -/
def _root_.aggregate_flat_verify_203.object.Object.split
  (pin : pins.Pin) (bytes : Slice Std.U8) (bitmap : Slice Std.U8)
  (indices : alloc.vec.Vec Std.Usize) (most : Std.Usize) :
  Result object.Object
  := do
  let b ← pins.Form.Insts.CoreCmpPartialEqForm.eq pin.form pins.Form.Half
  let clear ←
    if b
    then let i := alloc.vec.Vec.len indices
         i * mldsa.W1_BYTES
    else ok 0#usize
  let i := Slice.len bitmap
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
      { start := i }
  let (w1, rest) ← object.cut s clear
  let i1 ← primes.ct_bytes pin
  let (ct, rest1) ← object.cut rest i1
  let i2 := Slice.len rest1
  let i3 ← i2 / 8#usize
  let (long, proof) ←
    if i3 > most
    then ok (true, alloc.vec.Vec.new Std.U64)
    else
      do
      let proof1 ← statement.put_words (alloc.vec.Vec.new Std.U64) rest1
      ok (false, proof1)
  let (s1, _) ← core.slice.Slice.as_chunks 768#usize w1
  ok { pin, indices, bitmap, w1 := s1, ct, long, proof }

/-- [aggregate_flat_verify_203::object::set]:
    Source: 'aggregate/flat-verify/src/object.rs' -/
def _root_.aggregate_flat_verify_203.object.set (bitmap : Slice Std.U8) (index : Std.Usize) : Result Bool := do
  let i ← index / 8#usize
  let i1 ← Slice.index_usize bitmap i
  let i2 ← index % 8#usize
  let i3 ← i1 >>> i2
  let i4 ← i3 % 2#u8
  ok (i4 = 1#u8)

/-- [aggregate_flat_verify_203::object::set_between]: loop body 0:
    Source: 'aggregate/flat-verify/src/object.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.object.set_between_loop.body
  (bitmap : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← object.set bitmap i
    if b
    then let out1 ← alloc.vec.Vec.push out i
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [aggregate_flat_verify_203::object::set_between]: loop 0:
    Source: 'aggregate/flat-verify/src/object.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.object.set_between_loop
  (iter : core.ops.range.Range Std.Usize) (bitmap : Slice Std.U8)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => object.set_between_loop.body bitmap iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::object::set_between]:
    Source: 'aggregate/flat-verify/src/object.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.object.set_between
  (bitmap : Slice Std.U8) (first : Std.Usize) («end» : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  object.set_between_loop { start := first, «end» } bitmap (alloc.vec.Vec.new
    Std.Usize)

/-- [aggregate_flat_verify_203::object::bitmap_bytes]:
    Source: 'aggregate/flat-verify/src/object.rs' -/
def _root_.aggregate_flat_verify_203.object.bitmap_bytes (keys1 : Std.Usize) : Result Std.Usize := do
  let i ← core.num.Usize.div_ceil keys1 64#usize
  8#usize * i

/-- [aggregate_flat_verify_203::object::bitmap]:
    Source: 'aggregate/flat-verify/src/object.rs' -/
def _root_.aggregate_flat_verify_203.object.bitmap
  (bytes : Slice Std.U8) (keys1 : Std.Usize) :
  Result (core.result.Result (Slice Std.U8) Refused)
  := do
  let n ← object.bitmap_bytes keys1
  let i := Slice.len bytes
  if i < n
  then ok (core.result.Result.Err Refused.Length)
  else
    let i1 := Slice.len bytes
    let b ← core.num.Usize.is_multiple_of i1 8#usize
    if b
    then
      let i2 ← 8#usize * n
      let v ← object.set_between bytes keys1 i2
      let b1 ← alloc.vec.Vec.is_empty Global v
      if b1
      then
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
            { «end» := n }
        ok (core.result.Result.Ok s)
      else ok (core.result.Result.Err Refused.Length)
    else ok (core.result.Result.Err Refused.Length)

/-- [aggregate_flat_verify_203::object::most_front_words]:
    Source: 'aggregate/flat-verify/src/object.rs' -/
def _root_.aggregate_flat_verify_203.object.most_front_words (pin : pins.Pin) : Result Std.Usize := do
  let i ← 14#usize <<< pin.row_bits
  let i1 ← 1#usize <<< 13#i32
  i + i1

/-- [aggregate_flat_verify_203::object::{aggregate_flat_verify_203::object::Object<'a>}::parse]:
    Source: 'aggregate/flat-verify/src/object.rs' -/
def _root_.aggregate_flat_verify_203.object.Object.parse
  (form : pins.Form) (bytes : Slice Std.U8) (keys1 : Std.Usize) :
  Result (core.result.Result object.Object Refused)
  := do
  let r ← object.bitmap bytes keys1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let indices ← object.set_between val 0#usize keys1
    let i := alloc.vec.Vec.len indices
    let o ← pins.pin form i
    match o with
    | none => ok (core.result.Result.Err Refused.Unsupported)
    | some pin =>
      let i1 ← object.most_front_words pin
      let i2 ← pins.level3.Pin.most_opening_words pin
      let most ← i1 + i2
      let o1 ← object.Object.split pin bytes val indices most
      ok (core.result.Result.Ok o1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      object.Object (core.convert.FromSame Refused) residual

/-- [aggregate_flat_verify_203::object::{aggregate_flat_verify_203::object::Object<'a>}::parse_registered]:
    Source: 'aggregate/flat-verify/src/object.rs' -/
def _root_.aggregate_flat_verify_203.object.Object.parse_registered
  (bytes : Slice Std.U8) (keys1 : Std.Usize) :
  Result (core.result.Result (pins.registered.RegisteredPin × object.Object)
    Refused)
  := do
  let r ← object.bitmap bytes keys1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let indices ← object.set_between val 0#usize keys1
    let i := alloc.vec.Vec.len indices
    let o ← pins.registered.registered keys1 i
    match o with
    | none => ok (core.result.Result.Err Refused.Unsupported)
    | some pin =>
      let i1 ← object.most_front_words pin.base
      let i2 ← 2#usize * i1
      let i3 ← pins.registered.RegisteredPin.most_opening_words pin
      let most ← i2 + i3
      let o1 ← object.Object.split pin.base bytes val indices most
      ok (core.result.Result.Ok (pin, o1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (pins.registered.RegisteredPin × object.Object) (core.convert.FromSame
      Refused) residual

end aggregate_flat_verify_203
