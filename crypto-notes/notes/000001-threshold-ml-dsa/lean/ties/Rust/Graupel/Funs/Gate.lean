-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::gate::EXPONENTIAL_OFFSET]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible]
def _root_.graupel.gate.EXPONENTIAL_OFFSET : Std.U64 := 7661000000#u64

/-- [graupel::gate::P]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible] def _root_.graupel.gate.P : Std.U64 := 769#u64

/-- [graupel::gate::P4]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible]
def _root_.graupel.gate.P4 : Result Std.U64 := do
  let i ← gate.P * gate.P
  let i1 ← i * gate.P
  i1 * gate.P

/-- [graupel::gate::POWERS]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible]
def _root_.graupel.gate.POWERS : Result (Array Std.U64 4#usize) := do
  let i ← gate.P * gate.P
  let i1 ← gate.P * gate.P
  let i2 ← i1 * gate.P
  ok (Array.make 4#usize [ 1#u64, gate.P, i, i2 ])

/-- [graupel::gate::CELLS]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible] def _root_.graupel.gate.CELLS : Std.Usize := 32#usize

/-- [graupel::gate::window]:
    Source: 'graupel/core/src/gate.rs' -/
def _root_.graupel.gate.window (j : Std.Usize) : Result Bool := do
  if 5#usize <= j
  then ok (j <= 25#usize)
  else ok false

/-- [graupel::gate::range]:
    Source: 'graupel/core/src/gate.rs' -/
def _root_.graupel.gate.range (v : Std.U64) : Result Std.Usize := do
  let i ← lift (UScalar.cast .U64 gate.CELLS)
  let a ← gate.POWERS
  let i1 ← Array.index_usize a 3#usize
  let i2 ← v / i1
  let i3 ← i * i2
  let i4 ← i3 / gate.P
  ok (UScalar.cast .Usize i4)

/-- [graupel::gate::refused_cells]: loop body 0:
    Source: 'graupel/core/src/gate.rs' -/
@[rust_loop_body]
def _root_.graupel.gate.refused_cells_loop.body
  (range : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (refused : Array Bool 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    32#usize)) (Array Bool 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done refused)
  | some cell =>
    let i ← range + gate.CELLS
    let i1 ← i - cell
    let i2 ← i1 % gate.CELLS
    let b ← gate.window i2
    let a ← Array.update refused cell (¬ b)
    ok (cont (iter1, a))

/-- [graupel::gate::refused_cells]: loop 0:
    Source: 'graupel/core/src/gate.rs' -/
@[rust_loop]
def _root_.graupel.gate.refused_cells_loop
  (iter : core.ops.range.Range Std.Usize) (range : Std.Usize)
  (refused : Array Bool 32#usize) :
  Result (Array Bool 32#usize)
  := do
  loop
    (fun (iter1, refused1) => gate.refused_cells_loop.body range iter1
      refused1)
    (iter, refused)

/-- [graupel::gate::refused_cells]:
    Source: 'graupel/core/src/gate.rs' -/
def _root_.graupel.gate.refused_cells (v : Std.U64) : Result (Array Bool 32#usize) := do
  let range ← gate.range v
  let refused := Array.repeat 32#usize false
  gate.refused_cells_loop { start := 0#usize, «end» := gate.CELLS } range
    refused

/-- [graupel::gate::BOUNDS]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible] def _root_.graupel.gate.BOUNDS : Std.Usize := 14#usize

/-- [graupel::gate::BYTES]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible]
def _root_.graupel.gate.BYTES : Result Std.Usize := 8#usize * gate.BOUNDS

/-- [graupel::gate::BOUND_BYTES]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible]
def _root_.graupel.gate.BOUND_BYTES : Result Std.Usize := do
  let i ← gate.BYTES
  i * graupel_fhe.generator.ATTEMPTS

/-- [graupel::gate::THRESHOLDS]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible]
def _root_.graupel.gate.THRESHOLDS : Array Std.U64 3#usize :=
  Array.make 3#usize [
    4137116977477866301#u64, 4064112315933342668#u64, 4053239664633446400#u64
    ]

/-- [graupel::gate::STEP]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible] def _root_.graupel.gate.STEP : Std.U64 := 170#u64

/-- [graupel::gate::SQUARES]
    Source: 'graupel/core/src/gate.rs' -/
@[global_simps, irreducible] def _root_.graupel.gate.SQUARES : Std.U64 := 97#u64

/-- [graupel::gate::bits]:
    Source: 'graupel/core/src/gate.rs' -/
def _root_.graupel.gate.bits (bounds : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let word := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
  let i ← «at» + 8#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bounds { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let word1 := to_slice_mut_back s2
  ok (core.num.U64.from_le_bytes word1)

/-- [graupel::gate::steps]:
    Source: 'graupel/core/src/gate.rs' -/
def _root_.graupel.gate.steps (bits : Std.U64) : Result Std.U64 := do
  let exponent ← bits >>> 52#i32
  let whole ←
    if exponent > 0#u64
    then
      do
      let i ← 1#u64 <<< 52#i32
      let i1 ← bits % i
      let i2 ← 1#u64 <<< 52#i32
      i1 + i2
    else ok bits
  let i ← 1075#u64 - gate.STEP
  let exponent1 ← if exponent > 1#u64
                  then ok exponent
                  else ok 1#u64
  let shift ← i - exponent1
  if shift < 64#u64
  then
    let i1 ← 1#u64 <<< shift
    let i2 ← whole + i1
    let i3 ← i2 - 1#u64
    i3 >>> shift
  else if whole > 0#u64
       then ok 1#u64
       else ok 0#u64

/-- [graupel::gate::under_thresholds]: loop body 0:
    Source: 'graupel/core/src/gate.rs' -/
@[rust_loop_body]
def _root_.graupel.gate.under_thresholds_loop.body
  (bounds : Slice Std.U8) («at» : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if i < gate.BOUNDS
  then
    let i1 ← 8#usize * i
    let i2 ← «at» + i1
    let i3 ← gate.bits bounds i2
    let i4 ← if i < 3#usize
             then ok i
             else ok 1#usize
    let i5 ← Array.index_usize gate.THRESHOLDS i4
    if i3 <= i5
    then let i6 ← i + 1#usize
         ok (cont i6)
    else ok (done i)
  else ok (done i)

/-- [graupel::gate::under_thresholds]: loop 0:
    Source: 'graupel/core/src/gate.rs' -/
@[rust_loop]
def _root_.graupel.gate.under_thresholds_loop
  (bounds : Slice Std.U8) («at» : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun i1 => gate.under_thresholds_loop.body bounds «at» i1)
    i

/-- [graupel::gate::under_thresholds]:
    Source: 'graupel/core/src/gate.rs' -/
def _root_.graupel.gate.under_thresholds
  (bounds : Slice Std.U8) («at» : Std.Usize) : Result Bool := do
  let i ← gate.under_thresholds_loop bounds «at» 0#usize
  ok (i = gate.BOUNDS)

/-- [graupel::gate::squares]: loop body 0:
    Source: 'graupel/core/src/gate.rs' -/
@[rust_loop_body]
def _root_.graupel.gate.squares_loop.body
  (bounds : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← «at» + i1
    let i3 ← gate.bits bounds i2
    let i4 ← gate.steps i3
    let steps ← lift (UScalar.cast .U128 i4)
    let i5 ← steps * steps
    let sum1 ← sum + i5
    ok (cont (iter1, sum1))

/-- [graupel::gate::squares]: loop 0:
    Source: 'graupel/core/src/gate.rs' -/
@[rust_loop]
def _root_.graupel.gate.squares_loop
  (iter : core.ops.range.Range Std.Usize) (bounds : Slice Std.U8)
  («at» : Std.Usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => gate.squares_loop.body bounds «at» iter1 sum1)
    (iter, sum)

/-- [graupel::gate::squares]:
    Source: 'graupel/core/src/gate.rs' -/
@[reducible]
def _root_.graupel.gate.squares
  (bounds : Slice Std.U8) («at» : Std.Usize) : Result Std.U128 := do
  gate.squares_loop { start := 3#usize, «end» := gate.BOUNDS } bounds «at»
    0#u128

/-- [graupel::gate::bounds_pass]: loop body 0:
    Source: 'graupel/core/src/gate.rs' -/
@[rust_loop_body]
def _root_.graupel.gate.bounds_pass_loop.body
  (bounds : Slice Std.U8) (k : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if k < graupel_fhe.generator.ATTEMPTS
  then
    let i ← gate.BYTES
    let i1 ← i * k
    let b ← gate.under_thresholds bounds i1
    if b
    then
      let i2 ← gate.BYTES
      let i3 ← i2 * k
      let i4 ← gate.squares bounds i3
      let i5 ← 1#u128 <<< gate.SQUARES
      if i4 <= i5
      then let k1 ← k + 1#usize
           ok (cont k1)
      else ok (done k)
    else ok (done k)
  else ok (done k)

/-- [graupel::gate::bounds_pass]: loop 0:
    Source: 'graupel/core/src/gate.rs' -/
@[rust_loop]
def _root_.graupel.gate.bounds_pass_loop
  (bounds : Slice Std.U8) (k : Std.Usize) : Result Std.Usize := do
  loop
    (fun k1 => gate.bounds_pass_loop.body bounds k1)
    k

/-- [graupel::gate::bounds_pass]:
    Source: 'graupel/core/src/gate.rs' -/
def _root_.graupel.gate.bounds_pass (bounds : Slice Std.U8) : Result Bool := do
  let i := Slice.len bounds
  let i1 ← gate.BOUND_BYTES
  if i != i1
  then ok false
  else
    let k ← gate.bounds_pass_loop bounds 0#usize
    ok (k = graupel_fhe.generator.ATTEMPTS)

end graupel
