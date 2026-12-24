-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Coin
import Rust.Pingo.Funs.EngineSmall
import Rust.Pingo.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::engine::circuit::ROUNDS]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[global_simps, irreducible] def _root_.pingo.engine.circuit.ROUNDS : Std.Usize := 25#usize

/-- [pingo::engine::circuit::FIRST_OPEN]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[global_simps, irreducible]
def _root_.pingo.engine.circuit.FIRST_OPEN : Std.Usize := 13#usize

/-- [pingo::engine::circuit::BLOCKS]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[global_simps, irreducible]
def _root_.pingo.engine.circuit.BLOCKS : Array Std.Usize 5#usize :=
  Array.make 5#usize [ 8#usize, 8#usize, 9#usize, 9#usize, 9#usize ]

/-- [pingo::engine::circuit::STARTS]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[global_simps, irreducible]
def _root_.pingo.engine.circuit.STARTS : Array Std.Usize 5#usize :=
  Array.make 5#usize [ 0#usize, 8#usize, 16#usize, 25#usize, 34#usize ]

/-- [pingo::engine::circuit::TABLE]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[global_simps, irreducible]
def _root_.pingo.engine.circuit.TABLE : Result Std.Usize := do
  let i ← 16#usize + 43#usize
  let i1 ← i + 43#usize
  let i2 ← i1 + 5#usize
  let i3 ← i2 + 5#usize
  i3 + 1#usize

/-- [pingo::engine::circuit::E]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[global_simps, irreducible]
def _root_.pingo.engine.circuit.E : Result Std.Usize := do
  let i ← engine.circuit.TABLE
  2#usize * i

/-- [pingo::engine::circuit::W]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[global_simps, irreducible]
def _root_.pingo.engine.circuit.W : Result Std.Usize := do
  let i ← engine.circuit.E
  i + params.SCORE_BITS

/-- [pingo::engine::circuit::CHAIN]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[global_simps, irreducible]
def _root_.pingo.engine.circuit.CHAIN : Result Std.Usize := do
  let i ← engine.circuit.W
  i + params.SCORE_BITS

/-- [pingo::engine::circuit::fair]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.fair (row : params.Row) : Result Std.Usize := do
  94#usize + row.chain

/-- [pingo::engine::circuit::carries]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.carries_loop.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.Usize 13#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    13#usize)) (Array Std.Usize 13#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some l =>
    let i ← l - 1#usize
    let i1 ← Array.index_usize o i
    let i2 ← row.active + i1
    let i3 ← i2 / 2#usize
    let a ← Array.update o l i3
    ok (cont (iter1, a))

/-- [pingo::engine::circuit::carries]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.carries_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (o : Array Std.Usize 13#usize) :
  Result (Array Std.Usize 13#usize)
  := do
  loop
    (fun (iter1, o1) => engine.circuit.carries_loop.body row iter1 o1)
    (iter, o)

/-- [pingo::engine::circuit::carries]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.carries
  (row : params.Row) : Result (Array Std.Usize 13#usize) := do
  let o := Array.repeat 13#usize 0#usize
  engine.circuit.carries_loop { start := 1#usize, «end» := params.SCORE_BITS }
    row o

/-- [pingo::engine::circuit::outputs]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.outputs_loop.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize) (table : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some b =>
    let i ← Array.index_usize engine.circuit.BLOCKS b
    let i1 ← lift (UScalar.cast_fromBool .Usize (r < i))
    let b1 : Bool ←
      if b > 0#usize
      then do
           let i2 ← Array.index_usize engine.circuit.BLOCKS b
           ok (r = i2)
      else ok false
    let i2 ← lift (UScalar.cast_fromBool .Usize b1)
    let i3 ← i1 + i2
    let table1 ← table + i3
    ok (cont (iter1, table1))

/-- [pingo::engine::circuit::outputs]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.outputs_loop
  (iter : core.ops.range.Range Std.Usize) (r : Std.Usize) (table : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, table1) => engine.circuit.outputs_loop.body r iter1 table1)
    (iter, table)

/-- [pingo::engine::circuit::outputs]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.outputs
  (row : params.Row) (r : Std.Usize) : Result Std.Usize := do
  let r1 ← if r < 3#usize
           then ok r
           else ok 3#usize
  let table ←
    Array.index_usize
      (Array.make 4#usize [ 0#usize, 6#usize, 5#usize, 0#usize ]) r1
  let table1 ←
    engine.circuit.outputs_loop { start := 0#usize, «end» := 5#usize } r table
  let b ← if 8#usize <= r
          then ok (r <= 10#usize)
          else ok false
  let i ← lift (UScalar.cast_fromBool .Usize b)
  let i1 ← lift (UScalar.cast_fromBool .Usize (r = 11#usize))
  let i2 ← i + i1
  let i3 ← lift (UScalar.cast_fromBool .Usize (r = 12#usize))
  let i4 ← 4#usize * i3
  let i5 ← i2 + i4
  let table2 ← table1 + i5
  let carried ←
    if r < params.SCORE_BITS
    then do
         let a ← engine.circuit.carries row
         Array.index_usize a r
    else ok 0#usize
  let i6 ← 2#usize * table2
  let i7 ← lift (UScalar.cast_fromBool .Usize (r < row.chain))
  let i8 ← i6 + i7
  let i9 ← i8 + carried
  let i10 ←
    lift (UScalar.cast_fromBool .Usize (r >= engine.circuit.FIRST_OPEN))
  i9 + i10

/-- [pingo::engine::circuit::products]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.products_loop.body
  (o : Array Std.Usize 13#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done sum)
  | some l =>
    let i ← Array.index_usize o l
    let sum1 ← sum + i
    ok (cont (iter1, sum1))

/-- [pingo::engine::circuit::products]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.products_loop
  (iter : core.ops.range.Range Std.Usize) (o : Array Std.Usize 13#usize)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => engine.circuit.products_loop.body o iter1 sum1)
    (iter, sum)

/-- [pingo::engine::circuit::products]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.products (row : params.Row) : Result Std.Usize := do
  let o ← engine.circuit.carries row
  let sum ←
    engine.circuit.products_loop
      { start := 0#usize, «end» := params.SCORE_BITS } o 0#usize
  let i ← 217#usize + row.chain
  i + sum

/-- [pingo::engine::circuit::forms]: loop body 1:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.forms_loop0_loop0.body
  (values : Array Std.U64 16#usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (f : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some c =>
    let i ← Array.index_usize values c
    let i1 ← i >>> b
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ← lift (i2 &&& 1#u16)
    let i4 ← i3 <<< c
    let f1 ← lift (f ||| i4)
    ok (cont (iter1, f1))

/-- [pingo::engine::circuit::forms]: loop 1:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.forms_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Array Std.U64 16#usize)
  (b : Std.Usize) (f : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, f1) => engine.circuit.forms_loop0_loop0.body values b iter1
      f1)
    (iter, f)

/-- [pingo::engine::circuit::forms]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.forms_loop0.body
  (values : Array Std.U64 16#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let f ←
      engine.circuit.forms_loop0_loop0 { start := 0#usize, «end» := 16#usize }
        values b 0#u16
    let i ← lift (f &&& 21845#u16)
    let i1 ← i <<< 1#i32
    let f1 ← lift (f ^^^ i1)
    let i2 ← lift (f1 &&& 13107#u16)
    let i3 ← i2 <<< 2#i32
    let f2 ← lift (f1 ^^^ i3)
    let i4 ← lift (f2 &&& 3855#u16)
    let i5 ← i4 <<< 4#i32
    let f3 ← lift (f2 ^^^ i5)
    let i6 ← lift (f3 &&& 255#u16)
    let i7 ← i6 <<< 8#i32
    let f4 ← lift (f3 ^^^ i7)
    let out1 ← alloc.vec.Vec.push out f4
    ok (cont (iter1, out1))

/-- [pingo::engine::circuit::forms]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.forms_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Array Std.U64 16#usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => engine.circuit.forms_loop0.body values iter1 out1)
    (iter, out)

/-- [pingo::engine::circuit::forms]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.forms
  (values : Array Std.U64 16#usize) (width : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U16 width
  engine.circuit.forms_loop0 { start := 0#usize, «end» := width } values out

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.new_loop0.body
  (words : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some _ =>
    let w ← engine.small.Wire.zero words
    let wires1 ← alloc.vec.Vec.push wires w
    ok (cont (iter1, wires1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.new_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, wires1) => engine.circuit.Circuit.new_loop0.body words iter1
      wires1)
    (iter, wires)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop body 2:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.new_loop1_loop0.body
  (fair : alloc.vec.Vec engine.small.Wire) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some b =>
    let i ← 47#usize * t
    let i1 ← i + b
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) fair i1
    let w1 ← engine.small.Wire.copy w
    let i2 ← engine.circuit.TABLE
    let i3 ← t * i2
    let i4 ← 1#usize <<< b
    let i5 ← i3 + i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) wires i5
    let wires1 := index_mut_back w1
    ok (cont (iter1, wires1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop 2:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (fair : alloc.vec.Vec engine.small.Wire)
  (wires : alloc.vec.Vec engine.small.Wire) (t : Std.Usize) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, wires1) => engine.circuit.Circuit.new_loop1_loop0.body fair t
      iter1 wires1)
    (iter, wires)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop body 3:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.new_loop1_loop1.body
  (fair : alloc.vec.Vec engine.small.Wire) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some s =>
    let i ← 47#usize * t
    let i1 ← i + 4#usize
    let i2 ← i1 + s
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) fair i2
    let w1 ← engine.small.Wire.copy w
    let i3 ← engine.circuit.TABLE
    let i4 ← t * i3
    let i5 ← i4 + 16#usize
    let i6 ← i5 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) wires i6
    let wires1 := index_mut_back w1
    ok (cont (iter1, wires1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop 3:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.new_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (fair : alloc.vec.Vec engine.small.Wire)
  (wires : alloc.vec.Vec engine.small.Wire) (t : Std.Usize) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, wires1) => engine.circuit.Circuit.new_loop1_loop1.body fair t
      iter1 wires1)
    (iter, wires)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop body 4:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.new_loop1_loop2.body
  (fair : alloc.vec.Vec engine.small.Wire) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some b =>
    let i ← 47#usize * t
    let i1 ← i + 4#usize
    let i2 ← Array.index_usize engine.circuit.STARTS b
    let i3 ← i1 + i2
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) fair i3
    let w1 ← engine.small.Wire.copy w
    let i4 ← engine.circuit.TABLE
    let i5 ← t * i4
    let i6 ← i5 + 59#usize
    let i7 ← Array.index_usize engine.circuit.STARTS b
    let i8 ← i6 + i7
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) wires i8
    let wires1 := index_mut_back w1
    ok (cont (iter1, wires1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop 4:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.new_loop1_loop2
  (iter : core.ops.range.Range Std.Usize)
  (fair : alloc.vec.Vec engine.small.Wire)
  (wires : alloc.vec.Vec engine.small.Wire) (t : Std.Usize) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, wires1) => engine.circuit.Circuit.new_loop1_loop2.body fair t
      iter1 wires1)
    (iter, wires)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop body 1:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.new_loop1.body
  (words : Std.Usize) (fair : alloc.vec.Vec engine.small.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some t =>
    let w ← engine.small.Wire.one words
    let i ← engine.circuit.TABLE
    let i1 ← t * i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) wires i1
    let wires1 := index_mut_back w
    let wires2 ←
      engine.circuit.Circuit.new_loop1_loop0
        { start := 0#usize, «end» := 4#usize } fair wires1 t
    let wires3 ←
      engine.circuit.Circuit.new_loop1_loop1
        { start := 0#usize, «end» := 43#usize } fair wires2 t
    let wires4 ←
      engine.circuit.Circuit.new_loop1_loop2
        { start := 0#usize, «end» := 5#usize } fair wires3 t
    ok (cont (iter1, wires4))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop 1:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.new_loop1
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (fair : alloc.vec.Vec engine.small.Wire)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, wires1) => engine.circuit.Circuit.new_loop1.body words fair
      iter1 wires1)
    (iter, wires)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop body 5:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.new_loop2.body
  (fair : alloc.vec.Vec engine.small.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some s =>
    let i ← 94#usize + s
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) fair i
    let w1 ← engine.small.Wire.copy w
    let i1 ← engine.circuit.CHAIN
    let i2 ← i1 + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) wires i2
    let wires1 := index_mut_back w1
    ok (cont (iter1, wires1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop 5:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.new_loop2
  (iter : core.ops.range.Range Std.Usize)
  (fair : alloc.vec.Vec engine.small.Wire)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, wires1) => engine.circuit.Circuit.new_loop2.body fair iter1
      wires1)
    (iter, wires)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop body 7:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.new_loop3_loop0.body
  (words : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some _ =>
    let w ← engine.small.Wire.zero words
    let wires1 ← alloc.vec.Vec.push wires w
    ok (cont (iter1, wires1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop 7:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.new_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, wires1) => engine.circuit.Circuit.new_loop3_loop0.body words
      iter1 wires1)
    (iter, wires)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop body 6:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.new_loop3.body
  (words : Std.Usize) (o : Array Std.Usize 13#usize)
  (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done wires)
  | some l =>
    let i ← Array.index_usize o l
    let wires1 ←
      engine.circuit.Circuit.new_loop3_loop0 { start := 0#usize, «end» := i }
        words wires
    ok (cont (iter1, wires1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]: loop 6:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.new_loop3
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (wires : alloc.vec.Vec engine.small.Wire) (o : Array Std.Usize 13#usize) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, wires1) => engine.circuit.Circuit.new_loop3.body words o iter1
      wires1)
    (iter, wires)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::new]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.Circuit.new
  (row : params.Row) (far : Std.Usize) (words : Std.Usize)
  (fair : alloc.vec.Vec engine.small.Wire)
  (masks : alloc.vec.Vec engine.small.Wire) :
  Result engine.circuit.Circuit
  := do
  let i ← 2#usize * row.chain
  let i1 ← engine.circuit.CHAIN
  let i2 ← i1 + i
  let i3 ← i2 + 1#usize
  let wires ←
    engine.circuit.Circuit.new_loop0 { start := 0#usize, «end» := i3 } words
      (alloc.vec.Vec.new engine.small.Wire)
  let wires1 ←
    engine.circuit.Circuit.new_loop1 { start := 0#usize, «end» := 2#usize }
      words fair wires
  let wires2 ←
    engine.circuit.Circuit.new_loop2 { start := 0#usize, «end» := row.chain }
      fair wires1
  let w ← engine.small.Wire.one words
  let i4 ← engine.circuit.CHAIN
  let i5 ← i4 + row.chain
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      engine.small.Wire) wires2 i5
  let w1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.small.Wire) fair 94#usize
  let w2 ← engine.small.Wire.copy w1
  let wires3 := index_mut_back w
  let i6 ← engine.circuit.CHAIN
  let i7 ← i6 + row.chain
  let i8 ← i7 + 1#usize
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      engine.small.Wire) wires3 i8
  let wires4 := index_mut_back1 w2
  let wires5 ←
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend Global
      (core.iter.traits.collect.IntoIteratorVec engine.small.Wire) wires4 masks
  let o ← engine.circuit.carries row
  let wires6 ←
    engine.circuit.Circuit.new_loop3
      { start := 0#usize, «end» := params.SCORE_BITS } words wires5 o
  ok
    {
      row,
      far,
      words,
      wires := wires6,
      shown := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
    }

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::set]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.Circuit.set
  (self : engine.circuit.Circuit) (wire1 : Std.Usize)
  (value : engine.small.Wire) :
  Result engine.circuit.Circuit
  := do
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      engine.small.Wire) self.wires wire1
  let v := index_mut_back value
  ok { self with wires := v }

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::product]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.Circuit.product
  (self : engine.circuit.Circuit) (x : Std.Usize) (y : Std.Usize)
  (out : Std.Usize) :
  Result engine.circuit.Output
  := do
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.small.Wire) self.wires x
  let w1 ← engine.small.Wire.copy w
  let w2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.small.Wire) self.wires y
  let w3 ← engine.small.Wire.copy w2
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (w1, w3) ] : Array
      (engine.small.Wire × engine.small.Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let w4 ← engine.small.Wire.zero self.words
  ok { products := ret, linear := w4, out := (some out) }

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::form]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.form_loop.body
  (v : alloc.vec.Vec engine.small.Wire) (t : Std.Usize) (f : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire)
    engine.small.Wire)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← f >>> x
    let i1 ← lift (i &&& 1#u16)
    if i1 = 1#u16
    then
      let i2 ← engine.circuit.TABLE
      let i3 ← t * i2
      let i4 ← i3 + x
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.small.Wire) v i4
      let out1 ← engine.small.Wire.add out w
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::form]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.form_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.small.Wire)
  (t : Std.Usize) (f : Std.U16) (out : engine.small.Wire) :
  Result engine.small.Wire
  := do
  loop
    (fun (iter1, out1) => engine.circuit.Circuit.form_loop.body v t f iter1
      out1)
    (iter, out)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::form]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.Circuit.form
  (self : engine.circuit.Circuit) (t : Std.Usize) (f : Std.U16) :
  Result engine.small.Wire
  := do
  let out ← engine.small.Wire.zero self.words
  engine.circuit.Circuit.form_loop { start := 0#usize, «end» := 16#usize }
    self.wires t f out

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::first_zero]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.first_zero_loop.body
  (self : engine.circuit.Circuit) (t : Std.Usize) (b : Std.Usize)
  (digits : alloc.vec.Vec Std.U16) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (engine.small.Wire × engine.small.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (engine.small.Wire × engine.small.Wire))) (alloc.vec.Vec (engine.small.Wire
    × engine.small.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let before ←
      if s = 0#usize
      then do
           let i ← engine.circuit.TABLE
           t * i
      else do
           let i ← h + s
           i - 1#usize
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) self.wires before
    let i ← h + s
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) self.wires i
    let w2 ← engine.small.Wire.plus w w1
    let i1 ← Array.index_usize engine.circuit.STARTS b
    let i2 ← 42#usize - i1
    let i3 ← i2 - s
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        digits i3
    let w3 ← engine.circuit.Circuit.form self t i4
    let out1 ← alloc.vec.Vec.push out (w2, w3)
    ok (cont (iter1, out1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::first_zero]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.first_zero_loop
  (iter : core.ops.range.Range Std.Usize) (self : engine.circuit.Circuit)
  (t : Std.Usize) (b : Std.Usize) (digits : alloc.vec.Vec Std.U16)
  (h : Std.Usize) (out : alloc.vec.Vec (engine.small.Wire × engine.small.Wire))
  :
  Result (alloc.vec.Vec (engine.small.Wire × engine.small.Wire))
  := do
  loop
    (fun (iter1, out1) => engine.circuit.Circuit.first_zero_loop.body self t b
      digits h iter1 out1)
    (iter, out)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::first_zero]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.Circuit.first_zero
  (self : engine.circuit.Circuit) (t : Std.Usize) (b : Std.Usize) :
  Result (alloc.vec.Vec (engine.small.Wire × engine.small.Wire))
  := do
  let a ← Array.index_usize coin.THRESHOLDS t
  let digits ← engine.circuit.forms a 43#usize
  let i ← engine.circuit.TABLE
  let i1 ← t * i
  let i2 ← i1 + 59#usize
  let i3 ← Array.index_usize engine.circuit.STARTS b
  let h ← i2 + i3
  let i4 ← Array.index_usize engine.circuit.BLOCKS b
  let out :=
    alloc.vec.Vec.with_capacity (engine.small.Wire × engine.small.Wire) i4
  let i5 ← Array.index_usize engine.circuit.BLOCKS b
  engine.circuit.Circuit.first_zero_loop { start := 0#usize, «end» := i5 } self
    t b digits h out

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.table_loop0.body
  (self : engine.circuit.Circuit) (r : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.circuit.Output) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.circuit.Output)) (alloc.vec.Vec engine.circuit.Output))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← core.num.Usize.count_ones x
    let ones ← lift (UScalar.cast .Usize i)
    if ones > 1#usize
    then
      let i1 ← core.num.Usize.div_ceil ones 2#usize
      if r = i1
      then
        let low ←
          if x = 15#usize
          then ok 3#usize
          else do
               let i2 ← core.num.Usize.wrapping_neg x
               ok (x &&& i2)
        let i2 ← m + low
        let i3 ← lift (x ^^^ low)
        let i4 ← m + i3
        let i5 ← m + x
        let o1 ← engine.circuit.Circuit.product self i2 i4 i5
        let out1 ← alloc.vec.Vec.push out o1
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.table_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.circuit.Circuit)
  (r : Std.Usize) (out : alloc.vec.Vec engine.circuit.Output) (m : Std.Usize) :
  Result (alloc.vec.Vec engine.circuit.Output)
  := do
  loop
    (fun (iter1, out1) => engine.circuit.Circuit.table_loop0.body self r m
      iter1 out1)
    (iter, out)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop body 1:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.table_loop1.body
  (self : engine.circuit.Circuit) (r : Std.Usize) (bits : Std.Usize)
  (h : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.circuit.Output) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.circuit.Output)) (alloc.vec.Vec engine.circuit.Output))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← Array.index_usize engine.circuit.BLOCKS b
    if r < i
    then
      let i1 ← Array.index_usize engine.circuit.STARTS b
      let i2 ← h + i1
      let i3 ← i2 + r
      let i4 ← i3 - 1#usize
      let i5 ← Array.index_usize engine.circuit.STARTS b
      let i6 ← bits + i5
      let i7 ← i6 + r
      let i8 ← Array.index_usize engine.circuit.STARTS b
      let i9 ← h + i8
      let i10 ← i9 + r
      let o1 ← engine.circuit.Circuit.product self i4 i7 i10
      let out1 ← alloc.vec.Vec.push out o1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop 1:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.table_loop1
  (iter : core.ops.range.Range Std.Usize) (self : engine.circuit.Circuit)
  (r : Std.Usize) (out : alloc.vec.Vec engine.circuit.Output)
  (bits : Std.Usize) (h : Std.Usize) :
  Result (alloc.vec.Vec engine.circuit.Output)
  := do
  loop
    (fun (iter1, out1) => engine.circuit.Circuit.table_loop1.body self r bits h
      iter1 out1)
    (iter, out)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop body 2:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.table_loop2.body
  (self : engine.circuit.Circuit) (t : Std.Usize) (r : Std.Usize)
  (v : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.circuit.Output) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.circuit.Output)) (engine.circuit.Circuit × (alloc.vec.Vec
    engine.circuit.Output)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some b =>
    let i ← Array.index_usize engine.circuit.BLOCKS b
    if r = i
    then
      let v1 ← engine.circuit.Circuit.first_zero self t b
      let w ← engine.small.Wire.zero self.words
      let i1 ← v + b
      let out1 ←
        alloc.vec.Vec.push out
          ({ products := v1, linear := w, out := (some i1) } :
          engine.circuit.Output)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop 2:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.table_loop2
  (iter : core.ops.range.Range Std.Usize) (self : engine.circuit.Circuit)
  (t : Std.Usize) (r : Std.Usize) (out : alloc.vec.Vec engine.circuit.Output)
  (v : Std.Usize) :
  Result (engine.circuit.Circuit × (alloc.vec.Vec engine.circuit.Output))
  := do
  loop
    (fun (iter1, out1) => engine.circuit.Circuit.table_loop2.body self t r v
      iter1 out1)
    (iter, out)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop body 3:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.table_loop3.body
  (self : engine.circuit.Circuit) (v : Std.Usize)
  (none1 : Array Std.Usize 4#usize) (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec (engine.small.Wire × engine.small.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (engine.small.Wire × engine.small.Wire))) (engine.circuit.Circuit ×
    (alloc.vec.Vec (engine.small.Wire × engine.small.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, products))
  | some b =>
    let i ← b - 1#usize
    let i1 ← Array.index_usize none1 i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) self.wires i1
    let w1 ← engine.small.Wire.copy w
    let i2 ← v + b
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) self.wires i2
    let w3 ← engine.small.Wire.copy w2
    let products1 ← alloc.vec.Vec.push products (w1, w3)
    ok (cont (iter1, products1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop 3:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.table_loop3
  (iter : core.ops.range.Range Std.Usize) (self : engine.circuit.Circuit)
  (v : Std.Usize) (none1 : Array Std.Usize 4#usize)
  (products : alloc.vec.Vec (engine.small.Wire × engine.small.Wire)) :
  Result (engine.circuit.Circuit × (alloc.vec.Vec (engine.small.Wire ×
    engine.small.Wire)))
  := do
  loop
    (fun (iter1, products1) => engine.circuit.Circuit.table_loop3.body self v
      none1 iter1 products1)
    (iter, products)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop body 4:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.table_loop4.body
  (r : params.Row) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec engine.small.Wire)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (t : Std.Usize) (m : Std.Usize)
  (keep : Std.Usize) («alias» : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.circuit.Output) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.circuit.Output)) (alloc.vec.Vec engine.circuit.Output))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        «alias» b
    let linear ←
      engine.circuit.Circuit.form
        { row := r, far := i, words := i1, wires := v, shown := v1 } t i2
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) v keep
    let w1 ← engine.small.Wire.copy w
    let i3 ← 1#usize <<< b
    let i4 ← m + i3
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) v i4
    let w3 ← engine.small.Wire.plus w2 linear
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (w1, w3) ] : Array
        (engine.small.Wire × engine.small.Wire) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let i5 ← 4#usize * t
    let i6 ← engine.circuit.E
    let i7 ← i6 + i5
    let i8 ← i7 + b
    let out1 ←
      alloc.vec.Vec.push out ({ products := ret, linear, out := (some i8) } :
        engine.circuit.Output)
    ok (cont (iter1, out1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop 4:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.table_loop4
  (iter : core.ops.range.Range Std.Usize) (r : params.Row) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec engine.small.Wire)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (t : Std.Usize)
  (out : alloc.vec.Vec engine.circuit.Output) (m : Std.Usize)
  (keep : Std.Usize) («alias» : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec engine.circuit.Output)
  := do
  loop
    (fun (iter1, out1) => engine.circuit.Circuit.table_loop4.body r i i1 v v1 t
      m keep «alias» iter1 out1)
    (iter, out)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop body 5:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.table_loop5.body
  (self : engine.circuit.Circuit) (t : Std.Usize) (m : Std.Usize)
  (keep : Std.Usize) («alias» : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.circuit.Output) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.circuit.Output)) (alloc.vec.Vec engine.circuit.Output))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        «alias» b
    let linear ← engine.circuit.Circuit.form self t i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) self.wires keep
    let w1 ← engine.small.Wire.copy w
    let i1 ← 1#usize <<< b
    let i2 ← m + i1
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) self.wires i2
    let w3 ← engine.small.Wire.plus w2 linear
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (w1, w3) ] : Array
        (engine.small.Wire × engine.small.Wire) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let i3 ← 4#usize * t
    let i4 ← engine.circuit.E
    let i5 ← i4 + i3
    let i6 ← i5 + b
    let out1 ←
      alloc.vec.Vec.push out ({ products := ret, linear, out := (some i6) } :
        engine.circuit.Output)
    ok (cont (iter1, out1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]: loop 5:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.table_loop5
  (iter : core.ops.range.Range Std.Usize) (self : engine.circuit.Circuit)
  (t : Std.Usize) (out : alloc.vec.Vec engine.circuit.Output) (m : Std.Usize)
  (keep : Std.Usize) («alias» : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec engine.circuit.Output)
  := do
  loop
    (fun (iter1, out1) => engine.circuit.Circuit.table_loop5.body self t m keep
      «alias» iter1 out1)
    (iter, out)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::table]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.Circuit.table
  (self : engine.circuit.Circuit) (t : Std.Usize) (r : Std.Usize)
  (out : alloc.vec.Vec engine.circuit.Output) :
  Result (alloc.vec.Vec engine.circuit.Output)
  := do
  let i ← engine.circuit.TABLE
  let m ← t * i
  let i1 ← engine.circuit.TABLE
  let i2 ← t * i1
  let bits ← i2 + 16#usize
  let i3 ← engine.circuit.TABLE
  let i4 ← t * i3
  let h ← i4 + 59#usize
  let i5 ← engine.circuit.TABLE
  let i6 ← t * i5
  let v ← i6 + 102#usize
  let i7 ← engine.circuit.TABLE
  let i8 ← t * i7
  let p ← i8 + 107#usize
  let i9 ← engine.circuit.TABLE
  let i10 ← t * i9
  let keep ← i10 + 112#usize
  let out1 ←
    engine.circuit.Circuit.table_loop0 { start := 0#usize, «end» := 16#usize }
      self r out m
  let out2 ←
    engine.circuit.Circuit.table_loop1 { start := 0#usize, «end» := 5#usize }
      self r out1 bits h
  let (self1, out3) ←
    engine.circuit.Circuit.table_loop2 { start := 1#usize, «end» := 5#usize }
      self t r out2 v
  let i11 ← h + 7#usize
  let i12 ← p + 1#usize
  let i13 ← p + 2#usize
  let i14 ← p + 3#usize
  let out4 ←
    if 8#usize <= r
    then
      if r <= 10#usize
      then
        do
        let b ← r - 7#usize
        let i15 ← b - 1#usize
        let i16 ←
          Array.index_usize (Array.make 4#usize [ i11, i12, i13, i14 ]) i15
        let i17 ← Array.index_usize engine.circuit.STARTS b
        let i18 ← h + i17
        let i19 ← Array.index_usize engine.circuit.BLOCKS b
        let i20 ← i18 + i19
        let i21 ← i20 - 1#usize
        let i22 ← p + b
        let o ← engine.circuit.Circuit.product self1 i16 i21 i22
        alloc.vec.Vec.push out3 o
      else ok out3
    else ok out3
  if r = 11#usize
  then
    let products ← engine.circuit.Circuit.first_zero self1 t 0#usize
    let (self2, products1) ←
      engine.circuit.Circuit.table_loop3 { start := 1#usize, «end» := 5#usize }
        self1 v (Array.make 4#usize [ i11, i12, i13, i14 ]) products
    let w ← engine.small.Wire.zero self2.words
    let out5 ←
      alloc.vec.Vec.push out4
        ({ products := products1, linear := w, out := (some keep) } :
        engine.circuit.Output)
    if r = 12#usize
    then
      let a ← Array.index_usize coin.ALIASES t
      let «alias» ← engine.circuit.forms a 4#usize
      engine.circuit.Circuit.table_loop4 { start := 0#usize, «end» := 4#usize }
        self2.row self2.far self2.words self2.wires self2.shown t out5 m keep
        «alias»
    else ok out5
  else
    if r = 12#usize
    then
      let a ← Array.index_usize coin.ALIASES t
      let «alias» ← engine.circuit.forms a 4#usize
      engine.circuit.Circuit.table_loop5 { start := 0#usize, «end» := 4#usize }
        self1 t out4 m keep «alias»
    else ok out4

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::column]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.column_loop0.body
  (o : Array Std.Usize 13#usize) (iter : core.ops.range.Range Std.Usize)
  (carried : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done carried)
  | some j =>
    let i ← Array.index_usize o j
    let carried1 ← carried + i
    ok (cont (iter1, carried1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::column]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.column_loop0
  (iter : core.ops.range.Range Std.Usize) (o : Array Std.Usize 13#usize)
  (carried : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, carried1) => engine.circuit.Circuit.column_loop0.body o iter1
      carried1)
    (iter, carried)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::column]: loop body 1:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.column_loop1.body
  (l : Std.Usize) (masks : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some a =>
    let i ← params.SCORE_BITS * a
    let i1 ← masks + i
    let i2 ← i1 + l
    let list1 ← alloc.vec.Vec.push list i2
    ok (cont (iter1, list1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::column]: loop 1:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.column_loop1
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize) (masks : Std.Usize)
  (list : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, list1) => engine.circuit.Circuit.column_loop1.body l masks
      iter1 list1)
    (iter, list)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::column]: loop body 2:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.column_loop2.body
  (carried : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some j =>
    let i ← carried + j
    let list1 ← alloc.vec.Vec.push list i
    ok (cont (iter1, list1))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::column]: loop 2:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.column_loop2
  (iter : core.ops.range.Range Std.Usize) (carried : Std.Usize)
  (list : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, list1) => engine.circuit.Circuit.column_loop2.body carried
      iter1 list1)
    (iter, list)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::column]: loop body 3:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.column_loop3.body
  (v : alloc.vec.Vec engine.small.Wire) (l : Std.Usize)
  (o : Array Std.Usize 13#usize) (carried : Std.Usize)
  (list : alloc.vec.Vec Std.Usize) (zero : engine.small.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec engine.circuit.Output) (u : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.circuit.Output) × engine.small.Wire) ((alloc.vec.Vec
    engine.circuit.Output) × engine.small.Wire))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (out, u))
  | some j =>
    let i ← 2#usize * j
    let i1 ← i + 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list i1
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) v i2
    let i3 ← 2#usize * j
    let i4 ← i3 + 2#usize
    let i5 := alloc.vec.Vec.len list
    let y ←
      if i4 < i5
      then
        do
        let i6 ← 2#usize * j
        let i7 ← i6 + 2#usize
        let i8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            list i7
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.small.Wire) v i8
      else ok zero
    let i6 ← l + 1#usize
    let out1 ←
      if i6 < params.SCORE_BITS
      then
        do
        let w ← engine.small.Wire.plus u y
        let w1 ← engine.small.Wire.plus x y
        let y1 ←
          lift (Std.Array.to_slice (Array.make 1#usize [ (w, w1) ] : Array
            (engine.small.Wire × engine.small.Wire) 1#usize))
        let ret := alloc.slice.Slice.into_vec y1
        let w2 ← engine.small.Wire.copy y
        let i7 ← Array.index_usize o l
        let i8 ← carried + i7
        let i9 ← i8 + j
        alloc.vec.Vec.push out
          ({ products := ret, linear := w2, out := (some i9) } :
          engine.circuit.Output)
      else ok out
    let u1 ← engine.small.Wire.add u x
    let u2 ← engine.small.Wire.add u1 y
    ok (cont (iter1, out1, u2))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::column]: loop 3:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.column_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.small.Wire)
  (l : Std.Usize) (out : alloc.vec.Vec engine.circuit.Output)
  (o : Array Std.Usize 13#usize) (carried : Std.Usize)
  (list : alloc.vec.Vec Std.Usize) (u : engine.small.Wire)
  (zero : engine.small.Wire) :
  Result ((alloc.vec.Vec engine.circuit.Output) × engine.small.Wire)
  := do
  loop
    (fun (iter1, out1, u1) => engine.circuit.Circuit.column_loop3.body v l o
      carried list zero iter1 out1 u1)
    (iter, out, u)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::column]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.Circuit.column
  (self : engine.circuit.Circuit) (l : Std.Usize)
  (out : alloc.vec.Vec engine.circuit.Output) :
  Result (engine.circuit.Circuit × (alloc.vec.Vec engine.circuit.Output))
  := do
  let o ← engine.circuit.carries self.row
  let i ← 2#usize * self.row.chain
  let i1 ← engine.circuit.CHAIN
  let i2 ← i1 + i
  let masks ← i2 + 1#usize
  let i3 ← params.SCORE_BITS * self.row.active
  let carried ← masks + i3
  let carried1 ←
    engine.circuit.Circuit.column_loop0 { start := 0#usize, «end» := l } o
      carried
  let list ←
    engine.circuit.Circuit.column_loop1
      { start := 0#usize, «end» := self.row.active } l masks (alloc.vec.Vec.new
      Std.Usize)
  let i4 ← Array.index_usize o l
  let list1 ←
    engine.circuit.Circuit.column_loop2 { start := 0#usize, «end» := i4 }
      carried1 list
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) list1
      0#usize
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.small.Wire) self.wires i5
  let u ← engine.small.Wire.copy w
  let zero ← engine.small.Wire.zero self.words
  let i6 := alloc.vec.Vec.len list1
  let i7 ← i6 / 2#usize
  let (out1, u1) ←
    engine.circuit.Circuit.column_loop3 { start := 0#usize, «end» := i7 }
      self.wires l out o carried1 list1 u zero
  let i8 ← engine.circuit.W
  let i9 ← i8 + l
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      engine.small.Wire) self.wires i9
  let v := index_mut_back u1
  ok ({ self with wires := v }, out1)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::open]: loop body 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.circuit.Circuit.open_loop.body
  (v : alloc.vec.Vec engine.small.Wire) (l : Std.Usize) (q : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (top : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire)
    engine.small.Wire)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some s =>
    let i ← l - 8#usize
    let i1 ← s >>> i
    let i2 ← lift (i1 &&& 1#usize)
    if i2 = 1#usize
    then
      let i3 ← q + s
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.small.Wire) v i3
      let top1 ← engine.small.Wire.add top w
      let i4 ← q + s
      let i5 ← i4 + 1#usize
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.small.Wire) v i5
      let top2 ← engine.small.Wire.add top1 w1
      ok (cont (iter1, top2))
    else ok (cont (iter1, top))

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::open]: loop 0:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
@[rust_loop]
def _root_.pingo.engine.circuit.Circuit.open_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec engine.small.Wire)
  (l : Std.Usize) (q : Std.Usize) (top : engine.small.Wire) :
  Result engine.small.Wire
  := do
  loop
    (fun (iter1, top1) => engine.circuit.Circuit.open_loop.body v l q iter1
      top1)
    (iter, top)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::open]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.Circuit.open
  (self : engine.circuit.Circuit) (l : Std.Usize) :
  Result (engine.circuit.Output × engine.circuit.Circuit)
  := do
  if l >= 8#usize
  then
    let i ← engine.circuit.CHAIN
    let q ← i + self.row.chain
    let top ← engine.small.Wire.zero self.words
    let top1 ←
      engine.circuit.Circuit.open_loop
        { start := 0#usize, «end» := self.row.chain } self.wires l q top
    let i1 ← l - 8#usize
    let i2 ← self.far >>> i1
    let i3 ← lift (i2 &&& 1#usize)
    let top2 ←
      if i3 = 1#usize
      then
        do
        let i4 ← q + self.row.chain
        let w ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            engine.small.Wire) self.wires i4
        engine.small.Wire.add top1 w
      else ok top1
    let i4 ← engine.circuit.E
    let i5 ← i4 + l
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) self.wires i5
    let v := index_mut_back top2
    let i6 ← engine.circuit.W
    let i7 ← i6 + l
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) v i7
    let i8 ← engine.circuit.E
    let i9 ← i8 + l
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) v i9
    let linear ← engine.small.Wire.plus w w1
    if l > 0#usize
    then
      let i10 ← engine.circuit.W
      let i11 ← i10 + l
      let i12 ← i11 - 1#usize
      let w2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.small.Wire) v i12
      let i13 ← engine.circuit.E
      let i14 ← i13 + l
      let i15 ← i14 - 1#usize
      let e ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.small.Wire) v i15
      let w3 ← engine.small.Wire.plus w2 e
      let i16 ← l - 1#usize
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U64)) self.shown i16
      let s := alloc.vec.Vec.deref v1
      let linear1 ← engine.small.Wire.add_unless linear w3 s
      let w4 ← engine.small.Wire.copy w2
      let w5 ← engine.small.Wire.copy e
      let products ←
        alloc.vec.Vec.push (alloc.vec.Vec.new (engine.small.Wire ×
          engine.small.Wire)) (w4, w5)
      ok ({ products, linear := linear1, out := none },
        { self with wires := v })
    else
      ok
        ({
           products :=
             (alloc.vec.Vec.new (engine.small.Wire × engine.small.Wire)),
           linear,
           out := none
         }, { self with wires := v })
  else
    let i ← engine.circuit.W
    let i1 ← i + l
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) self.wires i1
    let i2 ← engine.circuit.E
    let i3 ← i2 + l
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.small.Wire) self.wires i3
    let linear ← engine.small.Wire.plus w w1
    if l > 0#usize
    then
      let i4 ← engine.circuit.W
      let i5 ← i4 + l
      let i6 ← i5 - 1#usize
      let w2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.small.Wire) self.wires i6
      let i7 ← engine.circuit.E
      let i8 ← i7 + l
      let i9 ← i8 - 1#usize
      let e ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.small.Wire) self.wires i9
      let w3 ← engine.small.Wire.plus w2 e
      let i10 ← l - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U64)) self.shown i10
      let s := alloc.vec.Vec.deref v
      let linear1 ← engine.small.Wire.add_unless linear w3 s
      let w4 ← engine.small.Wire.copy w2
      let w5 ← engine.small.Wire.copy e
      let products ←
        alloc.vec.Vec.push (alloc.vec.Vec.new (engine.small.Wire ×
          engine.small.Wire)) (w4, w5)
      ok ({ products, linear := linear1, out := none }, self)
    else
      ok
        ({
           products :=
             (alloc.vec.Vec.new (engine.small.Wire × engine.small.Wire)),
           linear,
           out := none
         }, self)

/-- [pingo::engine::circuit::{pingo::engine::circuit::Circuit}::round]:
    Source: 'glaze/shared/src/engine/circuit.rs' -/
def _root_.pingo.engine.circuit.Circuit.round
  (self : engine.circuit.Circuit) (r : Std.Usize) :
  Result ((alloc.vec.Vec engine.circuit.Output) × engine.circuit.Circuit)
  := do
  let out ←
    engine.circuit.Circuit.table self 0#usize r (alloc.vec.Vec.new
      engine.circuit.Output)
  let out1 ← engine.circuit.Circuit.table self 1#usize r out
  let out2 ←
    if r < self.row.chain
    then
      do
      let i ← engine.circuit.CHAIN
      let q ← i + self.row.chain
      let i1 ← q + r
      let i2 ← engine.circuit.CHAIN
      let i3 ← i2 + r
      let i4 ← q + r
      let i5 ← i4 + 1#usize
      let o ← engine.circuit.Circuit.product self i1 i3 i5
      alloc.vec.Vec.push out1 o
    else ok out1
  let (self1, out3) ←
    if r <= params.SCORE_BITS
    then do
         let i ← r - 1#usize
         engine.circuit.Circuit.column self i out2
    else ok (self, out2)
  if r >= engine.circuit.FIRST_OPEN
  then
    let i ← r - engine.circuit.FIRST_OPEN
    let (o, self2) ← engine.circuit.Circuit.open self1 i
    let out4 ← alloc.vec.Vec.push out3 o
    ok (out4, self2)
  else ok (out3, self1)

end pingo
