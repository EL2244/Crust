-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.CircuitHot
import Rust.MoulinMajorityFull.Funs.Dist
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Lib
import Rust.MoulinMajorityFull.Funs.Params
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Circuit
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Program
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::number]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.number
  (self : circuit.Coin) (i : Std.Usize) : Result program.Wires := do
  if i < dist.NUMBERS
  then Array.index_usize self.numbers i
  else let i1 ← i - dist.NUMBERS
       Array.index_usize self.candidates i1

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::pairs]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.impl.pairs_loop0.body
  (self : circuit.Coin) (iter : core.ops.range.Range Std.Usize)
  (high : alloc.vec.Vec program.Wires) (low : alloc.vec.Vec program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wires) × (alloc.vec.Vec program.Wires)) ((alloc.vec.Vec
    program.Wires) × (alloc.vec.Vec program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low))
  | some i =>
    let bits ← circuit.Coin.number self i
    let i1 ← program.Wires.impl.len bits
    let w ← program.Wires.slice bits { start := 1#usize, «end» := i1 }
    let w1 ← program.Wires.every w 2#usize
    let high1 ← alloc.vec.Vec.push high w1
    let w2 ← program.Wires.every bits 2#usize
    let low1 ← alloc.vec.Vec.push low w2
    ok (cont (iter1, high1, low1))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::pairs]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.impl.pairs_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (high : alloc.vec.Vec program.Wires) (low : alloc.vec.Vec program.Wires) :
  Result ((alloc.vec.Vec program.Wires) × (alloc.vec.Vec program.Wires))
  := do
  loop
    (fun (iter1, high1, low1) => circuit.Coin.impl.pairs_loop0.body self iter1
      high1 low1)
    (iter, high, low)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::pairs]: loop body 1:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.impl.pairs_loop1.body
  (products : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Coin) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Coin ×
    Std.Usize) circuit.Coin)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let w ← circuit.Coin.number self i
    let i1 ← program.Wires.impl.len w
    let count ← i1 / 2#usize
    let i2 ← «at» + count
    let w1 ← program.Wires.slice products { start := «at», «end» := i2 }
    let v ← alloc.vec.Vec.push self.pairs w1
    let at1 ← «at» + count
    ok (cont (iter1, { self with pairs := v }, at1))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::pairs]: loop 1:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.impl.pairs_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (products : program.Wires) («at» : Std.Usize) :
  Result circuit.Coin
  := do
  loop
    (fun (iter1, self1, at1) => circuit.Coin.impl.pairs_loop1.body products
      iter1 self1 at1)
    (iter, self, «at»)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::pairs]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.impl.pairs
  (self : circuit.Coin) (program1 : program.Program) :
  Result (circuit.Coin × program.Program)
  := do
  let i ← dist.NUMBERS + dist.CANDIDATES
  let (high, low) ←
    circuit.Coin.impl.pairs_loop0 { start := 0#usize, «end» := i } self
      (alloc.vec.Vec.new program.Wires) (alloc.vec.Vec.new program.Wires)
  let s := alloc.vec.Vec.deref high
  let (high1, program2) ← program.Program.concat program1 s
  let s1 := alloc.vec.Vec.deref low
  let (low1, program3) ← program.Program.concat program2 s1
  let (products, program4) ← program.Program.times program3 high1 low1
  let i1 ← dist.NUMBERS + dist.CANDIDATES
  let self1 ←
    circuit.Coin.impl.pairs_loop1 { start := 0#usize, «end» := i1 } self
      products 0#usize
  ok (self1, program4)

/-- [moulin_majority_full::circuit::parts]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.parts_loop.body
  {C : Std.Usize} (wires : program.Wires) (first : Std.Usize)
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array program.Wires C) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array program.Wires
    C)) (Array program.Wires C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← width * i
    let i2 ← first + i1
    let i3 ← i + 1#usize
    let i4 ← width * i3
    let i5 ← first + i4
    let w ← program.Wires.slice wires { start := i2, «end» := i5 }
    let a ← Array.update out i w
    ok (cont (iter1, a))

/-- [moulin_majority_full::circuit::parts]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.parts_loop
  {C : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (wires : program.Wires) (first : Std.Usize) (width : Std.Usize)
  (out : Array program.Wires C) :
  Result (Array program.Wires C)
  := do
  loop
    (fun (iter1, out1) => circuit.parts_loop.body wires first width iter1 out1)
    (iter, out)

/-- [moulin_majority_full::circuit::parts]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.parts
  (C : Std.Usize) (wires : program.Wires) (first : Std.Usize)
  (width : Std.Usize) :
  Result (Array program.Wires C)
  := do
  let out := Array.repeat C wires
  circuit.parts_loop { start := 0#usize, «end» := C } wires first width out

/-- [moulin_majority_full::circuit::{impl core::default::Default for moulin_majority_full::circuit::Comparisons}::default]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Comparisons.Insts.CoreDefaultDefault.default
  : Result circuit.Comparisons := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec (program.Wire
      × program.Wire))
  ok { lists := v }

/-- [moulin_majority_full::circuit::MISSING]
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.circuit.MISSING : program.Wire := core.num.U32.MAX

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::of_bits]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.of_bits (bits : program.Wires) : Result circuit.Coin := do
  let noise ← dist.NUMBERS * dist.NUMBER_BITS
  let i ← dist.NUMBERS * dist.NUMBER_BITS
  let candidates ← i + dist.NOISE_BITS
  let a ← circuit.parts 12#usize bits 0#usize dist.NUMBER_BITS
  let w ← program.Wires.slice bits { start := noise, «end» := candidates }
  let a1 ← circuit.parts 2#usize bits candidates dist.CANDIDATE_BITS
  let c ← circuit.Comparisons.Insts.CoreDefaultDefault.default
  let a2 := Array.repeat 128#usize circuit.MISSING
  let a3 := Array.repeat 2#usize a2
  ok
    {
      numbers := a,
      noise := w,
      candidates := a1,
      pairs := (alloc.vec.Vec.new program.Wires),
      comparisons := c,
      sets := a3,
      bounds := core.num.Usize.MAX
    }

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Signs}::term]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Signs.term
  (self : circuit.Signs) (factor : field.Fp) :
  Result (program.Wires × program.By)
  := do
  let b ← program.By.kept factor self.inverses
  ok (self.a, b)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Signs}::len]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Signs.len (self : circuit.Signs) : Result Std.Usize := do
  program.Wires.impl.len self.a

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Signs}::bits]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Signs.bits
  (self : circuit.Signs) (program1 : program.Program) :
  Result (program.Wires × program.Program)
  := do
  let w ← program.Program.one program1
  let i ← circuit.Signs.len self
  let one ← program.Wires.repeat w i
  let f ← program.HALF
  let b ← program.By.number f
  let f1 ← program.HALF
  let p ← circuit.Signs.term self f1
  let s ← lift (Array.to_slice (Array.make 2#usize [ (one, b), p ]))
  program.Program.lanes program1 s

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Signs}::new]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Signs.new
  (program1 : program.Program) (a : program.Wires) : Result circuit.Signs := do
  let k ← program.Program.roots program1 a
  ok { a, inverses := k }

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::new]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.new
  (program1 : program.Program) (a : program.Wires) :
  Result (circuit.Coin × program.Program)
  := do
  let s ← circuit.Signs.new program1 a
  let (bits, program2) ← circuit.Signs.bits s program1
  let c ← circuit.Coin.of_bits bits
  ok (c, program2)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Block}::lb_lc]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Block.lb_lc
  (self : circuit.Block) (program1 : program.Program) :
  Result (circuit.Block × program.Program)
  := do
  let w ← Array.index_usize self.sums 1#usize
  let w1 ← Array.index_usize self.sums 2#usize
  let (w2, program2) ← program.Program.times program1 w w1
  ok ({ self with product := w2 }, program2)

/-- [moulin_majority_full::circuit::half]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.half (x : Std.I64) : Result field.Fp := do
  let f ← field.Fp.from_i64 x
  let f1 ← program.HALF
  field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1

/-- [moulin_majority_full::circuit::counted]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.counted_loop.body
  (program1 : program.Program) (runs : Array program.Wires 22#usize)
  (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec (program.Wires × program.By)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wires × program.By))) (alloc.vec.Vec (program.Wires ×
    program.By)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some i =>
    let w ← Array.index_usize runs i
    let s ← circuit.Signs.new program1 w
    let f ← program.HALF
    let p ← circuit.Signs.term s f
    let inputs1 ← alloc.vec.Vec.push inputs p
    ok (cont (iter1, inputs1))

/-- [moulin_majority_full::circuit::counted]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.counted_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (runs : Array program.Wires 22#usize)
  (inputs : alloc.vec.Vec (program.Wires × program.By)) :
  Result (alloc.vec.Vec (program.Wires × program.By))
  := do
  loop
    (fun (iter1, inputs1) => circuit.counted_loop.body program1 runs iter1
      inputs1)
    (iter, inputs)

/-- [moulin_majority_full::circuit::counted]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.counted
  (program1 : program.Program) (runs : Array program.Wires 22#usize) :
  Result (program.Wires × program.Program)
  := do
  let i ← dist.BITS + 1#usize
  let inputs := alloc.vec.Vec.with_capacity (program.Wires × program.By) i
  let w ← program.Program.one program1
  let i1 ← dist.SIGNS + dist.BITS
  let w1 ← Array.index_usize runs i1
  let i2 ← program.Wires.impl.len w1
  let w2 ← program.Wires.repeat w i2
  let i3 ← lift (UScalar.hcast .I64 dist.BITS)
  let f ← circuit.half i3
  let b ← program.By.number f
  let inputs1 ← alloc.vec.Vec.push inputs (w2, b)
  let i4 ← dist.SIGNS + dist.BITS
  let inputs2 ←
    circuit.counted_loop { start := dist.SIGNS, «end» := i4 } program1 runs
      inputs1
  let s := alloc.vec.Vec.deref inputs2
  program.Program.lanes program1 s

/-- [moulin_majority_full::circuit::weighed]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.weighed_loop.body
  (program1 : program.Program) (runs : Array program.Wires 22#usize)
  (weights : Array Std.I64 14#usize) (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec (program.Wires × program.By)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Wires × program.By))) (alloc.vec.Vec (program.Wires ×
    program.By)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some i =>
    let w ← Array.index_usize runs i
    let s ← circuit.Signs.new program1 w
    let i1 ← Array.index_usize weights i
    let f ← circuit.half i1
    let p ← circuit.Signs.term s f
    let inputs1 ← alloc.vec.Vec.push inputs p
    ok (cont (iter1, inputs1))

/-- [moulin_majority_full::circuit::weighed]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (runs : Array program.Wires 22#usize) (weights : Array Std.I64 14#usize)
  (inputs : alloc.vec.Vec (program.Wires × program.By)) :
  Result (alloc.vec.Vec (program.Wires × program.By))
  := do
  loop
    (fun (iter1, inputs1) => circuit.weighed_loop.body program1 runs weights
      iter1 inputs1)
    (iter, inputs)

/-- [moulin_majority_full::circuit::weighed]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.weighed
  (program1 : program.Program) (runs : Array program.Wires 22#usize)
  (weights : Array Std.I64 14#usize) :
  Result (program.Wires × program.Program)
  := do
  let inputs :=
    alloc.vec.Vec.with_capacity (program.Wires × program.By) dist.SIGNS
  let inputs1 ←
    circuit.weighed_loop { start := 0#usize, «end» := dist.SIGNS } program1
      runs weights inputs
  let s := alloc.vec.Vec.deref inputs1
  program.Program.lanes program1 s

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Block}::new]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Block.new
  (program1 : program.Program) (runs : Array program.Wires 22#usize) :
  Result (circuit.Block × program.Program)
  := do
  let (la, program2) ← circuit.weighed program1 runs dist.M
  let (lb, program3) ← circuit.weighed program2 runs dist.V
  let (lc, program4) ← circuit.counted program3 runs
  let i ← dist.SIGNS + dist.BITS
  let w ← Array.index_usize runs i
  let s ← circuit.Signs.new program4 w
  let sg ← circuit.Signs.term s field.Fp.ONE
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ sg ]))
  let (w1, program5) ← program.Program.lanes program4 s1
  let w2 ← program.Wires.dealt { start := 0#usize, «end» := 0#usize }
  ok ({ sg := w1, sums := (Array.make 3#usize [ la, lb, lc ]), product := w2 },
    program5)

/-- [moulin_majority_full::circuit::join_products]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.join_products_loop.body
  (program1 : program.Program) (products : program.Wires) (first : Std.Usize)
  (stage : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (sets : Array program.Wire 128#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array program.Wire
    128#usize)) (Array program.Wire 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some i =>
    let (x, _) ← Slice.index_usize stage i
    let (_, y) ← Slice.index_usize stage i
    let i1 ← first + i
    let w ← program.Program.at program1 products i1
    let i2 ← lift (x ||| y)
    let a ← Array.update sets i2 w
    ok (cont (iter1, a))

/-- [moulin_majority_full::circuit::join_products]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.join_products_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (products : program.Wires) (first : Std.Usize)
  (stage : Slice (Std.Usize × Std.Usize)) (sets : Array program.Wire 128#usize)
  :
  Result (Array program.Wire 128#usize)
  := do
  loop
    (fun (iter1, sets1) => circuit.join_products_loop.body program1 products
      first stage iter1 sets1)
    (iter, sets)

/-- [moulin_majority_full::circuit::join_products]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.join_products
  (program1 : program.Program) (products : program.Wires) (first : Std.Usize)
  (stage : Slice (Std.Usize × Std.Usize)) (sets : Array program.Wire 128#usize)
  :
  Result (Array program.Wire 128#usize)
  := do
  let i := Slice.len stage
  circuit.join_products_loop { start := 0#usize, «end» := i } program1 products
    first stage sets

/-- [moulin_majority_full::circuit::made]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.made (wire1 : program.Wire) : Result program.Wire := do
  let i := circuit.MISSING
  massert (wire1 != i)
  ok wire1

/-- [moulin_majority_full::circuit::join_factors]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.join_factors_loop.body
  (sets : Array program.Wire 128#usize) (stage : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire)) ((alloc.vec.Vec program.Wire)
    × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some i =>
    let (x, _) ← Slice.index_usize stage i
    let (_, y) ← Slice.index_usize stage i
    let w ← Array.index_usize sets x
    let w1 ← circuit.made w
    let xs1 ← alloc.vec.Vec.push xs w1
    let w2 ← Array.index_usize sets y
    let w3 ← circuit.made w2
    let ys1 ← alloc.vec.Vec.push ys w3
    ok (cont (iter1, xs1, ys1))

/-- [moulin_majority_full::circuit::join_factors]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.join_factors_loop
  (iter : core.ops.range.Range Std.Usize) (sets : Array program.Wire 128#usize)
  (stage : Slice (Std.Usize × Std.Usize)) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, xs1, ys1) => circuit.join_factors_loop.body sets stage iter1
      xs1 ys1)
    (iter, xs, ys)

/-- [moulin_majority_full::circuit::join_factors]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.join_factors
  (sets : Array program.Wire 128#usize) (stage : Slice (Std.Usize × Std.Usize))
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  let i := Slice.len stage
  circuit.join_factors_loop { start := 0#usize, «end» := i } sets stage xs ys

/-- [moulin_majority_full::circuit::first_sets]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.first_sets_loop.body
  (program1 : program.Program) (bits : program.Wires)
  (iter : core.ops.range.Range Std.Usize) (sets : Array program.Wire 128#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array program.Wire
    128#usize)) (Array program.Wire 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some bit =>
    let i ← lift (UScalar.cast .Usize dist.CELL_LOG)
    let i1 ← i + bit
    let w ← program.Program.at program1 bits i1
    let i2 ← 1#usize <<< bit
    let a ← Array.update sets i2 w
    ok (cont (iter1, a))

/-- [moulin_majority_full::circuit::first_sets]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.first_sets_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (bits : program.Wires) (sets : Array program.Wire 128#usize) :
  Result (Array program.Wire 128#usize)
  := do
  loop
    (fun (iter1, sets1) => circuit.first_sets_loop.body program1 bits iter1
      sets1)
    (iter, sets)

/-- [moulin_majority_full::circuit::first_sets]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.first_sets
  (program1 : program.Program) (bits : program.Wires) (pairs : program.Wires)
  (sets : Array program.Wire 128#usize) :
  Result (Array program.Wire 128#usize)
  := do
  let i ← dist.TOP_BITS
  let sets1 ←
    circuit.first_sets_loop { start := 0#usize, «end» := i } program1 bits sets
  let w ← program.Program.at program1 pairs 19#usize
  let sets2 ← Array.update sets1 6#usize w
  let w1 ← program.Program.at program1 pairs 20#usize
  let sets3 ← Array.update sets2 24#usize w1
  let w2 ← program.Program.at program1 pairs 21#usize
  Array.update sets3 96#usize w2

/-- [moulin_majority_full::circuit::beside]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.beside_loop.body
  (x : Std.Usize) (ys : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize ys j
    let out1 ← alloc.vec.Vec.push out (x, i)
    ok (cont (iter1, out1))

/-- [moulin_majority_full::circuit::beside]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.beside_loop
  (iter : core.ops.range.Range Std.Usize) (x : Std.Usize)
  (ys : Slice Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => circuit.beside_loop.body x ys iter1 out1)
    (iter, out)

/-- [moulin_majority_full::circuit::beside]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.beside
  (x : Std.Usize) (ys : Slice Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i := Slice.len ys
  circuit.beside_loop { start := 0#usize, «end» := i } x ys out

/-- [moulin_majority_full::circuit::subsets]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.subsets_loop.body
  (set : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← lift (x &&& set)
    if i = x
    then let out1 ← alloc.vec.Vec.push out x
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [moulin_majority_full::circuit::subsets]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.subsets_loop
  (iter : core.ops.range.Range Std.Usize) (set : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => circuit.subsets_loop.body set iter1 out1)
    (iter, out)

/-- [moulin_majority_full::circuit::subsets]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.subsets (set : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← set + 1#usize
  circuit.subsets_loop { start := 1#usize, «end» := i } set (alloc.vec.Vec.new
    Std.Usize)

/-- [moulin_majority_full::circuit::join]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.join_loop.body
  (xs : alloc.vec.Vec Std.Usize) (ys : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) xs
        i
    let s := alloc.vec.Vec.deref ys
    let out1 ← circuit.beside i1 s out
    ok (cont (iter1, out1))

/-- [moulin_majority_full::circuit::join]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.join_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (xs : alloc.vec.Vec Std.Usize)
  (ys : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => circuit.join_loop.body xs ys iter1 out1)
    (iter, out)

/-- [moulin_majority_full::circuit::join]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.join
  (left : Std.Usize) (right : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let xs ← circuit.subsets left
  let ys ← circuit.subsets right
  let i := alloc.vec.Vec.len xs
  circuit.join_loop { start := 0#usize, «end» := i } out xs ys

/-- [moulin_majority_full::circuit::stage]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.stage
  (level : Std.Usize) : Result (alloc.vec.Vec (Std.Usize × Std.Usize)) := do
  massert ((level = 1#usize) || (level = 2#usize))
  if level = 1#usize
  then
    let out ←
      circuit.join 96#usize 24#usize (alloc.vec.Vec.new (Std.Usize ×
        Std.Usize))
    circuit.join 6#usize 1#usize out
  else
    circuit.join 120#usize 7#usize (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.joins_loop0.body
  (program1 : program.Program) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Coin)
    circuit.Coin)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let w ← Array.index_usize self.candidates c
    let i ← dist.NUMBERS + c
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.pairs i
    let (a, index_mut_back) ← Array.index_mut_usize self.sets c
    let a1 ← circuit.first_sets program1 w w1 a
    let a2 := index_mut_back a1
    ok (cont (iter1, { self with sets := a2 }))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.joins_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (program1 : program.Program) :
  Result circuit.Coin
  := do
  loop
    (fun (iter1, self1) => circuit.Coin.joins_loop0.body program1 iter1 self1)
    (iter, self)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop body 1:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.joins_loop1.body
  (self : circuit.Coin) (stage : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire)) (circuit.Coin ×
    (alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, xs, ys))
  | some c =>
    let a ← Array.index_usize self.sets c
    let s := alloc.vec.Vec.deref stage
    let (xs1, ys1) ← circuit.join_factors a s xs ys
    ok (cont (iter1, xs1, ys1))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop 1:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.joins_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (stage : alloc.vec.Vec (Std.Usize × Std.Usize))
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire) :
  Result (circuit.Coin × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    program.Wire))
  := do
  loop
    (fun (iter1, xs1, ys1) => circuit.Coin.joins_loop1.body self stage iter1
      xs1 ys1)
    (iter, xs, ys)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop body 2:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.joins_loop2.body
  (program1 : program.Program) (stage : alloc.vec.Vec (Std.Usize × Std.Usize))
  (products : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Coin)
    circuit.Coin)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let i := alloc.vec.Vec.len stage
    let i1 ← i * c
    let s := alloc.vec.Vec.deref stage
    let (a, index_mut_back) ← Array.index_mut_usize self.sets c
    let a1 ← circuit.join_products program1 products i1 s a
    let a2 := index_mut_back a1
    ok (cont (iter1, { self with sets := a2 }))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop 2:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.joins_loop2
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (program1 : program.Program) (stage : alloc.vec.Vec (Std.Usize × Std.Usize))
  (products : program.Wires) :
  Result circuit.Coin
  := do
  loop
    (fun (iter1, self1) => circuit.Coin.joins_loop2.body program1 stage
      products iter1 self1)
    (iter, self)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop body 3:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.joins_loop3.body
  (self : circuit.Coin) (stage : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire)) (circuit.Coin ×
    (alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, xs, ys))
  | some c =>
    let a ← Array.index_usize self.sets c
    let s := alloc.vec.Vec.deref stage
    let (xs1, ys1) ← circuit.join_factors a s xs ys
    ok (cont (iter1, xs1, ys1))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop 3:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.joins_loop3
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (stage : alloc.vec.Vec (Std.Usize × Std.Usize))
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire) :
  Result (circuit.Coin × (alloc.vec.Vec program.Wire) × (alloc.vec.Vec
    program.Wire))
  := do
  loop
    (fun (iter1, xs1, ys1) => circuit.Coin.joins_loop3.body self stage iter1
      xs1 ys1)
    (iter, xs, ys)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop body 4:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.joins_loop4.body
  (program1 : program.Program) (stage : alloc.vec.Vec (Std.Usize × Std.Usize))
  (products : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Coin)
    circuit.Coin)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let i := alloc.vec.Vec.len stage
    let i1 ← i * c
    let s := alloc.vec.Vec.deref stage
    let (a, index_mut_back) ← Array.index_mut_usize self.sets c
    let a1 ← circuit.join_products program1 products i1 s a
    let a2 := index_mut_back a1
    ok (cont (iter1, { self with sets := a2 }))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]: loop 4:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.joins_loop4
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (program1 : program.Program) (stage : alloc.vec.Vec (Std.Usize × Std.Usize))
  (products : program.Wires) :
  Result circuit.Coin
  := do
  loop
    (fun (iter1, self1) => circuit.Coin.joins_loop4.body program1 stage
      products iter1 self1)
    (iter, self)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::joins]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.joins
  (self : circuit.Coin) (program1 : program.Program) (level : Std.Usize) :
  Result (circuit.Coin × program.Program)
  := do
  let stage ← circuit.stage level
  if level = 1#usize
  then
    let self1 ←
      circuit.Coin.joins_loop0 { start := 0#usize, «end» := dist.CANDIDATES }
        self program1
    let (self2, xs, ys) ←
      circuit.Coin.joins_loop1 { start := 0#usize, «end» := dist.CANDIDATES }
        self1 stage (alloc.vec.Vec.new program.Wire) (alloc.vec.Vec.new
        program.Wire)
    let s := alloc.vec.Vec.deref xs
    let (xs1, program2) ← program.Program.list program1 s
    let s1 := alloc.vec.Vec.deref ys
    let (ys1, program3) ← program.Program.list program2 s1
    let (products, program4) ← program.Program.times program3 xs1 ys1
    let self3 ←
      circuit.Coin.joins_loop2 { start := 0#usize, «end» := dist.CANDIDATES }
        self2 program4 stage products
    ok (self3, program4)
  else
    let (self1, xs, ys) ←
      circuit.Coin.joins_loop3 { start := 0#usize, «end» := dist.CANDIDATES }
        self stage (alloc.vec.Vec.new program.Wire) (alloc.vec.Vec.new
        program.Wire)
    let s := alloc.vec.Vec.deref xs
    let (xs1, program2) ← program.Program.list program1 s
    let s1 := alloc.vec.Vec.deref ys
    let (ys1, program3) ← program.Program.list program2 s1
    let (products, program4) ← program.Program.times program3 xs1 ys1
    let self2 ←
      circuit.Coin.joins_loop4 { start := 0#usize, «end» := dist.CANDIDATES }
        self1 program4 stage products
    ok (self2, program4)

/-- [moulin_majority_full::circuit::ROWS]
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.circuit.ROWS : Std.Usize := 13#usize

/-- [moulin_majority_full::circuit::form]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.form
  (program1 : program.Program) (wires : Array program.Wire 4#usize)
  («by» : Array Std.I64 4#usize) :
  Result (program.Wire × program.Program)
  := do
  let w ← Array.index_usize wires 0#usize
  let i ← Array.index_usize «by» 0#usize
  let f ← field.Fp.from_i64 i
  let w1 ← Array.index_usize wires 1#usize
  let i1 ← Array.index_usize «by» 1#usize
  let f1 ← field.Fp.from_i64 i1
  let w2 ← Array.index_usize wires 2#usize
  let i2 ← Array.index_usize «by» 2#usize
  let f2 ← field.Fp.from_i64 i2
  let w3 ← Array.index_usize wires 3#usize
  let i3 ← Array.index_usize «by» 3#usize
  let f3 ← field.Fp.from_i64 i3
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ (w, f), (w1, f1), (w2, f2), (w3, f3) ]))
  program.Program.sum program1 s

/-- [moulin_majority_full::circuit::below]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.below (x : Std.U64) : Result (Array Std.I64 4#usize) := do
  match x with
  | 3#uscalar => ok (Array.make 4#usize [ 1#i64, 0#i64, 0#i64, (-1)#i64 ])
  | 2#uscalar => ok (Array.make 4#usize [ 1#i64, (-1)#i64, 0#i64, 0#i64 ])
  | 1#uscalar => ok (Array.make 4#usize [ 1#i64, (-1)#i64, (-1)#i64, 1#i64 ])
  | _ => ok (Array.repeat 4#usize 0#i64)

/-- [moulin_majority_full::circuit::digit]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.digit (x : Std.U64) : Result (Array Std.I64 4#usize) := do
  match x with
  | 3#uscalar => ok (Array.make 4#usize [ 0#i64, 0#i64, 0#i64, 1#i64 ])
  | 2#uscalar => ok (Array.make 4#usize [ 0#i64, 1#i64, 0#i64, (-1)#i64 ])
  | 1#uscalar => ok (Array.make 4#usize [ 0#i64, 0#i64, 1#i64, (-1)#i64 ])
  | _ => ok (Array.make 4#usize [ 1#i64, (-1)#i64, (-1)#i64, 1#i64 ])

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::push]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Comparisons.push_loop.body
  (bits : program.Wires) (pairs : program.Wires) (k : Std.U64) (g : Std.Usize)
  (one : program.Wire) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program)
  (list : alloc.vec.Vec (program.Wire × program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (program.Wire × program.Wire))) (program.Program ×
    (alloc.vec.Vec (program.Wire × program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, list))
  | some n =>
    let i ← g - 1#usize
    let i1 ← i - n
    let i2 ← 2#usize * i1
    let i3 ← i2 + 1#usize
    let w ← program.Program.at program1 bits i3
    let i4 ← 2#usize * i1
    let w1 ← program.Program.at program1 bits i4
    let w2 ← program.Program.at program1 pairs i1
    let i5 ← 2#usize * i1
    let i6 ← k >>> i5
    let d ← lift (i6 &&& 3#u64)
    let a ← circuit.below d
    let (lt, program2) ←
      circuit.form program1 (Array.make 4#usize [ one, w, w1, w2 ]) a
    let a1 ← circuit.digit d
    let (eq, program3) ←
      circuit.form program2 (Array.make 4#usize [ one, w, w1, w2 ]) a1
    let list1 ← alloc.vec.Vec.push list (lt, eq)
    ok (cont (iter1, program3, list1))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::push]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Comparisons.push_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (bits : program.Wires) (pairs : program.Wires) (k : Std.U64) (g : Std.Usize)
  (one : program.Wire) (list : alloc.vec.Vec (program.Wire × program.Wire)) :
  Result (program.Program × (alloc.vec.Vec (program.Wire × program.Wire)))
  := do
  loop
    (fun (iter1, program2, list1) => circuit.Comparisons.push_loop.body bits
      pairs k g one iter1 program2 list1)
    (iter, program1, list)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::push]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Comparisons.push
  (self : circuit.Comparisons) (program1 : program.Program)
  (bits : program.Wires) (pairs : program.Wires) (k : Std.U64) :
  Result (Std.Usize × circuit.Comparisons × program.Program)
  := do
  let g ← program.Wires.impl.len pairs
  let i ← program.Wires.impl.len bits
  let i1 ← 2#usize * g
  massert (i = i1)
  massert (g < 32#usize)
  let i2 ← 2#usize * g
  let i3 ← 1#u64 <<< i2
  massert (k < i3)
  let one ← program.Program.one program1
  let list := alloc.vec.Vec.with_capacity (program.Wire × program.Wire) g
  let (program2, list1) ←
    circuit.Comparisons.push_loop { start := 0#usize, «end» := g } program1
      bits pairs k g one list
  let v ← alloc.vec.Vec.push self.lists list1
  let i4 := alloc.vec.Vec.len v
  let i5 ← i4 - 1#usize
  ok (i5, { lists := v }, program2)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::compare]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.compare_loop0.body
  (rows : Array (Std.Usize × Std.U64 × Std.U32) 13#usize)
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (program1 : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Coin ×
    program.Program) (circuit.Coin × program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some row =>
    let (i, _, _) ← Array.index_usize rows row
    let (_, th, _) ← Array.index_usize rows row
    let w ← Array.index_usize self.numbers i
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.pairs i
    let (_, c, program2) ←
      circuit.Comparisons.push self.comparisons program1 w w1 th
    ok (cont (iter1, { self with comparisons := c }, program2))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::compare]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.compare_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (program1 : program.Program)
  (rows : Array (Std.Usize × Std.U64 × Std.U32) 13#usize) :
  Result (circuit.Coin × program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => circuit.Coin.compare_loop0.body rows iter1
      self1 program2)
    (iter, self, program1)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::compare]: loop body 1:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.compare_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (program1 : program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Coin ×
    program.Program) (circuit.Coin × program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some c =>
    let w ← Array.index_usize self.candidates c
    let i ← dist.NUMBERS + c
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
        self.pairs i
    let i1 ← field.P
    let (_, c1, program2) ←
      circuit.Comparisons.push self.comparisons program1 w w1 i1
    ok (cont (iter1, { self with comparisons := c1 }, program2))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::compare]: loop 1:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.compare_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (program1 : program.Program) :
  Result (circuit.Coin × program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => circuit.Coin.compare_loop1.body iter1
      self1 program2)
    (iter, self, program1)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::compare]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.compare
  (self : circuit.Coin) (program1 : program.Program) :
  Result (circuit.Coin × program.Program)
  := do
  let (self1, program2) ←
    circuit.Coin.compare_loop0 { start := 0#usize, «end» := circuit.ROWS } self
      program1 dist.THRESHOLDS
  circuit.Coin.compare_loop1 { start := 0#usize, «end» := dist.CANDIDATES }
    self1 program2

/-- [moulin_majority_full::circuit::joined]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.joined_loop.body
  (list : Slice (program.Wire × program.Wire)) (products : program.Wires)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program) (next : Std.Usize)
  (out : alloc.vec.Vec (program.Wire × program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    Std.Usize × (alloc.vec.Vec (program.Wire × program.Wire))) (program.Program
    × Std.Usize × (alloc.vec.Vec (program.Wire × program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, next, out))
  | some j =>
    let eq_lt ← program.Program.at program1 products next
    let next1 ← next + 1#usize
    let i ← 2#usize * j
    let i1 ← i + 2#usize
    let (next2, eq_eq) ←
      if i1 != n
      then
        do
        let eq_eq1 ← program.Program.at program1 products next1
        let next3 ← next1 + 1#usize
        ok (next3, eq_eq1)
      else ok (next1, circuit.MISSING)
    let i2 ← 2#usize * j
    let (w, _) ← Slice.index_usize list i2
    let s ←
      lift (Array.to_slice
        (Array.make 2#usize [ (w, field.Fp.ONE), (eq_lt, field.Fp.ONE) ]))
    let (w1, program2) ← program.Program.sum program1 s
    let out1 ← alloc.vec.Vec.push out (w1, eq_eq)
    ok (cont (iter1, program2, next2, out1))

/-- [moulin_majority_full::circuit::joined]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.joined_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (list : Slice (program.Wire × program.Wire)) (products : program.Wires)
  (n : Std.Usize) (next : Std.Usize)
  (out : alloc.vec.Vec (program.Wire × program.Wire)) :
  Result (program.Program × Std.Usize × (alloc.vec.Vec (program.Wire ×
    program.Wire)))
  := do
  loop
    (fun (iter1, program2, next1, out1) => circuit.joined_loop.body list
      products n iter1 program2 next1 out1)
    (iter, program1, next, out)

/-- [moulin_majority_full::circuit::joined]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.joined
  (program1 : program.Program) (list : Slice (program.Wire × program.Wire))
  (products : program.Wires) (first : Std.Usize) :
  Result (((alloc.vec.Vec (program.Wire × program.Wire)) × Std.Usize) ×
    program.Program)
  := do
  let n := Slice.len list
  let i ← n / 2#usize
  let i1 ← n - i
  let out := alloc.vec.Vec.with_capacity (program.Wire × program.Wire) i1
  let i2 ← n / 2#usize
  let (program2, next, out1) ←
    circuit.joined_loop { start := 0#usize, «end» := i2 } program1 list
      products n first out
  let i3 ← n % 2#usize
  if i3 = 1#usize
  then
    let i4 ← n - 1#usize
    let p ← Slice.index_usize list i4
    let out2 ← alloc.vec.Vec.push out1 p
    ok ((out2, next), program2)
  else ok ((out1, next), program2)

/-- [moulin_majority_full::circuit::factors]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.factors_loop.body
  (list : Slice (program.Wire × program.Wire)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire)) ((alloc.vec.Vec program.Wire)
    × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some j =>
    let i ← 2#usize * j
    let p ← Slice.index_usize list i
    let i1 ← 2#usize * j
    let i2 ← i1 + 1#usize
    let p1 ← Slice.index_usize list i2
    let (_, eq) := p
    let (lt, eq2) := p1
    let w ← circuit.made eq
    let xs1 ← alloc.vec.Vec.push xs w
    let ys1 ← alloc.vec.Vec.push ys lt
    let i3 ← 2#usize * j
    let i4 ← i3 + 2#usize
    if i4 != n
    then
      let xs2 ← alloc.vec.Vec.push xs1 eq
      let w1 ← circuit.made eq2
      let ys2 ← alloc.vec.Vec.push ys1 w1
      ok (cont (iter1, xs2, ys2))
    else ok (cont (iter1, xs1, ys1))

/-- [moulin_majority_full::circuit::factors]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.factors_loop
  (iter : core.ops.range.Range Std.Usize)
  (list : Slice (program.Wire × program.Wire))
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire)
  (n : Std.Usize) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, xs1, ys1) => circuit.factors_loop.body list n iter1 xs1 ys1)
    (iter, xs, ys)

/-- [moulin_majority_full::circuit::factors]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.factors
  (list : Slice (program.Wire × program.Wire))
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  let n := Slice.len list
  let i ← n / 2#usize
  circuit.factors_loop { start := 0#usize, «end» := i } list xs ys n

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::level]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Comparisons.level_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire)))
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec program.Wire)
  (ys : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec program.Wire)) ((alloc.vec.Vec program.Wire)
    × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some c =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (program.Wire × program.Wire))) v c
    let s := alloc.vec.Vec.deref v1
    let (xs1, ys1) ← circuit.factors s xs ys
    ok (cont (iter1, xs1, ys1))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::level]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Comparisons.level_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire)))
  (xs : alloc.vec.Vec program.Wire) (ys : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec program.Wire) × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, xs1, ys1) => circuit.Comparisons.level_loop0.body v iter1 xs1
      ys1)
    (iter, xs, ys)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::level]: loop body 1:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Comparisons.level_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire)))
  (products : program.Wires) (iter : core.ops.range.Range Std.Usize)
  (program1 : program.Program)
  (lists : alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire)))
  (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    (alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire))) × Std.Usize)
    (program.Program × (alloc.vec.Vec (alloc.vec.Vec (program.Wire ×
    program.Wire)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, lists))
  | some c =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (program.Wire × program.Wire))) v c
    let s := alloc.vec.Vec.deref v1
    let ((list, after), program2) ← circuit.joined program1 s products next
    let lists1 ← alloc.vec.Vec.push lists list
    ok (cont (iter1, program2, lists1, after))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::level]: loop 1:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Comparisons.level_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire)))
  (program1 : program.Program) (products : program.Wires)
  (lists : alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire)))
  (next : Std.Usize) :
  Result (program.Program × (alloc.vec.Vec (alloc.vec.Vec (program.Wire ×
    program.Wire))))
  := do
  loop
    (fun (iter1, program2, lists1, next1) =>
      circuit.Comparisons.level_loop1.body v products iter1 program2 lists1
      next1)
    (iter, program1, lists, next)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::level]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Comparisons.level
  (self : circuit.Comparisons) (program1 : program.Program) :
  Result (circuit.Comparisons × program.Program)
  := do
  let i := alloc.vec.Vec.len self.lists
  let (xs, ys) ←
    circuit.Comparisons.level_loop0 { start := 0#usize, «end» := i } 
      self.lists (alloc.vec.Vec.new program.Wire) (alloc.vec.Vec.new
      program.Wire)
  let b ← alloc.vec.Vec.is_empty Global xs
  if b
  then ok (self, program1)
  else
    let s := alloc.vec.Vec.deref xs
    let (xs1, program2) ← program.Program.list program1 s
    let s1 := alloc.vec.Vec.deref ys
    let (ys1, program3) ← program.Program.list program2 s1
    let (products, program4) ← program.Program.times program3 xs1 ys1
    let i1 := alloc.vec.Vec.len self.lists
    let lists :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec (program.Wire × program.Wire))
        i1
    let i2 := alloc.vec.Vec.len self.lists
    let (program5, lists1) ←
      circuit.Comparisons.level_loop1 { start := 0#usize, «end» := i2 }
        self.lists program4 products lists 0#usize
    ok ({ lists := lists1 }, program5)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::level]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.level
  (self : circuit.Coin) (program1 : program.Program) (r : Std.Usize) :
  Result (circuit.Coin × program.Program)
  := do
  let (self1, program2) ←
    if r = 1#usize
    then circuit.Coin.compare self program1
    else ok (self, program1)
  let (c, program3) ← circuit.Comparisons.level self1.comparisons program2
  ok ({ self1 with comparisons := c }, program3)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::hot]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.hot_loop.body
  (self : circuit.Coin) (candidate : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sets : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sets)
  | some set =>
    let a ← Array.index_usize self.sets candidate
    let w ← Array.index_usize a set
    let w1 ← circuit.made w
    let sets1 ← alloc.vec.Vec.push sets w1
    ok (cont (iter1, sets1))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::hot]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.hot_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (candidate : Std.Usize) (sets : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, sets1) => circuit.Coin.hot_loop.body self candidate iter1
      sets1)
    (iter, sets)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::hot]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.hot
  (self : circuit.Coin) (program1 : program.Program) (candidate : Std.Usize) :
  Result (program.Wires × program.Program)
  := do
  let i ← circuit.hot.SETS
  let sets := alloc.vec.Vec.with_capacity program.Wire i
  let w ← program.Program.one program1
  let sets1 ← alloc.vec.Vec.push sets w
  let i1 ← circuit.hot.SETS
  let sets2 ←
    circuit.Coin.hot_loop { start := 1#usize, «end» := i1 } self candidate
      sets1
  let s := alloc.vec.Vec.deref sets2
  let (sets3, program2) ← program.Program.list program1 s
  let (w1, program3) ←
    program.Program.map program2 sets3 program.Mapping.OneHot
  let w2 ← program.Wires.slice w1 { start := 0#usize, «end» := dist.CELLS }
  ok (w2, program3)

/-- [moulin_majority_full::circuit::power]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.power (e : Std.Usize) : Result field.Fp := do
  let i ← 1#i64 <<< e
  field.Fp.from_i64 i

/-- [moulin_majority_full::circuit::add_bits]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.add_bits_loop.body
  (program1 : program.Program) (bits : program.Wires) (period : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (terms : alloc.vec.Vec program.Term)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Term)) (alloc.vec.Vec program.Term))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some j =>
    let w ← program.Program.at program1 bits j
    let i ← j % period
    let f ← circuit.power i
    let terms1 ← alloc.vec.Vec.push terms (w, f)
    ok (cont (iter1, terms1))

/-- [moulin_majority_full::circuit::add_bits]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.add_bits_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (bits : program.Wires) (period : Std.Usize)
  (terms : alloc.vec.Vec program.Term) :
  Result (alloc.vec.Vec program.Term)
  := do
  loop
    (fun (iter1, terms1) => circuit.add_bits_loop.body program1 bits period
      iter1 terms1)
    (iter, terms)

/-- [moulin_majority_full::circuit::add_bits]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[reducible]
def _root_.moulin_majority_full.circuit.add_bits
  (program1 : program.Program) (bits : program.Wires) (count : Std.Usize)
  (period : Std.Usize) (terms : alloc.vec.Vec program.Term) :
  Result (alloc.vec.Vec program.Term)
  := do
  circuit.add_bits_loop { start := 0#usize, «end» := count } program1 bits
    period terms

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::result]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Comparisons.result
  (self : circuit.Comparisons) (comparison : Std.Usize) :
  Result program.Wire
  := do
  let list ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (program.Wire × program.Wire))) self.lists comparison
  let i := alloc.vec.Vec.len list
  massert (i = 1#usize)
  let (w, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire ×
      program.Wire)) list 0#usize
  ok w

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::gn_gr]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.gn_gr_loop.body
  (self : circuit.Coin) (rows : Array (Std.Usize × Std.U64 × Std.U32) 13#usize)
  (iter : core.ops.range.Range Std.Usize) (terms : alloc.vec.Vec program.Term)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Term)) (circuit.Coin × (alloc.vec.Vec program.Term)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, terms))
  | some row =>
    let w ← circuit.Comparisons.result self.comparisons row
    let (_, _, i) ← Array.index_usize rows row
    let i1 ← lift (UScalar.cast .Usize i)
    let f ← circuit.power i1
    let terms1 ← alloc.vec.Vec.push terms (w, f)
    ok (cont (iter1, terms1))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::gn_gr]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.gn_gr_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (rows : Array (Std.Usize × Std.U64 × Std.U32) 13#usize)
  (terms : alloc.vec.Vec program.Term) :
  Result (circuit.Coin × (alloc.vec.Vec program.Term))
  := do
  loop
    (fun (iter1, terms1) => circuit.Coin.gn_gr_loop.body self rows iter1
      terms1)
    (iter, terms)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::gn_gr]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.gn_gr
  (self : circuit.Coin) (program1 : program.Program) (candidate : Std.Usize) :
  Result (program.Wire × program.Program)
  := do
  let i ← circuit.ROWS + dist.NOISE_BITS
  let i1 ← i + dist.CANDIDATE_BITS
  let terms := alloc.vec.Vec.with_capacity program.Term i1
  let (self1, terms1) ←
    circuit.Coin.gn_gr_loop { start := 0#usize, «end» := circuit.ROWS } self
      dist.THRESHOLDS terms
  let terms2 ←
    circuit.add_bits program1 self1.noise dist.NOISE_BITS dist.NOISE_PERIOD
      terms1
  let w ← Array.index_usize self1.candidates candidate
  let terms3 ←
    circuit.add_bits program1 w dist.CANDIDATE_BITS dist.CANDIDATE_BITS terms2
  let s := alloc.vec.Vec.deref terms3
  program.Program.sum program1 s

/-- [moulin_majority_full::circuit::first_one]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.first_one_loop.body
  (values : Slice field.Fp) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let f ← Slice.index_usize values i
    let b ← field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ONE
    if b
    then ok (done o)
    else ok (cont iter1)

/-- [moulin_majority_full::circuit::first_one]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.first_one_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice field.Fp) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => circuit.first_one_loop.body values iter1)
    iter

/-- [moulin_majority_full::circuit::first_one]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.first_one
  (values : Slice field.Fp) : Result (Option Std.Usize) := do
  let i := Slice.len values
  circuit.first_one_loop { start := 0#usize, «end» := i } values

/-- [moulin_majority_full::circuit::are_bits]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.are_bits_loop.body
  (values : Slice field.Fp) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let f ← Slice.index_usize values i
    let b ←
      core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp f
        field.Fp.ZERO
    if b
    then
      let f1 ← Slice.index_usize values i
      let b1 ←
        core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp
          f1 field.Fp.ONE
      if b1
      then ok (done false)
      else ok (cont iter1)
    else ok (cont iter1)

/-- [moulin_majority_full::circuit::are_bits]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.are_bits_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice field.Fp) :
  Result Bool
  := do
  loop
    (fun iter1 => circuit.are_bits_loop.body values iter1)
    iter

/-- [moulin_majority_full::circuit::are_bits]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.are_bits (values : Slice field.Fp) : Result Bool := do
  let i := Slice.len values
  circuit.are_bits_loop { start := 0#usize, «end» := i } values

/-- [moulin_majority_full::circuit::check_bits]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.check_bits
  (holds1 : Bool) : Result (core.result.Result Unit End) := do
  check Test.SquareOrBit holds1

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::good_in]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.good_in
  (revealed : Slice field.Fp) :
  Result (core.result.Result (Option Std.Usize) End)
  := do
  let b ← circuit.are_bits revealed
  let r ← circuit.check_bits b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← circuit.first_one revealed
    ok (core.result.Result.Ok o)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Option Std.Usize) (core.convert.FromSame End) residual

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::good]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.good
  (self : circuit.Coin) (program1 : program.Program) :
  Result (core.result.Result (Option Std.Usize) End)
  := do
  massert (self.bounds != core.num.Usize.MAX)
  let i ← self.bounds + dist.CANDIDATES
  let revealed ←
    program.Program.revealed program1 { start := self.bounds, «end» := i }
  circuit.Coin.good_in revealed

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::bounds]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Coin.impl.bounds_loop.body
  (self : circuit.Coin) (iter : core.ops.range.Range Std.Usize)
  (results : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (circuit.Coin × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, results))
  | some c =>
    let i ← circuit.ROWS + c
    let w ← circuit.Comparisons.result self.comparisons i
    let results1 ← alloc.vec.Vec.push results w
    ok (cont (iter1, results1))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::bounds]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Coin.impl.bounds_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Coin)
  (results : alloc.vec.Vec program.Wire) :
  Result (circuit.Coin × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, results1) => circuit.Coin.impl.bounds_loop.body self iter1
      results1)
    (iter, results)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::bounds]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.impl.bounds
  (self : circuit.Coin) (program1 : program.Program) :
  Result (circuit.Coin × program.Program)
  := do
  let results := alloc.vec.Vec.with_capacity program.Wire dist.CANDIDATES
  let (self1, results1) ←
    circuit.Coin.impl.bounds_loop
      { start := 0#usize, «end» := dist.CANDIDATES } self results
  let s := alloc.vec.Vec.deref results1
  let (results2, program2) ← program.Program.list program1 s
  let (r, program3) ← program.Program.reveal program2 results2
  ok ({ self1 with bounds := r.start }, program3)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Block}::nonces]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Block.nonces
  (self : circuit.Block) (program1 : program.Program) (masks : program.Wires) :
  Result (((core.ops.range.Range Std.Usize) × program.Wires) × program.Program)
  := do
  let b ← program.Wires.is_empty self.product
  massert (¬ b)
  let w ← Array.index_usize self.sums 0#usize
  let (ly, program2) ←
    program.Program.combine program1 w field.Fp.ONE self.product field.Fp.ONE
  let (mixed, program3) ← program.Program.map program2 ly program.Mapping.Mixer
  let (revealed, program4) ←
    program.Program.reveal_less program3
      (Array.make 2#usize [ self.sg, mixed ]) none masks
  let (nx, program5) ← program.Program.unmasked program4 masks revealed
  ok ((revealed, nx), program5)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Coin}::revealed_at]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Coin.revealed_at (self : circuit.Coin) : Result Std.Usize := do
  ok self.bounds

/-- [moulin_majority_full::circuit::pairs]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.pairs
  (program1 : program.Program) (bits : program.Wires) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len bits
  let w ← program.Wires.slice bits { start := 1#usize, «end» := i }
  let w1 ← program.Wires.every w 2#usize
  let w2 ← program.Wires.every bits 2#usize
  program.Program.times program1 w1 w2

/-- [moulin_majority_full::circuit::halvings]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.halvings_loop.body
  (left : Std.Usize) (count : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if left > 1#usize
  then
    let i ← left / 2#usize
    let left1 ← left - i
    let count1 ← count + 1#usize
    ok (cont (left1, count1))
  else ok (done count)

/-- [moulin_majority_full::circuit::halvings]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.halvings_loop
  (left : Std.Usize) (count : Std.Usize) : Result Std.Usize := do
  loop
    (fun (left1, count1) => circuit.halvings_loop.body left1 count1)
    (left, count)

/-- [moulin_majority_full::circuit::halvings]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[reducible]
def _root_.moulin_majority_full.circuit.halvings (segments : Std.Usize) : Result Std.Usize := do
  circuit.halvings_loop segments 0#usize

/-- Trait implementation: [moulin_majority_full::circuit::{impl core::default::Default for moulin_majority_full::circuit::Comparisons}]
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[reducible]
def _root_.moulin_majority_full.circuit.Comparisons.Insts.CoreDefaultDefault : core.default.Default
  circuit.Comparisons := {
  default := circuit.Comparisons.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::levels]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.Comparisons.levels_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire)))
  (iter : core.ops.range.Range Std.Usize) (most : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done most)
  | some c =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (program.Wire × program.Wire))) v c
    let i := alloc.vec.Vec.len v1
    let levels ← circuit.halvings i
    if levels > most
    then ok (cont (iter1, levels))
    else ok (cont (iter1, most))

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::levels]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.Comparisons.levels_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (program.Wire × program.Wire)))
  (most : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, most1) => circuit.Comparisons.levels_loop.body v iter1 most1)
    (iter, most)

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::levels]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Comparisons.levels
  (self : circuit.Comparisons) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.lists
  circuit.Comparisons.levels_loop { start := 0#usize, «end» := i } self.lists
    0#usize

/-- [moulin_majority_full::circuit::{moulin_majority_full::circuit::Comparisons}::segments]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.Comparisons.segments
  (self : circuit.Comparisons) (comparison : Std.Usize) :
  Result (Slice (program.Wire × program.Wire))
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (program.Wire × program.Wire))) self.lists comparison
  ok (alloc.vec.Vec.deref v)

/-- [moulin_majority_full::circuit::_]
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.circuit._ : Result Unit := do
  let s ← lift (Array.to_slice dist.THRESHOLDS)
  let i := Slice.len s
  massert (circuit.ROWS = i)

/-- [moulin_majority_full::circuit::OVER_ROOT]
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.circuit.OVER_ROOT : Result Std.U64 := do
  let i ← field.P
  let i1 ← i - 1#u64
  i1 - 3661460056747#u64

/-- [moulin_majority_full::circuit::OVER_GAP]
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.circuit.OVER_GAP : Result field.Fp := field.Fp.from_i64 573881758233#i64

/-- [moulin_majority_full::circuit::over_roots]: loop body 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.circuit.over_roots_loop.body
  (cubes : Slice field.Fp) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (once : alloc.vec.Vec field.Fp)
  (twice : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp) × (alloc.vec.Vec field.Fp)) ((alloc.vec.Vec field.Fp) ×
    (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (once, twice))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← i1 + first
    let f ← Slice.index_usize cubes i2
    let i3 ← circuit.OVER_ROOT
    let «over» ← field.Fp.pow f i3
    let once1 ← alloc.vec.Vec.push once «over»
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul «over» «over»
    let twice1 ← alloc.vec.Vec.push twice f1
    ok (cont (iter1, once1, twice1))

/-- [moulin_majority_full::circuit::over_roots]: loop 0:
    Source: 'moulin/majority-full/src/circuit.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.circuit.over_roots_loop
  (iter : core.ops.range.Range Std.Usize) (cubes : Slice field.Fp)
  (first : Std.Usize) (once : alloc.vec.Vec field.Fp)
  (twice : alloc.vec.Vec field.Fp) :
  Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, once1, twice1) => circuit.over_roots_loop.body cubes first
      iter1 once1 twice1)
    (iter, once, twice)

/-- [moulin_majority_full::circuit::over_roots]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.over_roots
  (cubes : Slice field.Fp) (first : Std.Usize) :
  Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len cubes
  let i1 ← i / 2#usize
  let once := alloc.vec.Vec.with_capacity field.Fp i1
  let i2 := Slice.len cubes
  let i3 ← i2 / 2#usize
  let twice := alloc.vec.Vec.with_capacity field.Fp i3
  let i4 := Slice.len cubes
  let i5 ← i4 / 2#usize
  circuit.over_roots_loop { start := 0#usize, «end» := i5 } cubes first once
    twice

/-- [moulin_majority_full::circuit::key_of]:
    Source: 'moulin/majority-full/src/circuit.rs' -/
def _root_.moulin_majority_full.circuit.key_of
  (program1 : program.Program) (a : program.Wires) (squares : program.Wires)
  (cubes : Slice field.Fp) :
  Result (program.Wires × program.Program)
  := do
  let i ← program.Wires.impl.len a
  massert (i = params.KEY_TRITS)
  let i1 := Slice.len cubes
  massert (i1 = params.KEY_TRITS)
  let p ← circuit.over_roots cubes 0#usize
  let p1 ← circuit.over_roots cubes 1#usize
  let (high, high2) := p
  let (low, low2) := p1
  let s := alloc.vec.Vec.deref high
  let (high1, program2) ← program.Program.keep program1 s
  let s1 := alloc.vec.Vec.deref high2
  let (high21, program3) ← program.Program.keep program2 s1
  let s2 := alloc.vec.Vec.deref low
  let (low1, program4) ← program.Program.keep program3 s2
  let s3 := alloc.vec.Vec.deref low2
  let (low21, program5) ← program.Program.keep program4 s3
  let f ← field.Fp.from_i64 3#i64
  let f1 ← circuit.OVER_GAP
  let thrice ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
  let w ← program.Wires.every a 2#usize
  let b ← program.By.kept thrice high1
  let w1 ← program.Wires.every squares 2#usize
  let f2 ← field.Fp.Insts.CoreOpsArithNegFp.neg thrice
  let b1 ← program.By.kept f2 high21
  let w2 ←
    program.Wires.slice a { start := 1#usize, «end» := params.KEY_TRITS }
  let w3 ← program.Wires.every w2 2#usize
  let f3 ← circuit.OVER_GAP
  let b2 ← program.By.kept f3 low1
  let w4 ←
    program.Wires.slice squares { start := 1#usize, «end» := params.KEY_TRITS }
  let w5 ← program.Wires.every w4 2#usize
  let f4 ← circuit.OVER_GAP
  let f5 ← field.Fp.Insts.CoreOpsArithNegFp.neg f4
  let b3 ← program.By.kept f5 low21
  let s4 ←
    lift (Array.to_slice
      (Array.make 4#usize [ (w, b), (w1, b1), (w3, b2), (w5, b3) ]))
  program.Program.lanes program5 s4

end moulin_majority_full
