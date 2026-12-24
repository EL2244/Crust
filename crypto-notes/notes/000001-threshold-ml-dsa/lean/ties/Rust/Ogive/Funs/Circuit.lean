-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Std.Extra.CountOnesSize
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::circuit::BITS]
    Source: 'ogive/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.ogive.circuit.BITS : Std.Usize := 80#usize

/-- [ogive::circuit::EIGHT]
    Source: 'ogive/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.ogive.circuit.EIGHT : Array Std.U128 8#usize :=
  Array.make 8#usize [
    1605375281495890927484200#u128, 1472135623992569204664430#u128,
    1349954319346817574090683#u128, 1237913568982641647962836#u128,
    1135171747895007082957824#u128, 1040957082551435234468101#u128,
    954561853502204833737868#u128, 875337079150466892283462#u128
    ]

/-- [ogive::circuit::SIXTEEN]
    Source: 'ogive/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.ogive.circuit.SIXTEEN : Array Std.U128 16#usize :=
  Array.make 16#usize [
    1640143636174343114886238#u128, 1570606926817438740082162#u128,
    1504018345808283907472028#u128, 1440252902176854501856833#u128,
    1379190904160197733445153#u128, 1320717734533437414736214#u128,
    1264723635466007542412598#u128, 1211103502499275753513074#u128,
    1159756687258839649746844#u128, 1110586808531174516168805#u128,
    1063501571350011376010636#u128, 1018412593752859092925567#u128,
    975235240882481576467145#u128, 933888466121928091008590#u128,
    894294658964917091484512#u128, 856379499336016693082411#u128
    ]

/-- [ogive::circuit::alias]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.alias_loop0.body
  (n : alloc.vec.Vec Std.U128) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) n i
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [ogive::circuit::alias]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.alias_loop0
  (iter : core.ops.range.Range Std.Usize) (n : alloc.vec.Vec Std.U128)
  (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => circuit.alias_loop0.body n iter1 sum1)
    (iter, sum)

/-- [ogive::circuit::alias]: loop body 1:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.alias_loop1.body
  (n : alloc.vec.Vec Std.U128) (one : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (other : alloc.vec.Vec Std.U128)
  (small : alloc.vec.Vec Std.Usize) (large : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
    ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (other, small, large))
  | some i =>
    let i1 ← lift (UScalar.cast .U128 i)
    let other1 ← alloc.vec.Vec.push other i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) n i
    if i2 < one
    then
      let small1 ← alloc.vec.Vec.push small i
      ok (cont (iter1, other1, small1, large))
    else
      let large1 ← alloc.vec.Vec.push large i
      ok (cont (iter1, other1, small, large1))

/-- [ogive::circuit::alias]: loop 1:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.alias_loop1
  (iter : core.ops.range.Range Std.Usize) (n : alloc.vec.Vec Std.U128)
  (one : Std.U128) (other : alloc.vec.Vec Std.U128)
  (small : alloc.vec.Vec Std.Usize) (large : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, other1, small1, large1) => circuit.alias_loop1.body n one
      iter1 other1 small1 large1)
    (iter, other, small, large)

/-- [ogive::circuit::alias]: loop body 2:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.alias_loop2.body
  (one : Std.U128) (n : alloc.vec.Vec Std.U128) (thr : alloc.vec.Vec Std.U128)
  (other : alloc.vec.Vec Std.U128) (small : alloc.vec.Vec Std.Usize)
  (large : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.U128) ×
    (alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.Usize)) ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.U128)))
  := do
  let b ← alloc.vec.Vec.is_empty Global small
  if b
  then ok (done (thr, other))
  else
    let i := alloc.vec.Vec.len small
    let i1 ← i - 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        small i1
    let i2 := alloc.vec.Vec.len large
    let i3 ← i2 - 1#usize
    let big ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        large i3
    let i4 := alloc.vec.Vec.len small
    let i5 ← i4 - 1#usize
    let small1 ← alloc.vec.Vec.truncate Global small i5
    let i6 := alloc.vec.Vec.len large
    let i7 ← i6 - 1#usize
    let large1 ← alloc.vec.Vec.truncate Global large i7
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) n s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        thr s
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        other s
    let i9 ← lift (UScalar.cast .U128 big)
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) n s
    let i11 ← one - i10
    let (i12, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        n big
    let i13 ← i12 - i11
    let n1 := index_mut_back2 i13
    let i14 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) n1
        big
    if i14 < one
    then
      let small2 ← alloc.vec.Vec.push small1 big
      let other1 := index_mut_back1 i9
      let thr1 := index_mut_back i8
      ok (cont (n1, thr1, other1, small2, large1))
    else
      let large2 ← alloc.vec.Vec.push large1 big
      let other1 := index_mut_back1 i9
      let thr1 := index_mut_back i8
      ok (cont (n1, thr1, other1, small1, large2))

/-- [ogive::circuit::alias]: loop 2:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.alias_loop2
  (n : alloc.vec.Vec Std.U128) (one : Std.U128) (thr : alloc.vec.Vec Std.U128)
  (other : alloc.vec.Vec Std.U128) (small : alloc.vec.Vec Std.Usize)
  (large : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.U128))
  := do
  loop
    (fun (n1, thr1, other1, small1, large1) => circuit.alias_loop2.body one n1
      thr1 other1 small1 large1)
    (n, thr, other, small, large)

/-- [ogive::circuit::alias]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.alias
  (g : Std.U32) :
  Result ((alloc.vec.Vec Std.U128) × (alloc.vec.Vec Std.U128))
  := do
  let n ←
    if g = 3#u32
    then
      do
      let s ← lift (Array.to_slice circuit.EIGHT)
      alloc.slice.Slice.to_vec core.clone.CloneU128 s
    else
      do
      let s ← lift (Array.to_slice circuit.SIXTEEN)
      alloc.slice.Slice.to_vec core.clone.CloneU128 s
  let one ← 1#u128 <<< circuit.BITS
  let i := alloc.vec.Vec.len n
  let sum ← circuit.alias_loop0 { start := 0#usize, «end» := i } n 0#u128
  let i1 ← one <<< g
  let i2 ← i1 - sum
  let (i3, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128) n
      0#usize
  let i4 ← i3 + i2
  let n1 := index_mut_back i4
  let i5 := alloc.vec.Vec.len n1
  let thr ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i5
  let i6 := alloc.vec.Vec.len n1
  let (other, small, large) ←
    circuit.alias_loop1 { start := 0#usize, «end» := i6 } n1 one
      (alloc.vec.Vec.new Std.U128) (alloc.vec.Vec.new Std.Usize)
      (alloc.vec.Vec.new Std.Usize)
  circuit.alias_loop2 n1 one thr other small large

/-- [ogive::circuit::column]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.column_loop.body
  (values : Slice Std.U128) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← i1 >>> b
    let i3 ← lift (UScalar.cast .U8 i2)
    let i4 ← lift (i3 &&& 1#u8)
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [ogive::circuit::column]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.column_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U128)
  (b : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => circuit.column_loop.body values b iter1 out1)
    (iter, out)

/-- [ogive::circuit::column]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.column
  (values : Slice Std.U128) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  circuit.column_loop { start := 0#usize, «end» := i } values b
    (alloc.vec.Vec.new Std.U8)

/-- [ogive::circuit::span]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.span_loop.body
  («from» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if «from» <= i
    then
      let i1 ← lift (core.convert.num.FromU8Bool.from (i < «to»))
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else
      let i1 ← lift (core.convert.num.FromU8Bool.from false)
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))

/-- [ogive::circuit::span]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.span_loop
  (iter : core.ops.range.Range Std.Usize) («from» : Std.Usize)
  («to» : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => circuit.span_loop.body «from» «to» iter1 out1)
    (iter, out)

/-- [ogive::circuit::span]:
    Source: 'ogive/src/circuit.rs' -/
@[reducible]
def _root_.ogive.circuit.span
  (size : Std.Usize) («from» : Std.Usize) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  circuit.span_loop { start := 0#usize, «end» := size } «from» «to»
    (alloc.vec.Vec.new Std.U8)

/-- [ogive::circuit::lowest]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.lowest_loop.body
  (iter : core.ops.range.Range Std.U32) (rest : Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.Usize × Std.Usize)
    Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some _ =>
    let i ← core.num.Usize.wrapping_neg rest
    let i1 ← lift (rest &&& i)
    let out1 ← lift (out ||| i1)
    let i2 ← rest - 1#usize
    let rest1 ← lift (rest &&& i2)
    ok (cont (iter1, rest1, out1))

/-- [ogive::circuit::lowest]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.lowest_loop
  (iter : core.ops.range.Range Std.U32) (rest : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, rest1, out1) => circuit.lowest_loop.body iter1 rest1 out1)
    (iter, rest, out)

/-- [ogive::circuit::lowest]:
    Source: 'ogive/src/circuit.rs' -/
@[reducible]
def _root_.ogive.circuit.lowest (m : Std.Usize) (count : Std.U32) : Result Std.Usize := do
  circuit.lowest_loop { start := 0#u32, «end» := count } m 0#usize

/-- [ogive::circuit::{ogive::circuit::Program}::push]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.push
  (self : circuit.Program) (op : circuit.Op) (layer : Std.Usize) :
  Result (Std.Usize × circuit.Program)
  := do
  let v ← alloc.vec.Vec.push self.ops op
  let v1 ← alloc.vec.Vec.push self.layer layer
  let i := alloc.vec.Vec.len v
  let i1 ← i - 1#usize
  ok (i1, { self with ops := v, layer := v1 })

/-- [ogive::circuit::{ogive::circuit::Program}::random]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.random
  (self : circuit.Program) : Result (Std.Usize × circuit.Program) := do
  let i ← self.fresh + 1#usize
  let i1 ← i - 1#usize
  circuit.Program.push { self with fresh := i } (circuit.Op.Fresh i1) 0#usize

/-- [ogive::circuit::{ogive::circuit::Program}::randoms]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.randoms_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) × circuit.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some _ =>
    let (i, self1) ← circuit.Program.random self
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, self1, out1))

/-- [ogive::circuit::{ogive::circuit::Program}::randoms]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.randoms_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (out : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  loop
    (fun (iter1, self1, out1) => circuit.Program.randoms_loop.body iter1 self1
      out1)
    (iter, self, out)

/-- [ogive::circuit::{ogive::circuit::Program}::randoms]:
    Source: 'ogive/src/circuit.rs' -/
@[reducible]
def _root_.ogive.circuit.Program.randoms
  (self : circuit.Program) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  circuit.Program.randoms_loop { start := 0#usize, «end» := count } self
    (alloc.vec.Vec.new Std.Usize)

/-- [ogive::circuit::{ogive::circuit::Program}::sum]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.sum_loop.body
  (self : circuit.Program) (x : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (layer : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (circuit.Program × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, layer))
  | some a =>
    let i ← Slice.index_usize x a
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.layer i
    let layer1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize layer i1
    ok (cont (iter1, layer1))

/-- [ogive::circuit::{ogive::circuit::Program}::sum]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.sum_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (x : Slice Std.Usize) (layer : Std.Usize) :
  Result (circuit.Program × Std.Usize)
  := do
  loop
    (fun (iter1, layer1) => circuit.Program.sum_loop.body self x iter1 layer1)
    (iter, layer)

/-- [ogive::circuit::{ogive::circuit::Program}::sum]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.sum
  (self : circuit.Program) (x : Slice Std.Usize) :
  Result (Std.Usize × circuit.Program)
  := do
  let i := Slice.len x
  let (self1, layer) ←
    circuit.Program.sum_loop { start := 0#usize, «end» := i } self x 0#usize
  let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize x
  circuit.Program.push self1 (circuit.Op.Sum v) layer

/-- [ogive::circuit::{ogive::circuit::Program}::dot]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.dot_loop.body
  (self : circuit.Program) (x : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (layer : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (circuit.Program × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, layer))
  | some a =>
    let a1 ← Slice.index_usize x a
    let i ← Array.index_usize a1 0#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.layer i
    let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize layer i1
    let a2 ← Slice.index_usize x a
    let i3 ← Array.index_usize a2 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.layer i3
    let layer1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i2 i4
    ok (cont (iter1, layer1))

/-- [ogive::circuit::{ogive::circuit::Program}::dot]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.dot_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (x : Slice (Array Std.Usize 2#usize)) (layer : Std.Usize) :
  Result (circuit.Program × Std.Usize)
  := do
  loop
    (fun (iter1, layer1) => circuit.Program.dot_loop.body self x iter1 layer1)
    (iter, layer)

/-- [ogive::circuit::{ogive::circuit::Program}::dot]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.dot
  (self : circuit.Program) (x : Slice (Array Std.Usize 2#usize)) :
  Result (Std.Usize × circuit.Program)
  := do
  let i := Slice.len x
  let (self1, layer) ←
    circuit.Program.dot_loop { start := 0#usize, «end» := i } self x 0#usize
  let i1 ← layer + 1#usize
  let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize self1.layers i1
  let v ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 2#usize
      core.clone.CloneUsize) x
  let i3 ← layer + 1#usize
  let (wire, self2) ←
    circuit.Program.push { self1 with layers := i2 } (circuit.Op.Dot v) i3
  let v1 ← alloc.vec.Vec.push self2.gates wire
  ok (wire, { self2 with gates := v1 })

/-- [ogive::circuit::{ogive::circuit::Program}::prefixes]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.prefixes_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) × circuit.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some j =>
    let (next, self1) ← circuit.Program.random self
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) out
        j
    let s ←
      lift (Array.to_slice
        (Array.make 1#usize [
          (Array.make 2#usize [ i, next ] : Array Std.Usize 2#usize)
          ]))
    let (i1, self2) ← circuit.Program.dot self1 s
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, self2, out1))

/-- [ogive::circuit::{ogive::circuit::Program}::prefixes]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.prefixes_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (out : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  loop
    (fun (iter1, self1, out1) => circuit.Program.prefixes_loop.body iter1 self1
      out1)
    (iter, self, out)

/-- [ogive::circuit::{ogive::circuit::Program}::prefixes]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.prefixes
  (self : circuit.Program) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  let (i, self1) ← circuit.Program.random self
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ 0#usize, i ] : Array
      Std.Usize 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  circuit.Program.prefixes_loop { start := 1#usize, «end» := count } self1 ret

/-- [ogive::circuit::{ogive::circuit::Program}::monomials]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.monomials_loop.body
  (x : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Program) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) × circuit.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some m =>
    let i ← core.num.Usize.count_ones m
    let i1 ← i / 2#u32
    let low ← circuit.lowest m i1
    let (self1, wire) ←
      if low = 0#usize
      then
        do
        let i2 ← core.num.Usize.trailing_zeros m
        let i3 ← lift (UScalar.cast .Usize i2)
        let wire1 ← Slice.index_usize x i3
        ok (self, wire1)
      else
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            out low
        let i3 ← lift (m ^^^ low)
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            out i3
        let s ←
          lift (Array.to_slice
            (Array.make 1#usize [
              (Array.make 2#usize [ i2, i4 ] : Array Std.Usize 2#usize)
              ]))
        let (wire1, self2) ← circuit.Program.dot self s
        ok (self2, wire1)
    let out1 ← alloc.vec.Vec.push out wire
    ok (cont (iter1, self1, out1))

/-- [ogive::circuit::{ogive::circuit::Program}::monomials]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.monomials_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (x : Slice Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  loop
    (fun (iter1, self1, out1) => circuit.Program.monomials_loop.body x iter1
      self1 out1)
    (iter, self, out)

/-- [ogive::circuit::{ogive::circuit::Program}::monomials]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.monomials
  (self : circuit.Program) (x : Slice Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len x
  let i1 ← 1#usize <<< i
  circuit.Program.monomials_loop { start := 1#usize, «end» := i1 } self x ret

/-- [ogive::circuit::{ogive::circuit::Program}::table]: loop body 1:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.table_loop0_loop0.body
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← lift (i &&& step)
    if i1 != 0#usize
    then
      let i2 ← lift (i ^^^ step)
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) a i2
      let (i4, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          a i
      let i5 ← lift (i4 ^^^ i3)
      let a1 := index_mut_back i5
      ok (cont (iter1, a1))
    else ok (cont (iter1, a))

/-- [ogive::circuit::{ogive::circuit::Program}::table]: loop 1:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.table_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U8)
  (step : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, a1) => circuit.Program.table_loop0_loop0.body step iter1 a1)
    (iter, a)

/-- [ogive::circuit::{ogive::circuit::Program}::table]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.table_loop0.body
  (a : alloc.vec.Vec Std.U8) (step : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize) (alloc.vec.Vec
    Std.U8))
  := do
  let i := alloc.vec.Vec.len a
  if step < i
  then
    let i1 := alloc.vec.Vec.len a
    let a1 ←
      circuit.Program.table_loop0_loop0 { start := 0#usize, «end» := i1 } a
        step
    let step1 ← step * 2#usize
    ok (cont (a1, step1))
  else ok (done a)

/-- [ogive::circuit::{ogive::circuit::Program}::table]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.table_loop0
  (a : alloc.vec.Vec Std.U8) (step : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (a1, step1) => circuit.Program.table_loop0.body a1 step1)
    (a, step)

/-- [ogive::circuit::{ogive::circuit::Program}::table]: loop body 2:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.table_loop1.body
  (mono : Slice Std.Usize) (a : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (terms : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) a i
    if i1 = 1#u8
    then
      let i2 ← Slice.index_usize mono i
      let terms1 ← alloc.vec.Vec.push terms i2
      ok (cont (iter1, terms1))
    else ok (cont (iter1, terms))

/-- [ogive::circuit::{ogive::circuit::Program}::table]: loop 2:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.table_loop1
  (iter : core.ops.range.Range Std.Usize) (mono : Slice Std.Usize)
  (a : alloc.vec.Vec Std.U8) (terms : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, terms1) => circuit.Program.table_loop1.body mono a iter1
      terms1)
    (iter, terms)

/-- [ogive::circuit::{ogive::circuit::Program}::table]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.table
  (self : circuit.Program) (mono : Slice Std.Usize) (values : Slice Std.U8) :
  Result (Std.Usize × circuit.Program)
  := do
  let a ← alloc.slice.Slice.to_vec core.clone.CloneU8 values
  let a1 ← circuit.Program.table_loop0 a 1#usize
  let i := alloc.vec.Vec.len a1
  let terms ←
    circuit.Program.table_loop1 { start := 0#usize, «end» := i } mono a1
      (alloc.vec.Vec.new Std.Usize)
  let s := alloc.vec.Vec.deref terms
  circuit.Program.sum self s

/-- [ogive::circuit::{ogive::circuit::Program}::adder]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.adder_loop.body
  (x : Slice Std.Usize) (y : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program) (out : Bool)
  (s : alloc.vec.Vec Std.Usize) (carry : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    Bool × (alloc.vec.Vec Std.Usize) × Std.Usize) (circuit.Program ×
    (alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, s, carry))
  | some j =>
    let i ← Slice.index_usize x j
    let i1 ← Slice.index_usize y j
    let s1 ← lift (Array.to_slice (Array.make 3#usize [ i, i1, carry ]))
    let (i2, self1) ← circuit.Program.sum self s1
    let s2 ← alloc.vec.Vec.push s i2
    let i3 := Slice.len x
    let i4 ← i3 - 1#usize
    if j < i4
    then
      let i5 ← Slice.index_usize x j
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ i5, carry ]))
      let (i6, self2) ← circuit.Program.sum self1 s3
      let i7 ← Slice.index_usize y j
      let s4 ← lift (Array.to_slice (Array.make 2#usize [ i7, carry ]))
      let (i8, self3) ← circuit.Program.sum self2 s4
      let s5 ←
        lift (Array.to_slice
          (Array.make 1#usize [
            (Array.make 2#usize [ i6, i8 ] : Array Std.Usize 2#usize)
            ]))
      let (product, self4) ← circuit.Program.dot self3 s5
      let s6 ← lift (Array.to_slice (Array.make 2#usize [ product, carry ]))
      let (carry1, self5) ← circuit.Program.sum self4 s6
      ok (cont (iter1, self5, out, s2, carry1))
    else
      if out
      then
        let i5 ← Slice.index_usize x j
        let s3 ← lift (Array.to_slice (Array.make 2#usize [ i5, carry ]))
        let (i6, self2) ← circuit.Program.sum self1 s3
        let i7 ← Slice.index_usize y j
        let s4 ← lift (Array.to_slice (Array.make 2#usize [ i7, carry ]))
        let (i8, self3) ← circuit.Program.sum self2 s4
        let s5 ←
          lift (Array.to_slice
            (Array.make 1#usize [
              (Array.make 2#usize [ i6, i8 ] : Array Std.Usize 2#usize)
              ]))
        let (product, self4) ← circuit.Program.dot self3 s5
        let s6 ← lift (Array.to_slice (Array.make 2#usize [ product, carry ]))
        let (carry1, self5) ← circuit.Program.sum self4 s6
        ok (cont (iter1, self5, true, s2, carry1))
      else ok (cont (iter1, self1, false, s2, carry))

/-- [ogive::circuit::{ogive::circuit::Program}::adder]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.adder_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (x : Slice Std.Usize) (y : Slice Std.Usize) (out : Bool)
  (s : alloc.vec.Vec Std.Usize) (carry : Std.Usize) :
  Result (circuit.Program × (alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, self1, out1, s1, carry1) => circuit.Program.adder_loop.body x
      y iter1 self1 out1 s1 carry1)
    (iter, self, out, s, carry)

/-- [ogive::circuit::{ogive::circuit::Program}::adder]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.adder
  (self : circuit.Program) (x : Slice Std.Usize) (y : Slice Std.Usize)
  (out : Bool) :
  Result (((alloc.vec.Vec Std.Usize) × Std.Usize) × circuit.Program)
  := do
  let i ← Slice.index_usize x 0#usize
  let i1 ← Slice.index_usize y 0#usize
  let s ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let (i2, self1) ← circuit.Program.sum self s
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let i3 ← Slice.index_usize x 0#usize
  let i4 ← Slice.index_usize y 0#usize
  let s1 ←
    lift (Array.to_slice
      (Array.make 1#usize [
        (Array.make 2#usize [ i3, i4 ] : Array Std.Usize 2#usize)
        ]))
  let (carry, self2) ← circuit.Program.dot self1 s1
  let i5 := Slice.len x
  let (self3, s2, carry1) ←
    circuit.Program.adder_loop { start := 1#usize, «end» := i5 } self2 x y out
      ret carry
  ok ((s2, carry1), self3)

/-- [ogive::circuit::{ogive::circuit::Program}::block]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.block_loop.body
  (mono : Slice Std.Usize) (thr : Slice Std.U128) (m : Std.Usize)
  («prefix» : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Program) (terms : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec (Array Std.Usize 2#usize))) (circuit.Program ×
    (alloc.vec.Vec (Array Std.Usize 2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, terms))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «prefix» j
    let i1 ← j + 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «prefix» i1
    let s ← lift (Array.to_slice (Array.make 2#usize [ i, i2 ]))
    let (first, self1) ← circuit.Program.sum self s
    let i3 ← circuit.BITS - 1#usize
    let i4 ← 8#usize * m
    let i5 ← i3 - i4
    let i6 ← i5 - j
    let v ← circuit.column thr i6
    let s1 := alloc.vec.Vec.deref v
    let (i7, self2) ← circuit.Program.table self1 mono s1
    let terms1 ←
      alloc.vec.Vec.push terms (Array.make 2#usize [ first, i7 ] : Array
        Std.Usize 2#usize)
    ok (cont (iter1, self2, terms1))

/-- [ogive::circuit::{ogive::circuit::Program}::block]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.block_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (mono : Slice Std.Usize) (thr : Slice Std.U128) (m : Std.Usize)
  («prefix» : alloc.vec.Vec Std.Usize)
  (terms : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (circuit.Program × (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  loop
    (fun (iter1, self1, terms1) => circuit.Program.block_loop.body mono thr m
      «prefix» iter1 self1 terms1)
    (iter, self, terms)

/-- [ogive::circuit::{ogive::circuit::Program}::block]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.block
  (self : circuit.Program) (mono : Slice Std.Usize) (thr : Slice Std.U128)
  (m : Std.Usize) :
  Result ((Std.Usize × Std.Usize) × circuit.Program)
  := do
  let («prefix», self1) ← circuit.Program.prefixes self 8#usize
  let (self2, terms) ←
    circuit.Program.block_loop { start := 0#usize, «end» := 8#usize } self1
      mono thr m «prefix» (alloc.vec.Vec.new (Array Std.Usize 2#usize))
  let s := alloc.vec.Vec.deref terms
  let (i, self3) ← circuit.Program.dot self2 s
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      «prefix» 8#usize
  ok ((i, i1), self3)

/-- [ogive::circuit::{ogive::circuit::Program}::coin]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.coin_loop0.body
  (mono : Slice Std.Usize) (thr : Slice Std.U128)
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (values : alloc.vec.Vec Std.Usize) (full : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize)) (circuit.Program ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, values, full))
  | some m =>
    let ((value, all), self1) ← circuit.Program.block self mono thr m
    let values1 ← alloc.vec.Vec.push values value
    let full1 ← alloc.vec.Vec.push full all
    ok (cont (iter1, self1, values1, full1))

/-- [ogive::circuit::{ogive::circuit::Program}::coin]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.coin_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (mono : Slice Std.Usize) (thr : Slice Std.U128)
  (values : alloc.vec.Vec Std.Usize) (full : alloc.vec.Vec Std.Usize) :
  Result (circuit.Program × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, self1, values1, full1) => circuit.Program.coin_loop0.body mono
      thr iter1 self1 values1 full1)
    (iter, self, values, full)

/-- [ogive::circuit::{ogive::circuit::Program}::coin]: loop body 1:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.coin_loop1.body
  (values : alloc.vec.Vec Std.Usize) (full : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (terms : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec (Array Std.Usize 2#usize))) (circuit.Program ×
    (alloc.vec.Vec (Array Std.Usize 2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, terms))
  | some m =>
    let i ← m - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) terms i
    let i1 ← Array.index_usize a 0#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        full m
    let s ←
      lift (Array.to_slice
        (Array.make 1#usize [
          (Array.make 2#usize [ i1, i2 ] : Array Std.Usize 2#usize)
          ]))
    let (before, self1) ← circuit.Program.dot self s
    let i3 ← m + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        values i3
    let terms1 ←
      alloc.vec.Vec.push terms (Array.make 2#usize [ before, i4 ] : Array
        Std.Usize 2#usize)
    ok (cont (iter1, self1, terms1))

/-- [ogive::circuit::{ogive::circuit::Program}::coin]: loop 1:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.coin_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (values : alloc.vec.Vec Std.Usize) (full : alloc.vec.Vec Std.Usize)
  (terms : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (circuit.Program × (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  loop
    (fun (iter1, self1, terms1) => circuit.Program.coin_loop1.body values full
      iter1 self1 terms1)
    (iter, self, terms)

/-- [ogive::circuit::{ogive::circuit::Program}::coin]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.coin
  (self : circuit.Program) (mono : Slice Std.Usize) (thr : Slice Std.U128) :
  Result (Std.Usize × circuit.Program)
  := do
  let i ← circuit.BITS / 8#usize
  let (self1, values, full) ←
    circuit.Program.coin_loop0 { start := 0#usize, «end» := i } self mono thr
      (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new Std.Usize)
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) full
      0#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      values 1#usize
  let y ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [ Array.make 2#usize [ i1, i2 ] ] : Array (Array
      Std.Usize 2#usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i3 ← circuit.BITS / 8#usize
  let i4 ← i3 - 1#usize
  let (self2, terms) ←
    circuit.Program.coin_loop1 { start := 1#usize, «end» := i4 } self1 values
      full ret
  let s := alloc.vec.Vec.deref terms
  let (later, self3) ← circuit.Program.dot self2 s
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      values 0#usize
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i5, later ]))
  circuit.Program.sum self3 s1

/-- [ogive::circuit::{ogive::circuit::Program}::low]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.low_loop.body
  (other : alloc.vec.Vec Std.U128) (index : alloc.vec.Vec Std.Usize)
  (mono : alloc.vec.Vec Std.Usize) (keep : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) × circuit.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some b =>
    let s := alloc.vec.Vec.deref mono
    let s1 := alloc.vec.Vec.deref other
    let v ← circuit.column s1 b
    let s2 := alloc.vec.Vec.deref v
    let (instead, self1) ← circuit.Program.table self s s2
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        index b
    let s3 ← lift (Array.to_slice (Array.make 2#usize [ i, instead ]))
    let (differ, self2) ← circuit.Program.sum self1 s3
    let s4 ←
      lift (Array.to_slice
        (Array.make 1#usize [
          (Array.make 2#usize [ keep, differ ] : Array Std.Usize 2#usize)
          ]))
    let (kept, self3) ← circuit.Program.dot self2 s4
    let s5 ← lift (Array.to_slice (Array.make 2#usize [ instead, kept ]))
    let (i1, self4) ← circuit.Program.sum self3 s5
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, self4, out1))

/-- [ogive::circuit::{ogive::circuit::Program}::low]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.low_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (other : alloc.vec.Vec Std.U128) (index : alloc.vec.Vec Std.Usize)
  (mono : alloc.vec.Vec Std.Usize) (keep : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  loop
    (fun (iter1, self1, out1) => circuit.Program.low_loop.body other index mono
      keep iter1 self1 out1)
    (iter, self, out)

/-- [ogive::circuit::{ogive::circuit::Program}::low]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.low
  (self : circuit.Program) (g : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  let i ← lift (UScalar.cast .U32 g)
  let (thr, other) ← circuit.alias i
  let (index, self1) ← circuit.Program.randoms self g
  let s := alloc.vec.Vec.deref index
  let (mono, self2) ← circuit.Program.monomials self1 s
  let s1 := alloc.vec.Vec.deref mono
  let s2 := alloc.vec.Vec.deref thr
  let (keep, self3) ← circuit.Program.coin self2 s1 s2
  circuit.Program.low_loop { start := 0#usize, «end» := g } self3 other index
    mono keep (alloc.vec.Vec.new Std.Usize)

/-- [ogive::circuit::{ogive::circuit::Program}::number]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.number_loop0.body
  (low : alloc.vec.Vec Std.Usize) (chain1 : Std.Usize)
  (run : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Program) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec Std.Usize)) (circuit.Program × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some b =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) low
        b
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) run
        chain1
    let s ←
      lift (Array.to_slice
        (Array.make 1#usize [
          (Array.make 2#usize [ i, i1 ] : Array Std.Usize 2#usize)
          ]))
    let (both, self1) ← circuit.Program.dot self s
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) low
        b
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) run
        chain1
    let s1 ← lift (Array.to_slice (Array.make 3#usize [ i2, i3, both ]))
    let (i4, self2) ← circuit.Program.sum self1 s1
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, self2, out1))

/-- [ogive::circuit::{ogive::circuit::Program}::number]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.number_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (low : alloc.vec.Vec Std.Usize) (chain1 : Std.Usize)
  (run : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (circuit.Program × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, self1, out1) => circuit.Program.number_loop0.body low chain1
      run iter1 self1 out1)
    (iter, self, out)

/-- [ogive::circuit::{ogive::circuit::Program}::number]: loop body 1:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.number_loop1.body
  (run : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Program) (hot : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec Std.Usize)) (circuit.Program × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, hot))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) run
        j
    let i1 ← j + 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) run
        i1
    let s ← lift (Array.to_slice (Array.make 2#usize [ i, i2 ]))
    let (i3, self1) ← circuit.Program.sum self s
    let hot1 ← alloc.vec.Vec.push hot i3
    ok (cont (iter1, self1, hot1))

/-- [ogive::circuit::{ogive::circuit::Program}::number]: loop 1:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.number_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (run : alloc.vec.Vec Std.Usize) (hot : alloc.vec.Vec Std.Usize) :
  Result (circuit.Program × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, self1, hot1) => circuit.Program.number_loop1.body run iter1
      self1 hot1)
    (iter, self, hot)

/-- [ogive::circuit::{ogive::circuit::Program}::number]: loop body 3:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.number_loop2_loop0.body
  (a : Std.Usize) (hot : alloc.vec.Vec Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (terms : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some j =>
    let i ← j + a
    let i1 ← i >>> b
    let i2 ← lift (i1 &&& 1#usize)
    if i2 = 1#usize
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          hot j
      let terms1 ← alloc.vec.Vec.push terms i3
      ok (cont (iter1, terms1))
    else ok (cont (iter1, terms))

/-- [ogive::circuit::{ogive::circuit::Program}::number]: loop 3:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.number_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize)
  (hot : alloc.vec.Vec Std.Usize) (b : Std.Usize)
  (terms : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, terms1) => circuit.Program.number_loop2_loop0.body a hot b
      iter1 terms1)
    (iter, terms)

/-- [ogive::circuit::{ogive::circuit::Program}::number]: loop body 2:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.number_loop2.body
  (a : Std.Usize) (chain1 : Std.Usize) (hot : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) × circuit.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some b =>
    let terms ←
      circuit.Program.number_loop2_loop0 { start := 0#usize, «end» := chain1 }
        a hot b (alloc.vec.Vec.new Std.Usize)
    let s := alloc.vec.Vec.deref terms
    let (i, self1) ← circuit.Program.sum self s
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, self1, out1))

/-- [ogive::circuit::{ogive::circuit::Program}::number]: loop 2:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.number_loop2
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (a : Std.Usize) (chain1 : Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (hot : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  loop
    (fun (iter1, self1, out1) => circuit.Program.number_loop2.body a chain1 hot
      iter1 self1 out1)
    (iter, self, out)

/-- [ogive::circuit::{ogive::circuit::Program}::number]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.number
  (self : circuit.Program) (g : Std.Usize) (bits : Std.Usize) (a : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  let (low, self1) ← circuit.Program.low self g
  let i ← bits - g
  let i1 ← 1#usize <<< i
  let chain1 ← i1 - a
  let (run, self2) ← circuit.Program.prefixes self1 chain1
  let (self3, out) ←
    circuit.Program.number_loop0 { start := 0#usize, «end» := g } self2 low
      chain1 run (alloc.vec.Vec.new Std.Usize)
  let i2 ← chain1 - 1#usize
  let (self4, hot) ←
    circuit.Program.number_loop1 { start := 0#usize, «end» := i2 } self3 run
      (alloc.vec.Vec.new Std.Usize)
  let i3 ← chain1 - 1#usize
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) run
      i3
  let hot1 ← alloc.vec.Vec.push hot i4
  let i5 ← bits - g
  circuit.Program.number_loop2 { start := 0#usize, «end» := i5 } self4 a chain1
    out hot1

/-- [ogive::circuit::{ogive::circuit::Program}::masked]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.masked_loop.body
  (masks : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : circuit.Program) (carry : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    (alloc.vec.Vec Std.Usize)) (circuit.Program × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, carry))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        masks j
    let (i1, self1) ←
      circuit.Program.push self (circuit.Op.Only i 0#usize) 0#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        masks j
    let (i3, self2) ←
      circuit.Program.push self1 (circuit.Op.Only i2 1#usize) 0#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        masks j
    let (last, self3) ←
      circuit.Program.push self2 (circuit.Op.Only i4 2#usize) 0#usize
    let i5 ← Array.index_usize (Array.make 2#usize [ i1, i3 ]) 0#usize
    let s ← lift (Array.to_slice (Array.make 2#usize [ i5, last ]))
    let (i6, self4) ← circuit.Program.sum self3 s
    let i7 ← Array.index_usize (Array.make 2#usize [ i1, i3 ]) 1#usize
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ i7, last ]))
    let (i8, self5) ← circuit.Program.sum self4 s1
    let s2 ←
      lift (Array.to_slice
        (Array.make 1#usize [
          (Array.make 2#usize [ i6, i8 ] : Array Std.Usize 2#usize)
          ]))
    let (product, self6) ← circuit.Program.dot self5 s2
    let s3 ← lift (Array.to_slice (Array.make 2#usize [ product, last ]))
    let (i9, self7) ← circuit.Program.sum self6 s3
    let carry1 ← alloc.vec.Vec.push carry i9
    ok (cont (iter1, self7, carry1))

/-- [ogive::circuit::{ogive::circuit::Program}::masked]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.masked_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (masks : alloc.vec.Vec Std.Usize) (carry : alloc.vec.Vec Std.Usize) :
  Result (circuit.Program × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, self1, carry1) => circuit.Program.masked_loop.body masks iter1
      self1 carry1)
    (iter, self, carry)

/-- [ogive::circuit::{ogive::circuit::Program}::masked]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.masked
  (self : circuit.Program) (bits : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  let (v, self1) ← circuit.Program.randoms self bits
  let masks ← alloc.vec.CloneVec.clone core.clone.CloneUsize v
  let i ← bits - 1#usize
  let (self2, carry) ←
    circuit.Program.masked_loop { start := 0#usize, «end» := i }
      { self1 with masks := v } masks (alloc.vec.Vec.new Std.Usize)
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) masks
      0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.Usize) masks { start := 1#usize }
  let s1 := alloc.vec.Vec.deref carry
  let ((v1, _), self3) ← circuit.Program.adder self2 s s1 false
  let s2 := alloc.vec.Vec.deref v1
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize ret s2
  ok (ret1, self3)

/-- [ogive::circuit::{ogive::circuit::Program}::tables]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.tables_loop.body
  (mono : Slice Std.Usize) (more : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (point : Bool) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program ×
    Bool × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    circuit.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some t =>
    let i := Slice.len mono
    if point
    then
      let i1 ← t + more
      let v ← circuit.span i t i1
      let s := alloc.vec.Vec.deref v
      let (i2, self1) ← circuit.Program.table self mono s
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, self1, true, out1))
    else
      let i1 ← t + more
      let v ← circuit.span i 0#usize i1
      let s := alloc.vec.Vec.deref v
      let (i2, self1) ← circuit.Program.table self mono s
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, self1, false, out1))

/-- [ogive::circuit::{ogive::circuit::Program}::tables]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.tables_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Program)
  (mono : Slice Std.Usize) (more : Std.Usize) (point : Bool)
  (out : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  loop
    (fun (iter1, self1, point1, out1) => circuit.Program.tables_loop.body mono
      more iter1 self1 point1 out1)
    (iter, self, point, out)

/-- [ogive::circuit::{ogive::circuit::Program}::tables]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.tables
  (self : circuit.Program) (mono : Slice Std.Usize) (more : Std.Usize)
  (point : Bool) :
  Result ((alloc.vec.Vec Std.Usize) × circuit.Program)
  := do
  let i := Slice.len mono
  circuit.Program.tables_loop { start := 0#usize, «end» := i } self mono more
    point (alloc.vec.Vec.new Std.Usize)

/-- [ogive::circuit::{ogive::circuit::Program}::new]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.new_loop.body
  (wrap : Std.Usize) (cut : Std.Usize)
  (under : Array (alloc.vec.Vec Std.Usize) 2#usize)
  («at» : Array (alloc.vec.Vec Std.Usize) 2#usize)
  (upto : Array (alloc.vec.Vec Std.Usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (p : circuit.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Program)
    circuit.Program)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some v =>
    let high ← v >>> cut
    let i ← 1#usize <<< cut
    let low ← v % i
    let v1 ← Array.index_usize «at» 0#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        high
    let v2 ← Array.index_usize upto 0#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        low
    let v3 ← Array.index_usize «at» 1#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v3
        high
    let v4 ← Array.index_usize upto 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v4
        low
    let s ←
      lift (Array.to_slice
        (Array.make 2#usize [
          (Array.make 2#usize [ i1, i2 ] : Array Std.Usize 2#usize),
          (Array.make 2#usize [ i3, i4 ] : Array Std.Usize 2#usize)
          ]))
    let (inside, p1) ← circuit.Program.dot p s
    let v5 ← Array.index_usize under 0#usize
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v5
        high
    let v6 ← Array.index_usize under 1#usize
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v6
        high
    let s1 ←
      lift (Array.to_slice (Array.make 4#usize [ i5, i6, wrap, inside ]))
    let (bit, p2) ← circuit.Program.sum p1 s1
    let v7 ← alloc.vec.Vec.push p2.verdicts bit
    ok (cont (iter1, { p2 with verdicts := v7 }))

/-- [ogive::circuit::{ogive::circuit::Program}::new]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.new_loop
  (iter : core.ops.range.Range Std.Usize) (p : circuit.Program)
  (wrap : Std.Usize) (cut : Std.Usize)
  (under : Array (alloc.vec.Vec Std.Usize) 2#usize)
  («at» : Array (alloc.vec.Vec Std.Usize) 2#usize)
  (upto : Array (alloc.vec.Vec Std.Usize) 2#usize) :
  Result circuit.Program
  := do
  loop
    (fun (iter1, p1) => circuit.Program.new_loop.body wrap cut under «at» upto
      iter1 p1)
    (iter, p)

/-- [ogive::circuit::{ogive::circuit::Program}::new]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.new (row : params.Row) : Result circuit.Program := do
  let g ← lift (UScalar.cast .Usize row.g)
  let bits ← lift (UScalar.cast .Usize row.bits)
  let (_, p) ←
    circuit.Program.push
      {
        ops := (alloc.vec.Vec.new circuit.Op),
        layer := (alloc.vec.Vec.new Std.Usize),
        fresh := 0#usize,
        layers := 0#usize,
        gates := (alloc.vec.Vec.new Std.Usize),
        masks := (alloc.vec.Vec.new Std.Usize),
        verdicts := (alloc.vec.Vec.new Std.Usize),
        none := (alloc.vec.Vec.new (Array Std.Usize 2#usize))
      } circuit.Op.One 0#usize
  let i ← lift (UScalar.cast .Usize row.a)
  let (number, p1) ← circuit.Program.number p g bits i
  let («from», p2) ← circuit.Program.masked p1 bits
  let s := alloc.vec.Vec.deref «from»
  let s1 := alloc.vec.Vec.deref number
  let ((«to», wrap), p3) ← circuit.Program.adder p2 s s1 true
  let i1 ← bits / 2#usize
  let cut ← bits - i1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.Usize) «from» { start := cut }
  let (fh, p4) ← circuit.Program.monomials p3 s2
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) «from» { «end» := cut }
  let (fl, p5) ← circuit.Program.monomials p4 s3
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.Usize) «to» { start := cut }
  let (th, p6) ← circuit.Program.monomials p5 s4
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) «to» { «end» := cut }
  let (tl, p7) ← circuit.Program.monomials p6 s5
  let s6 := alloc.vec.Vec.deref fh
  let (v, p8) ← circuit.Program.tables p7 s6 0#usize false
  let s7 := alloc.vec.Vec.deref th
  let (v1, p9) ← circuit.Program.tables p8 s7 0#usize false
  let s8 := alloc.vec.Vec.deref fh
  let (v2, p10) ← circuit.Program.tables p9 s8 1#usize true
  let s9 := alloc.vec.Vec.deref th
  let (v3, p11) ← circuit.Program.tables p10 s9 1#usize true
  let s10 := alloc.vec.Vec.deref fl
  let (v4, p12) ← circuit.Program.tables p11 s10 1#usize false
  let s11 := alloc.vec.Vec.deref tl
  let (v5, p13) ← circuit.Program.tables p12 s11 0#usize false
  let i2 ← 1#usize <<< bits
  circuit.Program.new_loop { start := 0#usize, «end» := i2 } p13 wrap cut
    (Array.make 2#usize [ v, v1 ]) (Array.make 2#usize [ v2, v3 ])
    (Array.make 2#usize [ v4, v5 ])

/-- [ogive::circuit::{ogive::circuit::Program}::width]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.width_loop.body
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (layer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        t
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← lift (core.convert.num.FromUsizeBool.from (i1 = layer))
    let count1 ← count + i2
    ok (cont (iter1, count1))

/-- [ogive::circuit::{ogive::circuit::Program}::width]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.width_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (layer : Std.Usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => circuit.Program.width_loop.body v v1 layer iter1
      count1)
    (iter, count)

/-- [ogive::circuit::{ogive::circuit::Program}::width]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.width
  (self : circuit.Program) (layer : Std.Usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.gates
  circuit.Program.width_loop { start := 0#usize, «end» := i } self.layer
    self.gates layer 0#usize

/-- [ogive::circuit::{ogive::circuit::Program}::products]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.products
  (self : circuit.Program) (t : Std.Usize) :
  Result (Slice (Array Std.Usize 2#usize))
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.gates t
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Op)
      self.ops i
  match o with
  | circuit.Op.Fresh _ => ok (alloc.vec.Vec.deref self.none)
  | circuit.Op.One => ok (alloc.vec.Vec.deref self.none)
  | circuit.Op.Only _ _ => ok (alloc.vec.Vec.deref self.none)
  | circuit.Op.Sum _ => ok (alloc.vec.Vec.deref self.none)
  | circuit.Op.Dot x => ok (alloc.vec.Vec.deref x)

/-- [ogive::circuit::{ogive::circuit::Program}::slots]: loop body 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop_body]
def _root_.ogive.circuit.Program.slots_loop.body
  (v : alloc.vec.Vec circuit.Op) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some t =>
    let s ←
      circuit.Program.products
        {
          ops := v,
          layer := v1,
          fresh := i,
          layers := i1,
          gates := v2,
          masks := v3,
          verdicts := v4,
          none := v5
        } t
    let i2 := Slice.len s
    let i3 ← 2#usize * i2
    let count1 ← count + i3
    ok (cont (iter1, count1))

/-- [ogive::circuit::{ogive::circuit::Program}::slots]: loop 0:
    Source: 'ogive/src/circuit.rs' -/
@[rust_loop]
def _root_.ogive.circuit.Program.slots_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Op)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Std.Usize) (v5 : alloc.vec.Vec (Array Std.Usize 2#usize))
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => circuit.Program.slots_loop.body v v1 i i1 v2 v3 v4
      v5 iter1 count1)
    (iter, count)

/-- [ogive::circuit::{ogive::circuit::Program}::slots]:
    Source: 'ogive/src/circuit.rs' -/
def _root_.ogive.circuit.Program.slots (self : circuit.Program) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.gates
  circuit.Program.slots_loop { start := 0#usize, «end» := i } self.ops
    self.layer self.fresh self.layers self.gates self.masks self.verdicts
    self.none 0#usize

end ogive
