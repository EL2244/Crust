-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.SeedEngineSrcProgram
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::circuit::carry]: loop body 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.carry_loop.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (y : Slice Clause0_Bits)
  (pairs : Slice Clause0_Bits) (j : Slice Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (out : Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × Clause0_Bits)
    (Clause0_Bits × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← i1 + 1#usize
    let i3 := Slice.len y
    let (c1, generate, pass) ←
      if i2 < i3
      then
        do
        let i4 ← 2#usize * i
        let t ← Slice.index_usize y i4
        let i5 ← 2#usize * i
        let i6 ← i5 + 1#usize
        let t1 ← Slice.index_usize j i6
        let (low, c2) ← GatesInst.and c t t1
        let i7 ← 2#usize * i
        let i8 ← i7 + 1#usize
        let t2 ← Slice.index_usize y i8
        let i9 ← 2#usize * i
        let i10 ← i9 + 1#usize
        let t3 ← Slice.index_usize j i10
        let (high, c3) ← GatesInst.and c2 t2 t3
        let t4 ← Slice.index_usize pairs i
        let (t5, c4) ← GatesInst.xor c3 t4 low
        let i11 ← 2#usize * i
        let t6 ← Slice.index_usize j i11
        let (both, c5) ← GatesInst.and c4 t5 t6
        let i12 ← 2#usize * i
        let i13 ← i12 + 1#usize
        let t7 ← Slice.index_usize y i13
        let i14 ← 2#usize * i
        let i15 ← i14 + 1#usize
        let t8 ← Slice.index_usize j i15
        let (flipped, c6) ← GatesInst.flip c5 t7 t8
        let (generate1, c7) ← GatesInst.xor c6 both high
        let i16 ← 2#usize * i
        let t9 ← Slice.index_usize j i16
        let (other, c8) ← GatesInst.and c7 flipped t9
        let (pass1, c9) ← GatesInst.xor c8 t5 other
        ok (c9, generate1, pass1)
      else
        do
        let i4 ← 2#usize * i
        let t ← Slice.index_usize y i4
        let i5 ← 2#usize * i
        let t1 ← Slice.index_usize j i5
        let (generate1, c2) ← GatesInst.and c t t1
        let i6 ← 2#usize * i
        let t2 ← Slice.index_usize y i6
        let i7 ← 2#usize * i
        let t3 ← Slice.index_usize j i7
        let (pass1, c3) ← GatesInst.flip c2 t2 t3
        ok (c3, generate1, pass1)
    if i = 0#usize
    then ok (cont (iter1, c1, generate))
    else
      let y1 ←
        lift (Std.Array.to_slice (Array.make 1#usize [ (pass, out) ] : Array
          (Clause0_Bits × Clause0_Bits) 1#usize))
      let ret := alloc.slice.Slice.into_vec y1
      let (generate1, c2) ← GatesInst.keep c1 ret (some generate)
      ok (cont (iter1, c2, generate1))

/-- [nunatak_cores::circuit::carry]: loop 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.carry_loop
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (y : Slice Clause0_Bits)
  (pairs : Slice Clause0_Bits) (j : Slice Clause0_Shown) (out : Clause0_Bits) :
  Result (Clause0_Bits × C)
  := do
  loop
    (fun (iter1, c1, out1) => circuit.carry_loop.body GatesInst y pairs j iter1
      c1 out1)
    (iter, c, out)

/-- [nunatak_cores::circuit::carry]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.carry
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (c : C) (y : Slice Clause0_Bits)
  (pairs : Slice Clause0_Bits) (j : Slice Clause0_Shown) :
  Result (Clause0_Bits × C)
  := do
  let out ← Slice.index_usize y 0#usize
  let i := Slice.len y
  let i1 ← core.num.Usize.div_ceil i 2#usize
  circuit.carry_loop GatesInst { start := 0#usize, «end» := i1 } c y pairs j
    out

/-- [nunatak_cores::circuit::first]: loop body 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.first_loop.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (c : C)
  (column : alloc.vec.Vec Clause0_Bits) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Bits)
        column i
    let i1 ← GatesInst.ready c t
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Bits)
        column «at»
    let i2 ← GatesInst.ready c t1
    if i1 < i2
    then ok (cont (iter1, i))
    else ok (cont (iter1, «at»))

/-- [nunatak_cores::circuit::first]: loop 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.first_loop
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (column : alloc.vec.Vec Clause0_Bits) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => circuit.first_loop.body GatesInst c column iter1 at1)
    (iter, «at»)

/-- [nunatak_cores::circuit::first]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.first
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (c : C)
  (column : alloc.vec.Vec Clause0_Bits) :
  Result (Clause0_Bits × (alloc.vec.Vec Clause0_Bits))
  := do
  let i := alloc.vec.Vec.len column
  let «at» ←
    circuit.first_loop GatesInst { start := 1#usize, «end» := i } c column
      0#usize
  alloc.vec.Vec.remove Global column «at»

/-- [nunatak_cores::circuit::add]: loop body 1:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.add_loop0_loop0.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (i : Std.Usize) (c : C)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result (ControlFlow (C × (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))) (C ×
    (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))))
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Clause0_Bits)) columns i
  let i1 := alloc.vec.Vec.len v
  if i1 > 1#usize
  then
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Clause0_Bits)) columns i
    let (x, v2) ← circuit.first GatesInst c v1
    let columns1 := index_mut_back v2
    let (v3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Clause0_Bits)) columns1 i
    let (y, v4) ← circuit.first GatesInst c v3
    let columns2 := index_mut_back1 v4
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Clause0_Bits)) columns2 i
    let b ← alloc.vec.Vec.is_empty Global v5
    let (c1, columns3, carry, sum) ←
      if b
      then
        do
        let y1 ←
          lift (Std.Array.to_slice (Array.make 1#usize [ (x, y) ] : Array
            (Clause0_Bits × Clause0_Bits) 1#usize))
        let ret := alloc.slice.Slice.into_vec y1
        let (carry1, c2) ← GatesInst.keep c ret none
        let (sum1, c3) ← GatesInst.xor c2 x y
        ok (c3, columns2, carry1, sum1)
      else
        do
        let (v6, index_mut_back2) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Clause0_Bits)) columns2 i
        let (z, v7) ← circuit.first GatesInst c v6
        let (left, c2) ← GatesInst.xor c x z
        let (right, c3) ← GatesInst.xor c2 y z
        let y1 ←
          lift (Std.Array.to_slice (Array.make 1#usize [ (left, right) ] :
            Array (Clause0_Bits × Clause0_Bits) 1#usize))
        let ret := alloc.slice.Slice.into_vec y1
        let (carry1, c4) ← GatesInst.keep c3 ret (some z)
        let (sum1, c5) ← GatesInst.xor c4 left y
        let columns4 := index_mut_back2 v7
        ok (c5, columns4, carry1, sum1)
    let i2 ← i + 1#usize
    let (v6, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Clause0_Bits)) columns3 i2
    let v7 ← alloc.vec.Vec.push v6 carry
    let columns4 := index_mut_back2 v7
    let (v8, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Clause0_Bits)) columns4 i
    let v9 ← alloc.vec.Vec.push v8 sum
    let columns5 := index_mut_back3 v9
    ok (cont (c1, columns5))
  else ok (done (c, columns))

/-- [nunatak_cores::circuit::add]: loop 1:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.add_loop0_loop0
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (c : C)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) (i : Std.Usize) :
  Result (C × (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)))
  := do
  loop
    (fun (c1, columns1) => circuit.add_loop0_loop0.body GatesInst i c1
      columns1)
    (c, columns)

/-- [nunatak_cores::circuit::add]: loop body 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.add_loop0.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec Clause0_Bits))) (C × (alloc.vec.Vec (alloc.vec.Vec
    Clause0_Bits))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, columns))
  | some i =>
    let (c1, columns1) ← circuit.add_loop0_loop0 GatesInst c columns i
    ok (cont (iter1, c1, columns1))

/-- [nunatak_cores::circuit::add]: loop 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.add_loop0
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result (C × (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)))
  := do
  loop
    (fun (iter1, c1, columns1) => circuit.add_loop0.body GatesInst iter1 c1
      columns1)
    (iter, c, columns)

/-- [nunatak_cores::circuit::add]: loop body 3:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.add_loop1_loop0.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C) (sum : Clause0_Bits)
  (products : alloc.vec.Vec (Clause0_Bits × Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × Clause0_Bits ×
    (alloc.vec.Vec (Clause0_Bits × Clause0_Bits))) (C × Clause0_Bits ×
    (alloc.vec.Vec (Clause0_Bits × Clause0_Bits))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, sum, products))
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Clause0_Bits)) columns i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Bits)
        v j
    let products1 ← alloc.vec.Vec.push products (t, sum)
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Clause0_Bits)) columns i
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Bits)
        v1 j
    let (sum1, c1) ← GatesInst.xor c sum t1
    ok (cont (iter1, c1, sum1, products1))

/-- [nunatak_cores::circuit::add]: loop 3:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.add_loop1_loop0
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) (i : Std.Usize)
  (sum : Clause0_Bits) (products : alloc.vec.Vec (Clause0_Bits × Clause0_Bits))
  :
  Result (C × Clause0_Bits × (alloc.vec.Vec (Clause0_Bits × Clause0_Bits)))
  := do
  loop
    (fun (iter1, c1, sum1, products1) => circuit.add_loop1_loop0.body GatesInst
      columns i iter1 c1 sum1 products1)
    (iter, c, sum, products)

/-- [nunatak_cores::circuit::add]: loop body 2:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.add_loop1.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))
  (out : alloc.vec.Vec Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec Clause0_Bits)) × (alloc.vec.Vec Clause0_Bits))
    ((alloc.vec.Vec Clause0_Bits) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Clause0_Bits)) columns i
    let sum ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Bits)
        v 0#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Clause0_Bits)) columns i
    let i1 := alloc.vec.Vec.len v1
    let (c1, sum1, products) ←
      circuit.add_loop1_loop0 GatesInst { start := 1#usize, «end» := i1 } c
        columns i sum (alloc.vec.Vec.new (Clause0_Bits × Clause0_Bits))
    let i2 ← i + 2#usize
    let (c2, columns1) ←
      if i2 = n
      then
        do
        let b ← alloc.vec.Vec.is_empty Global products
        if b
        then ok (c1, columns)
        else
          let (carry, c3) ← GatesInst.keep c1 products none
          let i3 ← n - 1#usize
          let (v2, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Clause0_Bits)) columns i3
          let v3 ← alloc.vec.Vec.push v2 carry
          let columns2 := index_mut_back v3
          ok (c3, columns2)
      else ok (c1, columns)
    let out1 ← alloc.vec.Vec.push out sum1
    ok (cont (iter1, c2, columns1, out1))

/-- [nunatak_cores::circuit::add]: loop 2:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.add_loop1
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) (n : Std.Usize)
  (out : alloc.vec.Vec Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  loop
    (fun (iter1, c1, columns1, out1) => circuit.add_loop1.body GatesInst n
      iter1 c1 columns1 out1)
    (iter, c, columns, out)

/-- [nunatak_cores::circuit::add]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.add
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (c : C)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  let n := alloc.vec.Vec.len columns
  let i ← n - 2#usize
  let (c1, columns1) ←
    circuit.add_loop0 GatesInst { start := 0#usize, «end» := i } c columns
  let out := alloc.vec.Vec.with_capacity Clause0_Bits n
  circuit.add_loop1 GatesInst { start := 0#usize, «end» := n } c1 columns1 n
    out

/-- [nunatak_cores::circuit::{impl nunatak_cores::circuit::Gates<seed_engine::program::Wire, seed_engine::program::Public> for nunatak_cores::circuit::Builder}::keep]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.keep
  (self : circuit.Builder)
  (products : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Wire)) (linear : Option seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × circuit.Builder)
  := do
  let (w, p) ←
    seed_engine.program.Program.keep self.program
      { products, linear, star := none } self.wide 0#usize
  ok (w, { self with program := p })

/-- [nunatak_cores::circuit::{impl nunatak_cores::circuit::Gates<seed_engine::program::Wire, seed_engine::program::Public> for nunatak_cores::circuit::Builder}::flip]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.flip
  (self : circuit.Builder) (a : seed_engine.program.Wire)
  (p : seed_engine.program.Public) :
  Result (seed_engine.program.Wire × circuit.Builder)
  := do
  let (w, p1) ← seed_engine.program.Program.flip self.program a p
  ok (w, { self with program := p1 })

/-- [nunatak_cores::circuit::{impl nunatak_cores::circuit::Gates<seed_engine::program::Wire, seed_engine::program::Public> for nunatak_cores::circuit::Builder}::and]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.and
  (self : circuit.Builder) (a : seed_engine.program.Wire)
  (p : seed_engine.program.Public) :
  Result (seed_engine.program.Wire × circuit.Builder)
  := do
  let (w, p1) ← seed_engine.program.Program.and self.program a p
  ok (w, { self with program := p1 })

/-- [nunatak_cores::circuit::{impl nunatak_cores::circuit::Gates<seed_engine::program::Wire, seed_engine::program::Public> for nunatak_cores::circuit::Builder}::not]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.not
  (self : circuit.Builder) (a : seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × circuit.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.not self.program a
  ok (w, { self with program := p })

/-- [nunatak_cores::circuit::{impl nunatak_cores::circuit::Gates<seed_engine::program::Wire, seed_engine::program::Public> for nunatak_cores::circuit::Builder}::xor]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.xor
  (self : circuit.Builder) (a : seed_engine.program.Wire)
  (b : seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × circuit.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.xor self.program a b
  ok (w, { self with program := p })

/-- [nunatak_cores::circuit::{impl nunatak_cores::circuit::Gates<seed_engine::program::Wire, seed_engine::program::Public> for nunatak_cores::circuit::Builder}::ready]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.ready
  (self : circuit.Builder) (a : seed_engine.program.Wire) :
  Result Std.Usize
  := do
  seed_engine.program.Program.ready self.program a

/-- Trait implementation: [nunatak_cores::circuit::{impl nunatak_cores::circuit::Handle for T}]
    Source: 'nunatak-cores/src/circuit.rs' -/
@[reducible]
def _root_.nunatak_cores.circuit.Handle.Blanket {T : Type} (coremarkerCopyInst1 : core.marker.Copy
  T) : circuit.Handle T := {
  coremarkerCopyInst := coremarkerCopyInst1
}

/-- Trait implementation: [nunatak_cores::circuit::{impl nunatak_cores::circuit::Gates<seed_engine::program::Wire, seed_engine::program::Public> for nunatak_cores::circuit::Builder}]
    Source: 'nunatak-cores/src/circuit.rs' -/
@[reducible]
def _root_.nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic : circuit.Gates
  circuit.Builder seed_engine.program.Wire seed_engine.program.Public := {
  coremarkerCopyInst := seed_engine.program.Wire.Insts.CoreMarkerCopy
  HandleInst := circuit.Handle.Blanket
    seed_engine.program.Public.Insts.CoreMarkerCopy
  ready := circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.ready
  xor := circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.xor
  not := circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.not
  and := circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.and
  flip := circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.flip
  keep := circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic.keep
}

/-- [nunatak_cores::circuit::columns]: loop body 1:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.columns_loop0_loop0.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (words : Slice (alloc.vec.Vec Clause0_Bits))
  (terms : Slice (Std.Usize × Std.I32)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (column : alloc.vec.Vec Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Bits)) (C × (alloc.vec.Vec Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, column))
  | some t =>
    let (i1, _) ← Slice.index_usize terms t
    let v ← Slice.index_usize words i1
    let digit ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Bits)
        v i
    let (_, i2) ← Slice.index_usize terms t
    if i2 < 0#i32
    then
      let (digit1, c1) ← GatesInst.not c digit
      let column1 ← alloc.vec.Vec.push column digit1
      ok (cont (iter1, c1, column1))
    else
      let column1 ← alloc.vec.Vec.push column digit
      ok (cont (iter1, c, column1))

/-- [nunatak_cores::circuit::columns]: loop 1:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.columns_loop0_loop0
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (words : Slice (alloc.vec.Vec Clause0_Bits))
  (terms : Slice (Std.Usize × Std.I32)) (i : Std.Usize)
  (column : alloc.vec.Vec Clause0_Bits) :
  Result (C × (alloc.vec.Vec Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, column1) => circuit.columns_loop0_loop0.body GatesInst
      words terms i iter1 c1 column1)
    (iter, c, column)

/-- [nunatak_cores::circuit::columns]: loop body 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.columns_loop0.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (words : Slice (alloc.vec.Vec Clause0_Bits))
  (terms : Slice (Std.Usize × Std.I32)) (iter : core.ops.range.Range Std.Usize)
  (c : C) (out : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec Clause0_Bits))) ((alloc.vec.Vec (alloc.vec.Vec
    Clause0_Bits)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let i1 := Slice.len terms
    let (c1, column) ←
      circuit.columns_loop0_loop0 GatesInst { start := 0#usize, «end» := i1 } c
        words terms i (alloc.vec.Vec.new Clause0_Bits)
    let out1 ← alloc.vec.Vec.push out column
    ok (cont (iter1, c1, out1))

/-- [nunatak_cores::circuit::columns]: loop 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.columns_loop0
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (words : Slice (alloc.vec.Vec Clause0_Bits))
  (terms : Slice (Std.Usize × Std.I32))
  (out : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => circuit.columns_loop0.body GatesInst words terms
      iter1 c1 out1)
    (iter, c, out)

/-- [nunatak_cores::circuit::columns]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.columns
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (c : C)
  (words : Slice (alloc.vec.Vec Clause0_Bits))
  (terms : Slice (Std.Usize × Std.I32)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) × C)
  := do
  let v ← Slice.index_usize words 0#usize
  let i := alloc.vec.Vec.len v
  circuit.columns_loop0 GatesInst { start := 0#usize, «end» := i } c words
    terms (alloc.vec.Vec.new (alloc.vec.Vec Clause0_Bits))

/-- [nunatak_cores::circuit::lines]: loop body 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.lines_loop0.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (words : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec Clause0_Bits))) (C × (alloc.vec.Vec (alloc.vec.Vec
    Clause0_Bits))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, words))
  | some a =>
    let s := alloc.vec.Vec.deref words
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.I32))) v a
    let s1 := alloc.vec.Vec.deref v1
    let (all, c1) ← circuit.columns GatesInst c s s1
    let (word, c2) ← circuit.add GatesInst c1 all
    let words1 ← alloc.vec.Vec.push words word
    ok (cont (iter1, c2, words1))

/-- [nunatak_cores::circuit::lines]: loop 0:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.lines_loop0
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (words : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result (C × (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)))
  := do
  loop
    (fun (iter1, c1, words1) => circuit.lines_loop0.body GatesInst v iter1 c1
      words1)
    (iter, c, words)

/-- [nunatak_cores::circuit::lines]: loop body 3:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.lines_loop1_loop0_loop0.body
  {Clause0_Bits : Type}
  (further : Slice (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)))
  (r : Std.Usize) («from» : Std.Usize) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Clause0_Bits))) (alloc.vec.Vec (alloc.vec.Vec
    Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let i ← «from» + e
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Clause0_Bits)) all i
    let v1 ← Slice.index_usize further r
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Clause0_Bits)) v1 e
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Bits)
        v2 j
    let v3 ← alloc.vec.Vec.push v t
    let all1 := index_mut_back v3
    ok (cont (iter1, all1))

/-- [nunatak_cores::circuit::lines]: loop 3:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.lines_loop1_loop0_loop0
  {Clause0_Bits : Type} (iter : core.ops.range.Range Std.Usize)
  (further : Slice (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)))
  (r : Std.Usize) (all : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))
  («from» : Std.Usize) (e : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))
  := do
  loop
    (fun (iter1, all1) => circuit.lines_loop1_loop0_loop0.body further r «from»
      e iter1 all1)
    (iter, all)

/-- [nunatak_cores::circuit::lines]: loop body 2:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.lines_loop1_loop0.body
  {Clause0_Bits : Type}
  (further : Slice (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)))
  (r : Std.Usize) («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Clause0_Bits))) (alloc.vec.Vec (alloc.vec.Vec
    Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some e =>
    let v ← Slice.index_usize further r
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Clause0_Bits)) v e
    let i := alloc.vec.Vec.len v1
    let all1 ←
      circuit.lines_loop1_loop0_loop0 { start := 0#usize, «end» := i } further
        r all «from» e
    ok (cont (iter1, all1))

/-- [nunatak_cores::circuit::lines]: loop 2:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.lines_loop1_loop0
  {Clause0_Bits : Type} (iter : core.ops.range.Range Std.Usize)
  (further : Slice (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)))
  (r : Std.Usize) (all : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))
  («from» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))
  := do
  loop
    (fun (iter1, all1) => circuit.lines_loop1_loop0.body further r «from» iter1
      all1)
    (iter, all)

/-- [nunatak_cores::circuit::lines]: loop body 1:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.circuit.lines_loop1.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (words : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))
  (further : Slice (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec Clause0_Bits))) ((alloc.vec.Vec (alloc.vec.Vec
    Clause0_Bits)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some r =>
    let s := alloc.vec.Vec.deref words
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × Std.I32))) v r
    let s1 := alloc.vec.Vec.deref v1
    let (all, c1) ← circuit.columns GatesInst c s s1
    let i := alloc.vec.Vec.len all
    let v2 ← Slice.index_usize further r
    let i1 := alloc.vec.Vec.len v2
    let «from» ← i - i1
    let v3 ← Slice.index_usize further r
    let i2 := alloc.vec.Vec.len v3
    let all1 ←
      circuit.lines_loop1_loop0 { start := 0#usize, «end» := i2 } further r all
        «from»
    let (v4, c2) ← circuit.add GatesInst c1 all1
    let out1 ← alloc.vec.Vec.push out v4
    ok (cont (iter1, c2, out1))

/-- [nunatak_cores::circuit::lines]: loop 1:
    Source: 'nunatak-cores/src/circuit.rs' -/
@[rust_loop]
def _root_.nunatak_cores.circuit.lines_loop1
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32)))
  (words : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))
  (further : Slice (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)))
  (out : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => circuit.lines_loop1.body GatesInst v words
      further iter1 c1 out1)
    (iter, c, out)

/-- [nunatak_cores::circuit::lines]:
    Source: 'nunatak-cores/src/circuit.rs' -/
def _root_.nunatak_cores.circuit.lines
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type} (GatesInst :
  circuit.Gates C Clause0_Bits Clause0_Shown) (c : C) (chain : profile.Chain)
  (words : alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))
  (further : Slice (alloc.vec.Vec (alloc.vec.Vec Clause0_Bits))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Clause0_Bits)) × C)
  := do
  let i := alloc.vec.Vec.len chain.inner
  let (c1, words1) ←
    circuit.lines_loop0 GatesInst { start := 0#usize, «end» := i } c
      chain.inner words
  let i1 := alloc.vec.Vec.len chain.lines
  circuit.lines_loop1 GatesInst { start := 0#usize, «end» := i1 } c1
    chain.lines words1 further (alloc.vec.Vec.new (alloc.vec.Vec Clause0_Bits))

end nunatak_cores
