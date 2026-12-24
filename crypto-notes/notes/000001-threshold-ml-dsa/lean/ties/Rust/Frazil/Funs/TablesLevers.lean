-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.Tables
import Rust.Frazil.Funs.TablesDeeper
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::tables::levers::OWN]
    Source: 'frazil/src/tables/levers.rs' -/
@[global_simps, irreducible] def _root_.frazil.tables.levers.OWN : Std.Usize := 17#usize

/-- [frazil::tables::levers::GROUP]
    Source: 'frazil/src/tables/levers.rs' -/
@[global_simps, irreducible] def _root_.frazil.tables.levers.GROUP : Std.Usize := 64#usize

/-- [frazil::tables::levers::COINS]
    Source: 'frazil/src/tables/levers.rs' -/
@[global_simps, irreducible] def _root_.frazil.tables.levers.COINS : Std.Usize := 5#usize

/-- [frazil::tables::levers::tables]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.tables
  (row : profile.Row) (half : Bool) :
  Result (Array tables.levers.Deeper 2#usize)
  := do
  let b ← profile.Row.Insts.CoreCmpPartialEqRow.eq row profile.Row.Small
  if b
  then if half
       then tables.deeper.small_half
       else tables.deeper.small_whole
  else if half
       then tables.deeper.half
       else tables.deeper.whole

/-- [frazil::tables::levers::{frazil::tables::levers::Deeper}::width]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.Deeper.width
  (self : tables.levers.Deeper) : Result Std.Usize := do
  tables.Table.index self.cells

/-- [frazil::tables::levers::{frazil::tables::levers::Deeper}::split]: loop body 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.Deeper.split_loop.body
  (self : tables.levers.Deeper) (iter : core.ops.range.Range Std.Usize)
  (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← tables.levers.Deeper.width self
    let i1 ← i - 2#usize
    let i2 ← g <<< i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.own i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.halves g
    ok (cont (iter1, out || (i3 != i4)))

/-- [frazil::tables::levers::{frazil::tables::levers::Deeper}::split]: loop 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.Deeper.split_loop
  (iter : core.ops.range.Range Std.Usize) (self : tables.levers.Deeper)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => tables.levers.Deeper.split_loop.body self iter1 out1)
    (iter, out)

/-- [frazil::tables::levers::{frazil::tables::levers::Deeper}::split]:
    Source: 'frazil/src/tables/levers.rs' -/
@[reducible]
def _root_.frazil.tables.levers.Deeper.split
  (self : tables.levers.Deeper) : Result Bool := do
  tables.levers.Deeper.split_loop
    { start := 0#usize, «end» := tables.levers.OWN } self false

/-- [frazil::tables::levers::{frazil::tables::levers::Deeper}::own_bits]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.Deeper.own_bits
  (self : tables.levers.Deeper) : Result Std.Usize := do
  let i ← tables.levers.Deeper.width self
  let i1 ← i - 2#usize
  let i2 ← i1 + tables.levers.OWN
  let b ← tables.levers.Deeper.split self
  let i3 ← lift (UScalar.cast_fromBool .Usize b)
  i2 + i3

/-- [frazil::tables::levers::{frazil::tables::levers::Deeper}::coin_bits]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.Deeper.coin_bits
  (self : tables.levers.Deeper) : Result Std.Usize := do
  let i ← tables.levers.Deeper.width self
  let i1 ← i + self.cells.bits
  i1 - tables.levers.OWN

/-- [frazil::tables::levers::{frazil::tables::levers::Deeper}::gaps]: loop body 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.Deeper.gaps_loop.body
  (self : tables.levers.Deeper) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i1 ← tables.levers.Deeper.width self
    let i2 ← i1 - 2#usize
    let i3 ← g <<< i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.own i3
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.halves g
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← i6 >>> i
    let i8 ← lift (i7 &&& 1#u8)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        out g
    let i9 ← lift (UScalar.cast .U128 i8)
    let out1 := index_mut_back i9
    ok (cont (iter1, out1))

/-- [frazil::tables::levers::{frazil::tables::levers::Deeper}::gaps]: loop 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.Deeper.gaps_loop
  (iter : core.ops.range.Range Std.Usize) (self : tables.levers.Deeper)
  (i : Std.Usize) (out : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, out1) => tables.levers.Deeper.gaps_loop.body self i iter1
      out1)
    (iter, out)

/-- [frazil::tables::levers::{frazil::tables::levers::Deeper}::gaps]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.Deeper.gaps
  (self : tables.levers.Deeper) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  let i1 ← tables.levers.OWN + 1#usize
  let out ← alloc.vec.from_elem core.clone.CloneU128 0#u128 i1
  tables.levers.Deeper.gaps_loop
    { start := 0#usize, «end» := tables.levers.OWN } self i out

/-- [frazil::tables::levers::counted]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.counted
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (c : C)
  (t : (Clause0_Clause0_Bits × Clause0_Clause0_Bits × Clause0_Clause0_Bits))
  (i : Std.Usize) (g : Std.Usize) :
  Result (Clause0_Clause0_Bits × C)
  := do
  let (n, d, zero) := t
  let s ← lift (Array.to_slice (Array.make 2#usize [ n, d ]))
  let (stay, c1) ← LanesInst.GatesInst.sum c s false
  let i1 ← i + 1#usize
  if i1 < tables.levers.COINS
  then
    let i2 ← i + 1#usize
    let i3 ← g * i2
    let s1 ←
      lift (Array.to_slice
        (Array.make 2#usize [ (stay, 0#usize, i3), (zero, 0#usize, g) ]))
    let (low, c2) ← LanesInst.join c1 s1
    let i4 ← i + 1#usize
    let i5 ← g * i4
    let s2 ←
      lift (Array.to_slice
        (Array.make 2#usize [ (zero, 0#usize, g), (d, 0#usize, i5) ]))
    let (high, c3) ← LanesInst.join c2 s2
    let s3 ← lift (Array.to_slice (Array.make 2#usize [ low, high ]))
    LanesInst.GatesInst.sum c3 s3 false
  else
    let i2 ← tables.levers.COINS - 1#usize
    let i3 ← g * i2
    let s1 ←
      lift (Array.to_slice
        (Array.make 2#usize [ (zero, 0#usize, g), (d, 0#usize, i3) ]))
    let (high, c2) ← LanesInst.join c1 s1
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ stay, high ]))
    LanesInst.GatesInst.sum c2 s2 false

/-- [frazil::tables::levers::counter]: loop body 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.counter_loop.body
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits)
  (deep : Clause0_Clause0_Bits) (g : Std.Usize) (zero : Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Clause0_Bits) (n : Clause0_Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Clause0_Bits) × Clause0_Clause0_Bits) (C × (alloc.vec.Vec
    Clause0_Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out))
  | some i =>
    let i1 ← g * i
    if i < tables.levers.COINS
    then
      let i2 ← i + 1#usize
      let v ←
        alloc.vec.from_elem (BuiltinClone (Clause0_Clause0_Bits × Std.Usize ×
          Std.Usize)) (deep, i1, g) i2
      let s := alloc.vec.Vec.deref v
      let (here, c1) ← LanesInst.join c s
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ (here, n) ] : Array
          (Clause0_Clause0_Bits × Clause0_Clause0_Bits) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let (t, c2) ← LanesInst.GatesInst.keep c1 ret none
      let out1 ← alloc.vec.Vec.push out t
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          Clause0_Clause0_Bits) out1 i
      let (n1, c3) ← tables.levers.counted LanesInst c2 (n, t1, zero) i g
      ok (cont (iter1, c3, out1, n1))
    else
      let v ←
        alloc.vec.from_elem (BuiltinClone (Clause0_Clause0_Bits × Std.Usize ×
          Std.Usize)) (deep, i1, g) tables.levers.COINS
      let s := alloc.vec.Vec.deref v
      let (here, c1) ← LanesInst.join c s
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ (here, n) ] : Array
          (Clause0_Clause0_Bits × Clause0_Clause0_Bits) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let (t, c2) ← LanesInst.GatesInst.keep c1 ret none
      let out1 ← alloc.vec.Vec.push out t
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          Clause0_Clause0_Bits) out1 i
      let (n1, c3) ← tables.levers.counted LanesInst c2 (n, t1, zero) i g
      ok (cont (iter1, c3, out1, n1))

/-- [frazil::tables::levers::counter]: loop 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.counter_loop
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (deep : Clause0_Clause0_Bits)
  (g : Std.Usize) (zero : Clause0_Clause0_Bits)
  (out : alloc.vec.Vec Clause0_Clause0_Bits) (n : Clause0_Clause0_Bits) :
  Result (C × (alloc.vec.Vec Clause0_Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, out1, n1) => tables.levers.counter_loop.body LanesInst
      deep g zero iter1 c1 out1 n1)
    (iter, c, out, n)

/-- [frazil::tables::levers::counter]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.counter
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (c : C)
  (deep : Clause0_Clause0_Bits) (g : Std.Usize) :
  Result (((alloc.vec.Vec Clause0_Clause0_Bits) × Clause0_Clause0_Bits) × C)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ (deep, 0#usize, g) ]))
  let (first, c1) ← LanesInst.join c s
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ first, first ]))
  let (zero, c2) ← LanesInst.GatesInst.sum c1 s1 false
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ first, first ]))
  let (one, c3) ← LanesInst.GatesInst.sum c2 s2 true
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ first ] : Array
      Clause0_Clause0_Bits 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (n, c4) ← tables.levers.counted LanesInst c3 (one, first, zero) 0#usize g
  let (c5, out) ←
    tables.levers.counter_loop LanesInst
      { start := 1#usize, «end» := tables.levers.GROUP } c4 deep g zero ret n
  ok ((out, zero), c5)

/-- [frazil::tables::levers::takes]: loop body 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.takes_loop.body
  {Clause0_Clause0_Bits : Type} (zero : Clause0_Clause0_Bits) (j : Std.Usize)
  (g : Std.Usize) (d : Slice Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize)
  (runs : alloc.vec.Vec (Clause0_Clause0_Bits × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Clause0_Clause0_Bits × Std.Usize × Std.Usize))) (alloc.vec.Vec
    (Clause0_Clause0_Bits × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done runs)
  | some i =>
    if i < j
    then
      let runs1 ← alloc.vec.Vec.push runs (zero, 0#usize, g)
      ok (cont (iter1, runs1))
    else
      let t ← Slice.index_usize d i
      let i1 ← g * j
      let runs1 ← alloc.vec.Vec.push runs (t, i1, g)
      ok (cont (iter1, runs1))

/-- [frazil::tables::levers::takes]: loop 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.takes_loop
  {Clause0_Clause0_Bits : Type} (iter : core.ops.range.Range Std.Usize)
  (zero : Clause0_Clause0_Bits) (j : Std.Usize) (g : Std.Usize)
  (d : Slice Clause0_Clause0_Bits)
  (runs : alloc.vec.Vec (Clause0_Clause0_Bits × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Clause0_Clause0_Bits × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, runs1) => tables.levers.takes_loop.body zero j g d iter1
      runs1)
    (iter, runs)

/-- [frazil::tables::levers::takes]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.takes
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (c : C)
  (p : ((Slice Clause0_Clause0_Bits) × Clause0_Clause0_Bits)) (j : Std.Usize)
  (g : Std.Usize) :
  Result (Clause0_Clause0_Bits × C)
  := do
  let (d, zero) := p
  let runs :=
    alloc.vec.Vec.with_capacity (Clause0_Clause0_Bits × Std.Usize × Std.Usize)
      tables.levers.GROUP
  let runs1 ←
    tables.levers.takes_loop { start := 0#usize, «end» := tables.levers.GROUP }
      zero j g d runs
  let s := alloc.vec.Vec.deref runs1
  LanesInst.join c s

/-- [frazil::tables::levers::lent]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.lent
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (c : C)
  (bit : tables.Value Clause0_Clause0_Bits) (j : Std.Usize) (g : Std.Usize) :
  Result ((tables.Value Clause0_Clause0_Bits) × C)
  := do
  match bit with
  | tables.Value.Fixed _ => ok (bit, c)
  | tables.Value.Bits x =>
    let i ← g * j
    let a := Array.repeat 64#usize (x, i, g)
    let s ← lift (Array.to_slice a)
    let (t, c1) ← LanesInst.join c s
    ok (tables.Value.Bits t, c1)

/-- [frazil::tables::levers::picked]: loop body 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.picked_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (all : Slice Clause0_Bits) (pick : Slice Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (terms : tables.Terms Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (tables.Terms
    Clause0_Bits)) (C × (tables.Terms Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, terms))
  | some i =>
    let (first, c1) ← tables.function GatesInst c all 1#u128
    let t ← Slice.index_usize pick i
    let terms1 ←
      tables.Terms.add GatesInst.coremarkerCopyInst terms (tables.Value.Bits t)
        first
    ok (cont (iter1, c1, terms1))

/-- [frazil::tables::levers::picked]: loop 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.picked_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (all : Slice Clause0_Bits)
  (pick : Slice Clause0_Bits) (terms : tables.Terms Clause0_Bits) :
  Result (C × (tables.Terms Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, terms1) => tables.levers.picked_loop.body GatesInst all
      pick iter1 c1 terms1)
    (iter, c, terms)

/-- [frazil::tables::levers::picked]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.picked
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (all : Slice Clause0_Bits) (pick : Slice Clause0_Bits) :
  Result ((tables.Value Clause0_Bits) × C)
  := do
  let terms ← tables.Terms.new GatesInst.coremarkerCopyInst
  let i := Slice.len pick
  let (c1, terms1) ←
    tables.levers.picked_loop GatesInst { start := 0#usize, «end» := i } c all
      pick terms
  tables.Terms.end GatesInst.coremarkerCopyInst GatesInst terms1 c1

/-- [frazil::tables::levers::own_bit]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.own_bit
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (c : C)
  (p : (tables.levers.Deeper × Std.Usize)) (all : Slice Clause0_Clause0_Bits)
  (zeros : Slice Clause0_Clause0_Bits)
  (other : tables.Value Clause0_Clause0_Bits) :
  Result ((tables.Terms Clause0_Clause0_Bits) × C)
  := do
  let (table, i) := p
  let s := alloc.vec.Vec.deref table.own
  let i1 ← tables.levers.Deeper.width table
  let i2 ← i1 - 2#usize
  let forms ← tables.forms_of s tables.levers.OWN i2 i
  let gaps ← tables.levers.Deeper.gaps table i
  let forms1 ← alloc.vec.Vec.push forms 0#u128
  let s1 := alloc.vec.Vec.deref forms1
  let (terms, c1) ← tables.bit_of LanesInst.GatesInst c all zeros s1
  let s2 := alloc.vec.Vec.deref gaps
  let v ←
    tables.changes LanesInst.GatesInst.coremarkerCopyInst s2 zeros 0#usize
  let s3 := alloc.vec.Vec.deref v
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U128) gaps
      0#usize
  let (sum, c2) ← tables.total LanesInst.GatesInst c1 s3 (i3 = 1#u128)
  let terms1 ←
    tables.Terms.add LanesInst.GatesInst.coremarkerCopyInst terms other sum
  ok (terms1, c2)

/-- [frazil::tables::levers::shared]: loop body 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.shared_loop0.body
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (g : Std.Usize)
  (d : alloc.vec.Vec Clause0_Clause0_Bits) (zero : Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (taken : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Clause0_Bits)) (C × (alloc.vec.Vec Clause0_Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, taken))
  | some j =>
    let s := alloc.vec.Vec.deref d
    let (t, c1) ← tables.levers.takes LanesInst c (s, zero) j g
    let taken1 ← alloc.vec.Vec.push taken t
    ok (cont (iter1, c1, taken1))

/-- [frazil::tables::levers::shared]: loop 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.shared_loop0
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (g : Std.Usize)
  (d : alloc.vec.Vec Clause0_Clause0_Bits) (zero : Clause0_Clause0_Bits)
  (taken : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (C × (alloc.vec.Vec Clause0_Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, taken1) => tables.levers.shared_loop0.body LanesInst g d
      zero iter1 c1 taken1)
    (iter, c, taken)

/-- [frazil::tables::levers::shared]: loop body 2:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.shared_loop1_loop0.body
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (g : Std.Usize)
  (coins : alloc.vec.Vec (tables.Value Clause0_Clause0_Bits))
  (taken : alloc.vec.Vec Clause0_Clause0_Bits) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (terms : tables.Terms Clause0_Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (tables.Terms
    Clause0_Clause0_Bits)) (C × (tables.Terms Clause0_Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, terms))
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (tables.Value
        Clause0_Clause0_Bits)) coins i
    let (bit, c1) ← tables.levers.lent LanesInst c v j g
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Clause0_Bits) taken j
    let terms1 ←
      tables.Terms.add LanesInst.GatesInst.coremarkerCopyInst terms
        (tables.Value.Bits t) bit
    ok (cont (iter1, c1, terms1))

/-- [frazil::tables::levers::shared]: loop 2:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.shared_loop1_loop0
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (g : Std.Usize)
  (coins : alloc.vec.Vec (tables.Value Clause0_Clause0_Bits))
  (taken : alloc.vec.Vec Clause0_Clause0_Bits) (i : Std.Usize)
  (terms : tables.Terms Clause0_Clause0_Bits) :
  Result (C × (tables.Terms Clause0_Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, terms1) => tables.levers.shared_loop1_loop0.body LanesInst
      g coins taken i iter1 c1 terms1)
    (iter, c, terms)

/-- [frazil::tables::levers::shared]: loop body 1:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.shared_loop1.body
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U8) (t : tables.Table) (g : Std.Usize)
  (coins : alloc.vec.Vec (tables.Value Clause0_Clause0_Bits))
  (all : alloc.vec.Vec Clause0_Clause0_Bits)
  (zeros : alloc.vec.Vec Clause0_Clause0_Bits)
  (other : tables.Value Clause0_Clause0_Bits)
  (taken : alloc.vec.Vec Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (tables.Terms Clause0_Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (tables.Terms Clause0_Clause0_Bits))) ((alloc.vec.Vec (tables.Terms
    Clause0_Clause0_Bits)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let s := alloc.vec.Vec.deref all
    let s1 := alloc.vec.Vec.deref zeros
    let (terms, c1) ←
      tables.levers.own_bit LanesInst c
        ({ own := v, halves := v1, deep := v2, cells := t }, i) s s1 other
    let (c2, terms1) ←
      tables.levers.shared_loop1_loop0 LanesInst
        { start := 0#usize, «end» := tables.levers.COINS } c1 g coins taken i
        terms
    let out1 ← alloc.vec.Vec.push out terms1
    ok (cont (iter1, c2, out1))

/-- [frazil::tables::levers::shared]: loop 1:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.shared_loop1
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U8) (t : tables.Table)
  (g : Std.Usize) (coins : alloc.vec.Vec (tables.Value Clause0_Clause0_Bits))
  (all : alloc.vec.Vec Clause0_Clause0_Bits)
  (zeros : alloc.vec.Vec Clause0_Clause0_Bits)
  (other : tables.Value Clause0_Clause0_Bits)
  (taken : alloc.vec.Vec Clause0_Clause0_Bits)
  (out : alloc.vec.Vec (tables.Terms Clause0_Clause0_Bits)) :
  Result ((alloc.vec.Vec (tables.Terms Clause0_Clause0_Bits)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => tables.levers.shared_loop1.body LanesInst v v1 v2
      t g coins all zeros other taken iter1 c1 out1)
    (iter, c, out)

/-- [frazil::tables::levers::shared]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.shared
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (c : C)
  (table : tables.levers.Deeper)
  (p : ((Slice Clause0_Clause0_Bits) × (Slice Clause0_Clause0_Bits)))
  (g : Std.Usize) :
  Result ((alloc.vec.Vec (tables.Terms Clause0_Clause0_Bits)) × C)
  := do
  let (own, coins) := p
  let w ← tables.levers.Deeper.width table
  let s := alloc.vec.Vec.deref table.deep
  let i ← w - 1#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Clause0_Clause0_Bits) coins { «end» := i }
  let i1 ← w - 1#usize
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Clause0_Clause0_Bits)
      coins { start := i1 }
  let (terms, c1) ← tables.rows LanesInst.GatesInst c s s1 s2
  let (coins1, c2) ← tables.ends LanesInst.GatesInst c1 terms
  let i2 ← w - 2#usize
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Clause0_Clause0_Bits) own { «end» := i2 }
  let (all, c3) ← tables.products LanesInst.GatesInst c2 s3
  let i3 ← w - 2#usize
  let i4 ← w - 2#usize
  let i5 ← i4 + tables.levers.OWN
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Clause0_Clause0_Bits) own { start := i3, «end» := i5 }
  let (zeros, c4) ← tables.prefixes LanesInst.GatesInst c3 s4
  let s5 := alloc.vec.Vec.deref all
  let i6 ← w - 2#usize
  let i7 ← i6 + tables.levers.OWN
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Clause0_Clause0_Bits) own
      { start := i7 }
  let (other, c5) ← tables.levers.picked LanesInst.GatesInst c4 s5 s6
  let i8 ← tables.levers.OWN - 1#usize
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      Clause0_Clause0_Bits) zeros i8
  let ((d, zero), c6) ← tables.levers.counter LanesInst c5 t g
  let (c7, taken) ←
    tables.levers.shared_loop0 LanesInst
      { start := 0#usize, «end» := tables.levers.COINS } c6 g d zero
      (alloc.vec.Vec.new Clause0_Clause0_Bits)
  tables.levers.shared_loop1 LanesInst { start := 0#usize, «end» := w } c7
    table.own table.halves table.deep table.cells g coins1 all zeros other
    taken (alloc.vec.Vec.new (tables.Terms Clause0_Clause0_Bits))

/-- [frazil::tables::levers::carry]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.carry
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (a : Array Clause0_Bits 3#usize) :
  Result ((tables.Terms Clause0_Bits) × C)
  := do
  let x ← Array.index_usize a 0#usize
  let y ← Array.index_usize a 1#usize
  let z ← Array.index_usize a 2#usize
  let s ← lift (Array.to_slice (Array.make 2#usize [ x, z ]))
  let (t, c1) ← GatesInst.sum c s false
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ y, z ]))
  let (t1, c2) ← GatesInst.sum c1 s1 false
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (t, t1) ] : Array
      (Clause0_Bits × Clause0_Bits) 1#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let y2 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ z ] : Array Clause0_Bits
      1#usize))
  let ret1 := alloc.slice.Slice.into_vec y2
  ok ({ products := ret, linear := ret1, one := false }, c2)

/-- [frazil::tables::levers::column]: loop body 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.column_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (bits : Slice Clause0_Bits) (iter : core.ops.range.Range Std.Usize) 
  (c : C) (sum : Clause0_Bits)
  (out : alloc.vec.Vec (tables.Terms Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × Clause0_Bits ×
    (alloc.vec.Vec (tables.Terms Clause0_Bits))) (C × Clause0_Bits ×
    (alloc.vec.Vec (tables.Terms Clause0_Bits))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, sum, out))
  | some k =>
    let i ← 2#usize * k
    let i1 ← i + 1#usize
    let t ← Slice.index_usize bits i1
    let i2 ← 2#usize * k
    let i3 ← i2 + 2#usize
    let t1 ← Slice.index_usize bits i3
    let (t2, c1) ←
      tables.levers.carry GatesInst c (Array.make 3#usize [ sum, t, t1 ])
    let out1 ← alloc.vec.Vec.push out t2
    let s ← lift (Array.to_slice (Array.make 3#usize [ sum, t, t1 ]))
    let (sum1, c2) ← GatesInst.sum c1 s false
    ok (cont (iter1, c2, sum1, out1))

/-- [frazil::tables::levers::column]: loop 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.column_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (bits : Slice Clause0_Bits)
  (sum : Clause0_Bits) (out : alloc.vec.Vec (tables.Terms Clause0_Bits)) :
  Result (C × Clause0_Bits × (alloc.vec.Vec (tables.Terms Clause0_Bits)))
  := do
  loop
    (fun (iter1, c1, sum1, out1) => tables.levers.column_loop.body GatesInst
      bits iter1 c1 sum1 out1)
    (iter, c, sum, out)

/-- [frazil::tables::levers::column]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.column
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (bits : Slice Clause0_Bits) :
  Result ((Clause0_Bits × (alloc.vec.Vec (tables.Terms Clause0_Bits))) × C)
  := do
  let sum ← Slice.index_usize bits 0#usize
  let i := Slice.len bits
  let i1 ← i - 1#usize
  let i2 ← i1 / 2#usize
  let (c1, sum1, out) ←
    tables.levers.column_loop GatesInst { start := 0#usize, «end» := i2 } c
      bits sum (alloc.vec.Vec.new (tables.Terms Clause0_Bits))
  let i3 := Slice.len bits
  let b ← core.num.Usize.is_multiple_of i3 2#usize
  if b
  then
    let i4 := Slice.len bits
    let i5 ← i4 - 1#usize
    let t ← Slice.index_usize bits i5
    let t1 ← Array.index_usize (Array.make 2#usize [ sum1, t ]) 0#usize
    let t2 ← Array.index_usize (Array.make 2#usize [ sum1, t ]) 1#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (t1, t2) ] : Array
        (Clause0_Bits × Clause0_Bits) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let out1 ←
      alloc.vec.Vec.push out
        ({
           products := ret,
           linear := (alloc.vec.Vec.new Clause0_Bits),
           one := false
         } : tables.Terms Clause0_Bits)
    let s ← lift (Array.to_slice (Array.make 2#usize [ sum1, t ]))
    let (sum2, c2) ← GatesInst.sum c1 s false
    ok ((sum2, out1), c2)
  else ok ((sum1, out), c1)

/-- [frazil::tables::levers::kept]: loop body 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.kept_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (terms : alloc.vec.Vec (tables.Terms Clause0_Bits))
  (out : alloc.vec.Vec Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (tables.Terms Clause0_Bits)) × (alloc.vec.Vec Clause0_Bits))
    ((alloc.vec.Vec Clause0_Bits) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let (t, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (tables.Terms Clause0_Bits)) terms i
    let t1 ← tables.Terms.new GatesInst.coremarkerCopyInst
    let (t2, t3) := core.mem.replace t t1
    let ((products, linear), c1) ←
      tables.Terms.form GatesInst.coremarkerCopyInst GatesInst t2 c none
    let (t4, c2) ← GatesInst.keep c1 products linear
    let out1 ← alloc.vec.Vec.push out t4
    let terms1 := index_mut_back t3
    ok (cont (iter1, c2, terms1, out1))

/-- [frazil::tables::levers::kept]: loop 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.kept_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (terms : alloc.vec.Vec (tables.Terms Clause0_Bits))
  (out : alloc.vec.Vec Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  loop
    (fun (iter1, c1, terms1, out1) => tables.levers.kept_loop.body GatesInst
      iter1 c1 terms1 out1)
    (iter, c, terms, out)

/-- [frazil::tables::levers::kept]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.kept
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (terms : alloc.vec.Vec (tables.Terms Clause0_Bits)) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  let i := alloc.vec.Vec.len terms
  let i1 ← i + 1#usize
  let out := alloc.vec.Vec.with_capacity Clause0_Bits i1
  let i2 := alloc.vec.Vec.len terms
  tables.levers.kept_loop GatesInst { start := 0#usize, «end» := i2 } c terms
    out

/-- [frazil::tables::levers::add]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.add
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (c : C)
  (bits : alloc.vec.Vec Clause0_Clause0_Bits) (x : Clause0_Clause0_Bits)
  (shown : alloc.vec.Vec Clause0_Shown) :
  Result ((alloc.vec.Vec Clause0_Clause0_Bits) × C × (alloc.vec.Vec
    Clause0_Shown))
  := do
  let i := alloc.vec.Vec.len bits
  let i1 ← i % 2#usize
  let (bits1, last) ←
    if i1 = 1#usize
    then ok (bits, true)
    else do
         let bits2 ← alloc.vec.Vec.push bits x
         ok (bits2, false)
  let s := alloc.vec.Vec.deref bits1
  let ((sum, carries), c1) ← tables.levers.column LanesInst.GatesInst c s
  let (out, c2) ← tables.levers.kept LanesInst.GatesInst c1 carries
  let (c3, sum1) ←
    if last
    then
      do
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ sum, x ]))
      let (sum2, c4) ← LanesInst.GatesInst.sum c2 s1 false
      ok (c4, sum2)
    else ok (c2, sum)
  let (reply, c4) ← LanesInst.«open» c3 sum1
  let (c5, out1) ←
    if last
    then
      do
      let (met, c6) ← LanesInst.times c4 x reply
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ x, met ]))
      let (t, c7) ← LanesInst.GatesInst.sum c6 s1 false
      let out2 ← alloc.vec.Vec.push out t
      ok (c7, out2)
    else ok (c4, out)
  let shown1 ← alloc.vec.Vec.push shown reply
  ok (out1, c5, shown1)

/-- [frazil::tables::levers::adders]: loop body 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.levers.adders_loop.body
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits)
  (x : Slice Clause0_Clause0_Bits) (pieces : Slice Clause0_Clause0_Bits)
  (sets : Std.Usize) (iter : core.ops.range.Range Std.Usize) (c : C)
  (up : alloc.vec.Vec Clause0_Clause0_Bits)
  (shown : alloc.vec.Vec Clause0_Shown) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Clause0_Bits) × (alloc.vec.Vec Clause0_Shown)) (C × (alloc.vec.Vec
    Clause0_Clause0_Bits) × (alloc.vec.Vec Clause0_Shown)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, up, shown))
  | some i =>
    let i1 ← sets * i
    let i2 ← i + 1#usize
    let i3 ← sets * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_Clause0_Bits) pieces { start := i1, «end» := i3 }
    let bits ←
      alloc.slice.Slice.to_vec LanesInst.GatesInst.coremarkerCopyInst.cloneInst
        s
    let s1 := alloc.vec.Vec.deref up
    let bits1 ←
      alloc.vec.Vec.extend_from_slice
        LanesInst.GatesInst.coremarkerCopyInst.cloneInst bits s1
    let t ← Slice.index_usize x i
    let (up1, c1, shown1) ← tables.levers.add LanesInst c bits1 t shown
    ok (cont (iter1, c1, up1, shown1))

/-- [frazil::tables::levers::adders]: loop 0:
    Source: 'frazil/src/tables/levers.rs' -/
@[rust_loop]
def _root_.frazil.tables.levers.adders_loop
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (x : Slice Clause0_Clause0_Bits) (pieces : Slice Clause0_Clause0_Bits)
  (up : alloc.vec.Vec Clause0_Clause0_Bits) (sets : Std.Usize)
  (shown : alloc.vec.Vec Clause0_Shown) :
  Result (C × (alloc.vec.Vec Clause0_Clause0_Bits) × (alloc.vec.Vec
    Clause0_Shown))
  := do
  loop
    (fun (iter1, c1, up1, shown1) => tables.levers.adders_loop.body LanesInst x
      pieces sets iter1 c1 up1 shown1)
    (iter, c, up, shown)

/-- [frazil::tables::levers::adders]:
    Source: 'frazil/src/tables/levers.rs' -/
def _root_.frazil.tables.levers.adders
  {C : Type} {Clause0_Shown : Type} {Clause0_Clause0_Bits : Type} (LanesInst :
  tables.levers.Lanes C Clause0_Shown Clause0_Clause0_Bits) (c : C)
  (x : Slice Clause0_Clause0_Bits) (pieces : Slice Clause0_Clause0_Bits)
  (up : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (((alloc.vec.Vec Clause0_Shown) × (alloc.vec.Vec (tables.Terms
    Clause0_Clause0_Bits))) × C)
  := do
  let i := Slice.len pieces
  let i1 := Slice.len x
  let sets ← i / i1
  let i2 := Slice.len x
  let shown := alloc.vec.Vec.with_capacity Clause0_Shown i2
  let i3 := Slice.len x
  let (c1, up1, shown1) ←
    tables.levers.adders_loop LanesInst { start := 0#usize, «end» := i3 } c x
      pieces up sets shown
  let s := alloc.vec.Vec.deref up1
  let ((sum, carries), c2) ← tables.levers.column LanesInst.GatesInst c1 s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ sum ] : Array
      Clause0_Clause0_Bits 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let y1 ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [
         {
           products :=
             (alloc.vec.Vec.new (Clause0_Clause0_Bits × Clause0_Clause0_Bits)),
           linear := ret,
           one := false
         }
         ] : Array (tables.Terms Clause0_Clause0_Bits) 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let (ret2, _) ← alloc.vec.Vec.append Global ret1 carries
  ok ((shown1, ret2), c2)

end frazil
