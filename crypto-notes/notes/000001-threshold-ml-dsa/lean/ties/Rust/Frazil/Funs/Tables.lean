-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.TablesData
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::tables::{frazil::tables::Table}::index]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.Table.index (self : tables.Table) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.cells
  let i1 ← core.num.Usize.trailing_zeros i
  ok (UScalar.cast .Usize i1)

/-- [frazil::tables::named]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.named_loop.body
  {B : Type} (all : Slice B) (form : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec B))
    (alloc.vec.Vec B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← form >>> a
    let i1 ← lift (i &&& 1#u128)
    if i1 = 1#u128
    then
      let t ← Slice.index_usize all a
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil::tables::named]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.named_loop
  {B : Type} (iter : core.ops.range.Range Std.Usize) (all : Slice B)
  (form : Std.U128) (out : alloc.vec.Vec B) :
  Result (alloc.vec.Vec B)
  := do
  loop
    (fun (iter1, out1) => tables.named_loop.body all form iter1 out1)
    (iter, out)

/-- [frazil::tables::named]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.named
  {B : Type} (coremarkerCopyInst : core.marker.Copy B) (all : Slice B)
  (form : Std.U128) :
  Result (alloc.vec.Vec B)
  := do
  let i := Slice.len all
  tables.named_loop { start := 1#usize, «end» := i } all form
    (alloc.vec.Vec.new B)

/-- [frazil::tables::normal]: loop body 1:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.normal_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← j >>> i
    let i2 ← lift (i1 &&& 1#usize)
    if i2 = 1#usize
    then
      let i3 ← 1#usize <<< i
      let i4 ← lift (j ^^^ i3)
      let i5 ← out >>> i4
      let i6 ← lift (i5 &&& 1#u128)
      let i7 ← i6 <<< j
      let out1 ← lift (out ^^^ i7)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil::tables::normal]: loop 1:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.normal_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Std.U128) (i : Std.Usize) :
  Result Std.U128
  := do
  loop
    (fun (iter1, out1) => tables.normal_loop0_loop0.body i iter1 out1)
    (iter, out)

/-- [frazil::tables::normal]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.normal_loop0.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 1#usize <<< n
    let out1 ←
      tables.normal_loop0_loop0 { start := 0#usize, «end» := i1 } out i
    ok (cont (iter1, out1))

/-- [frazil::tables::normal]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.normal_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (out : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, out1) => tables.normal_loop0.body n iter1 out1)
    (iter, out)

/-- [frazil::tables::normal]:
    Source: 'frazil/src/tables.rs' -/
@[reducible]
def _root_.frazil.tables.normal (table : Std.U128) (n : Std.Usize) : Result Std.U128 := do
  tables.normal_loop0 { start := 0#usize, «end» := n } n table

/-- [frazil::tables::total]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.total
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (parts : Slice Clause0_Bits) (one : Bool) :
  Result ((tables.Value Clause0_Bits) × C)
  := do
  let b ← core.slice.Slice.is_empty parts
  if b
  then ok (tables.Value.Fixed one, c)
  else let (t, c1) ← GatesInst.sum c parts one
       ok (tables.Value.Bits t, c1)

/-- [frazil::tables::function]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.function
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (all : Slice Clause0_Bits) (table : Std.U128) :
  Result ((tables.Value Clause0_Bits) × C)
  := do
  let i := Slice.len all
  let i1 ← core.num.Usize.trailing_zeros i
  let i2 ← lift (UScalar.cast .Usize i1)
  let form ← tables.normal table i2
  let v ← tables.named GatesInst.coremarkerCopyInst all form
  let s := alloc.vec.Vec.deref v
  let i3 ← lift (form &&& 1#u128)
  tables.total GatesInst c s (i3 = 1#u128)

/-- [frazil::tables::{frazil::tables::Terms<B>}::form]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.Terms.form
  {B : Type} {C : Type} (coremarkerCopyInst : core.marker.Copy B) (GatesInst :
  tables.Gates C B) (self : tables.Terms B) (c : C) (further : Option B) :
  Result (((alloc.vec.Vec (B × B)) × (Option B)) × C)
  := do
  let self1 ←
    match further with
    | none => ok self
    | some x =>
      do
      let v ← alloc.vec.Vec.push self.linear x
      ok { self with linear := v }
  let b ← alloc.vec.Vec.is_empty Global self1.linear
  let (v, b1) ←
    if b
    then
      if self1.one
      then
        do
        let (t, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (B × B))
            self1.products 0#usize
        let (t1, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (B × B))
            self1.products 0#usize
        let y ←
          lift (Std.Array.to_slice (Array.make 2#usize [ t, t1 ] : Array B
            2#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (ret, true)
      else ok (self1.linear, false)
    else ok (self1.linear, self1.one)
  let b2 ← alloc.vec.Vec.is_empty Global v
  if b2
  then ok ((self1.products, none), c)
  else
    let s := alloc.vec.Vec.deref v
    let (t, c1) ← GatesInst.sum c s b1
    ok ((self1.products, some t), c1)

/-- [frazil::tables::{frazil::tables::Terms<B>}::end]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.Terms.end
  {B : Type} {C : Type} (coremarkerCopyInst : core.marker.Copy B) (GatesInst :
  tables.Gates C B) (self : tables.Terms B) (c : C) :
  Result ((tables.Value B) × C)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.products
  if b
  then
    let s := alloc.vec.Vec.deref self.linear
    tables.total GatesInst c s self.one
  else
    let ((products, linear), c1) ←
      tables.Terms.form coremarkerCopyInst GatesInst self c none
    let (t, c2) ← GatesInst.keep c1 products linear
    ok (tables.Value.Bits t, c2)

/-- [frazil::tables::{frazil::tables::Terms<B>}::add]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.Terms.add
  {B : Type} (coremarkerCopyInst : core.marker.Copy B) (self : tables.Terms B)
  (a : tables.Value B) (b : tables.Value B) :
  Result (tables.Terms B)
  := do
  match a with
  | tables.Value.Fixed x =>
    match b with
    | tables.Value.Fixed y => ok { self with one := (self.one ^^ (x && y)) }
    | tables.Value.Bits x1 =>
      if x
      then
        let v ← alloc.vec.Vec.push self.linear x1
        ok { self with linear := v }
      else ok self
  | tables.Value.Bits x =>
    match b with
    | tables.Value.Fixed b1 =>
      if b1
      then
        let v ← alloc.vec.Vec.push self.linear x
        ok { self with linear := v }
      else ok self
    | tables.Value.Bits y =>
      let v ← alloc.vec.Vec.push self.products (x, y)
      ok { self with products := v }

/-- [frazil::tables::{frazil::tables::Terms<B>}::new]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.Terms.new
  {B : Type} (coremarkerCopyInst : core.marker.Copy B) :
  Result (tables.Terms B)
  := do
  ok
    {
      products := (alloc.vec.Vec.new (B × B)),
      linear := (alloc.vec.Vec.new B),
      one := false
    }

/-- [frazil::tables::monomial]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.monomial
  {B : Type} (coremarkerCopyInst : core.marker.Copy B) (all : Slice B)
  (a : Std.Usize) :
  Result (tables.Value B)
  := do
  if a = 0#usize
  then ok (tables.Value.Fixed true)
  else let t ← Slice.index_usize all a
       ok (tables.Value.Bits t)

/-- [frazil::tables::changes]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.changes_loop.body
  {B : Type} (forms : Slice Std.U128) (zeros : Slice B) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec B))
    (alloc.vec.Vec B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← Slice.index_usize forms g
    let i1 ← g + 1#usize
    let i2 ← Slice.index_usize forms i1
    let i3 ← lift (i ^^^ i2)
    let i4 ← i3 >>> a
    let i5 ← lift (i4 &&& 1#u128)
    if i5 = 1#u128
    then
      let t ← Slice.index_usize zeros g
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil::tables::changes]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.changes_loop
  {B : Type} (iter : core.ops.range.Range Std.Usize) (forms : Slice Std.U128)
  (zeros : Slice B) (a : Std.Usize) (out : alloc.vec.Vec B) :
  Result (alloc.vec.Vec B)
  := do
  loop
    (fun (iter1, out1) => tables.changes_loop.body forms zeros a iter1 out1)
    (iter, out)

/-- [frazil::tables::changes]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.changes
  {B : Type} (coremarkerCopyInst : core.marker.Copy B) (forms : Slice Std.U128)
  (zeros : Slice B) (a : Std.Usize) :
  Result (alloc.vec.Vec B)
  := do
  let i := Slice.len zeros
  tables.changes_loop { start := 0#usize, «end» := i } forms zeros a
    (alloc.vec.Vec.new B)

/-- [frazil::tables::bit_of]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.bit_of_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (all : Slice Clause0_Bits) (zeros : Slice Clause0_Bits)
  (forms : Slice Std.U128) (iter : core.ops.range.Range Std.Usize) (c : C)
  (terms : tables.Terms Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (tables.Terms
    Clause0_Bits)) ((tables.Terms Clause0_Bits) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (terms, c))
  | some a =>
    let v ← tables.changes GatesInst.coremarkerCopyInst forms zeros a
    let s := alloc.vec.Vec.deref v
    let i ← Slice.index_usize forms 0#usize
    let i1 ← i >>> a
    let i2 ← lift (i1 &&& 1#u128)
    let (sum, c1) ← tables.total GatesInst c s (i2 = 1#u128)
    let v1 ← tables.monomial GatesInst.coremarkerCopyInst all a
    let terms1 ← tables.Terms.add GatesInst.coremarkerCopyInst terms v1 sum
    ok (cont (iter1, c1, terms1))

/-- [frazil::tables::bit_of]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.bit_of_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (all : Slice Clause0_Bits)
  (zeros : Slice Clause0_Bits) (forms : Slice Std.U128)
  (terms : tables.Terms Clause0_Bits) :
  Result ((tables.Terms Clause0_Bits) × C)
  := do
  loop
    (fun (iter1, c1, terms1) => tables.bit_of_loop.body GatesInst all zeros
      forms iter1 c1 terms1)
    (iter, c, terms)

/-- [frazil::tables::bit_of]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.bit_of
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (all : Slice Clause0_Bits) (zeros : Slice Clause0_Bits)
  (forms : Slice Std.U128) :
  Result ((tables.Terms Clause0_Bits) × C)
  := do
  let terms ← tables.Terms.new GatesInst.coremarkerCopyInst
  let i := Slice.len all
  tables.bit_of_loop GatesInst { start := 0#usize, «end» := i } c all zeros
    forms terms

/-- [frazil::tables::form_of]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.form_of_loop.body
  (row : Slice Std.U8) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (table : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some j =>
    let i1 ← Slice.index_usize row j
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u8)
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i4 <<< j
    let table1 ← lift (table ||| i5)
    ok (cont (iter1, table1))

/-- [frazil::tables::form_of]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.form_of_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U8) (i : Std.Usize)
  (table : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, table1) => tables.form_of_loop.body row i iter1 table1)
    (iter, table)

/-- [frazil::tables::form_of]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.form_of
  (row : Slice Std.U8) (n : Std.Usize) (i : Std.Usize) : Result Std.U128 := do
  let i1 := Slice.len row
  let table ←
    tables.form_of_loop { start := 0#usize, «end» := i1 } row i 0#u128
  tables.normal table n

/-- [frazil::tables::forms_of]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.forms_of_loop.body
  (rows : Slice Std.U8) (n : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i1 ← g <<< n
    let i2 ← g + 1#usize
    let i3 ← i2 <<< n
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) rows { start := i1, «end» := i3 }
    let i4 ← tables.form_of s n i
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [frazil::tables::forms_of]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.forms_of_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U8) (n : Std.Usize)
  (i : Std.Usize) (out : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, out1) => tables.forms_of_loop.body rows n i iter1 out1)
    (iter, out)

/-- [frazil::tables::forms_of]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.forms_of
  (rows : Slice Std.U8) (count : Std.Usize) (n : Std.Usize) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U128 count
  tables.forms_of_loop { start := 0#usize, «end» := count } rows n i out

/-- [frazil::tables::ends]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.ends_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (terms : alloc.vec.Vec (tables.Terms Clause0_Bits))
  (out : alloc.vec.Vec (tables.Value Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (tables.Terms Clause0_Bits)) × (alloc.vec.Vec (tables.Value Clause0_Bits)))
    ((alloc.vec.Vec (tables.Value Clause0_Bits)) × C))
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
    let (v, c1) ← tables.Terms.end GatesInst.coremarkerCopyInst GatesInst t2 c
    let out1 ← alloc.vec.Vec.push out v
    let terms1 := index_mut_back t3
    ok (cont (iter1, c1, terms1, out1))

/-- [frazil::tables::ends]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.ends_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (terms : alloc.vec.Vec (tables.Terms Clause0_Bits))
  (out : alloc.vec.Vec (tables.Value Clause0_Bits)) :
  Result ((alloc.vec.Vec (tables.Value Clause0_Bits)) × C)
  := do
  loop
    (fun (iter1, c1, terms1, out1) => tables.ends_loop.body GatesInst iter1 c1
      terms1 out1)
    (iter, c, terms, out)

/-- [frazil::tables::ends]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.ends
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (terms : alloc.vec.Vec (tables.Terms Clause0_Bits)) :
  Result ((alloc.vec.Vec (tables.Value Clause0_Bits)) × C)
  := do
  let i := alloc.vec.Vec.len terms
  let out := alloc.vec.Vec.with_capacity (tables.Value Clause0_Bits) i
  let i1 := alloc.vec.Vec.len terms
  tables.ends_loop GatesInst { start := 0#usize, «end» := i1 } c terms out

/-- [frazil::tables::prefixes]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.prefixes_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (fair : Slice Clause0_Bits) (iter : core.ops.range.Range Std.Usize) 
  (c : C) (out : alloc.vec.Vec Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Bits)) ((alloc.vec.Vec Clause0_Bits) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let i1 ← i + 1#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_Bits) fair { start := i, «end» := i1 }
    let (next, c1) ← GatesInst.sum c s true
    let i2 ← i - 1#usize
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Bits)
        out i2
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (t, next) ] : Array
        (Clause0_Bits × Clause0_Bits) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (t1, c2) ← GatesInst.keep c1 ret none
    let out1 ← alloc.vec.Vec.push out t1
    ok (cont (iter1, c2, out1))

/-- [frazil::tables::prefixes]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.prefixes_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (fair : Slice Clause0_Bits)
  (out : alloc.vec.Vec Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  loop
    (fun (iter1, c1, out1) => tables.prefixes_loop.body GatesInst fair iter1 c1
      out1)
    (iter, c, out)

/-- [frazil::tables::prefixes]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.prefixes
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (fair : Slice Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Clause0_Bits) fair { «end» := 1#usize }
  let (t, c1) ← GatesInst.sum c s true
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ t ] : Array Clause0_Bits
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len fair
  tables.prefixes_loop GatesInst { start := 1#usize, «end» := i } c1 fair ret

/-- [frazil::tables::upper]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.upper_loop.body
  (iter : core.ops.range.Range Std.Usize) (high : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some _ =>
    let i ← high - 1#usize
    let high1 ← lift (high &&& i)
    ok (cont (iter1, high1))

/-- [frazil::tables::upper]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.upper_loop
  (iter : core.ops.range.Range Std.Usize) (high : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, high1) => tables.upper_loop.body iter1 high1)
    (iter, high)

/-- [frazil::tables::upper]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.upper (a : Std.Usize) : Result Std.Usize := do
  let i ← lift (UScalar.cast .U32 a)
  let i1 ← core.num.U32.count_ones i
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← core.num.Usize.next_power_of_two i2
  let i4 ← i3 / 2#usize
  tables.upper_loop { start := 0#usize, «end» := i4 } a

/-- [frazil::tables::product]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.product
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (bits : Slice Clause0_Bits) (before : Slice Clause0_Bits)
  (a : Std.Usize) :
  Result (Clause0_Bits × C)
  := do
  let high ← tables.upper a
  if high = a
  then
    let i ← core.num.Usize.trailing_zeros a
    let i1 ← lift (UScalar.cast .Usize i)
    let t ← Slice.index_usize bits i1
    ok (t, c)
  else
    let i ← lift (a ^^^ high)
    let t ← Slice.index_usize before i
    let t1 ← Slice.index_usize before high
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (t, t1) ] : Array
        (Clause0_Bits × Clause0_Bits) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    GatesInst.keep c ret none

/-- [frazil::tables::products]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.products_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (bits : Slice Clause0_Bits) (iter : core.ops.range.Range Std.Usize) 
  (c : C) (out : alloc.vec.Vec Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Bits)) ((alloc.vec.Vec Clause0_Bits) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some a =>
    let s := alloc.vec.Vec.deref out
    let (next, c1) ← tables.product GatesInst c bits s a
    let out1 ← alloc.vec.Vec.push out next
    ok (cont (iter1, c1, out1))

/-- [frazil::tables::products]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.products_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (bits : Slice Clause0_Bits)
  (out : alloc.vec.Vec Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  loop
    (fun (iter1, c1, out1) => tables.products_loop.body GatesInst bits iter1 c1
      out1)
    (iter, c, out)

/-- [frazil::tables::products]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.products
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (bits : Slice Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  let t ← Slice.index_usize bits 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ t ] : Array Clause0_Bits
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len bits
  let i1 ← 1#usize <<< i
  tables.products_loop GatesInst { start := 1#usize, «end» := i1 } c bits ret

/-- [frazil::tables::rows]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.rows_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (rows : Slice Std.U8) (index : Slice Clause0_Bits)
  (fair : Slice Clause0_Bits) (all : alloc.vec.Vec Clause0_Bits)
  (zeros : alloc.vec.Vec Clause0_Bits) (iter : core.ops.range.Range Std.Usize)
  (c : C) (out : alloc.vec.Vec (tables.Terms Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (tables.Terms Clause0_Bits))) ((alloc.vec.Vec (tables.Terms Clause0_Bits))
    × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let i1 := Slice.len fair
    let i2 ← i1 + 1#usize
    let i3 := Slice.len index
    let forms ← tables.forms_of rows i2 i3 i
    let s := alloc.vec.Vec.deref all
    let s1 := alloc.vec.Vec.deref zeros
    let s2 := alloc.vec.Vec.deref forms
    let (t, c1) ← tables.bit_of GatesInst c s s1 s2
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, c1, out1))

/-- [frazil::tables::rows]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.rows_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (rows : Slice Std.U8)
  (index : Slice Clause0_Bits) (fair : Slice Clause0_Bits)
  (all : alloc.vec.Vec Clause0_Bits) (zeros : alloc.vec.Vec Clause0_Bits)
  (out : alloc.vec.Vec (tables.Terms Clause0_Bits)) :
  Result ((alloc.vec.Vec (tables.Terms Clause0_Bits)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => tables.rows_loop.body GatesInst rows index fair
      all zeros iter1 c1 out1)
    (iter, c, out)

/-- [frazil::tables::rows]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.rows
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (rows : Slice Std.U8) (index : Slice Clause0_Bits)
  (fair : Slice Clause0_Bits) :
  Result ((alloc.vec.Vec (tables.Terms Clause0_Bits)) × C)
  := do
  let (all, c1) ← tables.products GatesInst c index
  let (zeros, c2) ← tables.prefixes GatesInst c1 fair
  let i := Slice.len index
  let i1 ← i + 1#usize
  tables.rows_loop GatesInst { start := 0#usize, «end» := i1 } c2 rows index
    fair all zeros (alloc.vec.Vec.new (tables.Terms Clause0_Bits))

/-- [frazil::tables::constants]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.constants (row : profile.Row) : Result tables.Constants := do
  match row with
  | profile.Row.Three => tables.data.three
  | profile.Row.Two => tables.data.two
  | profile.Row.Small => tables.data.small

/-- [frazil::tables::Gates::last]:
    Source: 'frazil/src/tables.rs' -/
@[trait_default]
def _root_.frazil.tables.Gates.last.default
  {Self : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates Self
  Clause0_Bits) (self : Self)
  (products : alloc.vec.Vec (Clause0_Bits × Clause0_Bits))
  (linear : Option Clause0_Bits) :
  Result (Clause0_Bits × Self)
  := do
  GatesInst.keep self products linear

/-- [frazil::tables::{impl core::clone::Clone for frazil::tables::Value<B>}::clone]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.Value.Insts.CoreCloneClone.clone
  {B : Type} (corecloneCloneInst : core.clone.Clone B) (self : tables.Value B)
  :
  Result (tables.Value B)
  := do
  match self with
  | tables.Value.Fixed __self_0 =>
    let b ← lift (core.clone.impls.CloneBool.clone __self_0)
    ok (tables.Value.Fixed b)
  | tables.Value.Bits __self_0 =>
    let t ← corecloneCloneInst.clone __self_0
    ok (tables.Value.Bits t)

/-- Trait implementation: [frazil::tables::{impl core::clone::Clone for frazil::tables::Value<B>}]
    Source: 'frazil/src/tables.rs' -/
@[reducible]
def _root_.frazil.tables.Value.Insts.CoreCloneClone {B : Type} (corecloneCloneInst :
  core.clone.Clone B) : core.clone.Clone (tables.Value B) := {
  clone := tables.Value.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [frazil::tables::{impl core::marker::Copy for frazil::tables::Value<B>}]
    Source: 'frazil/src/tables.rs' -/
@[reducible]
def _root_.frazil.tables.Value.Insts.CoreMarkerCopy {B : Type} (coremarkerCopyInst :
  core.marker.Copy B) : core.marker.Copy (tables.Value B) := {
  cloneInst := tables.Value.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- [frazil::tables::groups]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.groups_loop.body
  (out : alloc.vec.Vec Std.Usize) (left : Std.Usize) (size : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize)
    (alloc.vec.Vec Std.Usize))
  := do
  if left > 0#usize
  then
    let next ← if left < size
               then ok left
               else ok size
    let out1 ← alloc.vec.Vec.push out next
    let left1 ← left - next
    let size1 ← size + 1#usize
    ok (cont (out1, left1, size1))
  else ok (done out)

/-- [frazil::tables::groups]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.groups_loop
  (out : alloc.vec.Vec Std.Usize) (left : Std.Usize) (size : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (out1, left1, size1) => tables.groups_loop.body out1 left1 size1)
    (out, left, size)

/-- [frazil::tables::groups]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.groups
  (table : tables.Table) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← tables.Table.index table
  let i1 ← core.num.Usize.next_power_of_two i
  let i2 ← core.num.Usize.trailing_zeros i1
  let i3 ← lift (UScalar.cast .Usize i2)
  let size ← i3 + 1#usize
  tables.groups_loop (alloc.vec.Vec.new Std.Usize) table.bits size

/-- [frazil::tables::thresholds]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.thresholds_loop.body
  (v : alloc.vec.Vec (Std.U64 × Std.U8)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.U8)) v j
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i4 <<< j
    let out1 ← lift (out ||| i5)
    ok (cont (iter1, out1))

/-- [frazil::tables::thresholds]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.thresholds_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U64 × Std.U8)) (i : Std.Usize) (out : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, out1) => tables.thresholds_loop.body v i iter1 out1)
    (iter, out)

/-- [frazil::tables::thresholds]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.thresholds
  (table : tables.Table) (i : Std.Usize) : Result Std.U128 := do
  let i1 := alloc.vec.Vec.len table.cells
  tables.thresholds_loop { start := 0#usize, «end» := i1 } table.cells i 0#u128

/-- [frazil::tables::first]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.first
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (fair : Slice Clause0_Bits) (zeros : Slice Clause0_Bits)
  (i : Std.Usize) :
  Result (Clause0_Bits × C)
  := do
  if i = 0#usize
  then let t ← Slice.index_usize fair 0#usize
       ok (t, c)
  else
    let i1 ← i - 1#usize
    let i2 ← i + 1#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_Bits) zeros { start := i1, «end» := i2 }
    GatesInst.sum c s false

/-- [frazil::tables::group]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.group_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (top : Std.Usize) (all : Slice Clause0_Bits) (fair : Slice Clause0_Bits)
  (table : tables.Table) (zeros : alloc.vec.Vec Clause0_Bits)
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
    let s := alloc.vec.Vec.deref zeros
    let (here, c1) ← tables.first GatesInst c fair s i
    let i1 ← top - i
    let i2 ← tables.thresholds table i1
    let (digit, c2) ← tables.function GatesInst c1 all i2
    let terms1 ←
      tables.Terms.add GatesInst.coremarkerCopyInst terms (tables.Value.Bits
        here) digit
    ok (cont (iter1, c2, terms1))

/-- [frazil::tables::group]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.group_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (top : Std.Usize)
  (all : Slice Clause0_Bits) (fair : Slice Clause0_Bits) (table : tables.Table)
  (zeros : alloc.vec.Vec Clause0_Bits) (terms : tables.Terms Clause0_Bits) :
  Result (C × (tables.Terms Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, terms1) => tables.group_loop.body GatesInst top all fair
      table zeros iter1 c1 terms1)
    (iter, c, terms)

/-- [frazil::tables::group]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.group
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (p : (tables.Table × Std.Usize)) (all : Slice Clause0_Bits)
  (fair : Slice Clause0_Bits) (below : tables.Value Clause0_Bits) :
  Result ((tables.Value Clause0_Bits) × C)
  := do
  let (table, top) := p
  let (zeros, c1) ← tables.prefixes GatesInst c fair
  let terms ← tables.Terms.new GatesInst.coremarkerCopyInst
  let i := Slice.len fair
  let (c2, terms1) ←
    tables.group_loop GatesInst { start := 0#usize, «end» := i } c1 top all
      fair table zeros terms
  let i1 := Slice.len fair
  let i2 ← i1 - 1#usize
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Clause0_Bits)
      zeros i2
  let terms2 ←
    tables.Terms.add GatesInst.coremarkerCopyInst terms1 (tables.Value.Bits t)
      below
  tables.Terms.end GatesInst.coremarkerCopyInst GatesInst terms2 c2

/-- [frazil::tables::keeps]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.keeps_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  («end» : Std.Usize) (v : alloc.vec.Vec (Std.U64 × Std.U8))
  (all : Slice Clause0_Bits) (fair : Slice Clause0_Bits)
  (sizes : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : C) (below : tables.Value Clause0_Bits) (end1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (tables.Value
    Clause0_Bits) × Std.Usize) ((tables.Value Clause0_Bits) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (below, c))
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        sizes m
    let «from» ← end1 - i
    let i1 ← «end» - 1#usize
    let i2 ← i1 - «from»
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_Bits) fair { start := «from», «end» := end1 }
    let (below1, c1) ←
      tables.group GatesInst c ({ bits := «end», cells := v }, i2) all s below
    ok (cont (iter1, c1, below1, «from»))

/-- [frazil::tables::keeps]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.keeps_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) («end» : Std.Usize)
  (v : alloc.vec.Vec (Std.U64 × Std.U8)) (all : Slice Clause0_Bits)
  (fair : Slice Clause0_Bits) (sizes : alloc.vec.Vec Std.Usize)
  (below : tables.Value Clause0_Bits) (end1 : Std.Usize) :
  Result ((tables.Value Clause0_Bits) × C)
  := do
  loop
    (fun (iter1, c1, below1, end2) => tables.keeps_loop.body GatesInst «end» v
      all fair sizes iter1 c1 below1 end2)
    (iter, c, below, end1)

/-- [frazil::tables::keeps]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.keeps
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (table : tables.Table) (all : Slice Clause0_Bits)
  (fair : Slice Clause0_Bits) :
  Result ((tables.Value Clause0_Bits) × C)
  := do
  let sizes ← tables.groups table
  let i := alloc.vec.Vec.len sizes
  tables.keeps_loop GatesInst { start := 0#usize, «end» := i } c table.bits
    table.cells all fair sizes (tables.Value.Fixed false) table.bits

/-- [frazil::tables::aliased]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.aliased_loop.body
  (v : alloc.vec.Vec (Std.U64 × Std.U8)) (function : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.U8)) v j
    let i1 ← function >>> i
    let i2 ← lift (i1 &&& 1#u128)
    let i3 ← i2 <<< j
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, out1))

/-- [frazil::tables::aliased]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.aliased_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U64 × Std.U8)) (function : Std.U128) (out : Std.U128)
  :
  Result Std.U128
  := do
  loop
    (fun (iter1, out1) => tables.aliased_loop.body v function iter1 out1)
    (iter, out)

/-- [frazil::tables::aliased]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.aliased
  (table : tables.Table) (function : Std.U128) : Result Std.U128 := do
  let i := alloc.vec.Vec.len table.cells
  tables.aliased_loop { start := 0#usize, «end» := i } table.cells function
    0#u128

/-- [frazil::tables::alias]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.alias_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (table : tables.Table) (functions : Slice Std.U128)
  (all : alloc.vec.Vec Clause0_Bits) (keep : tables.Value Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (tables.Terms Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (tables.Terms Clause0_Bits))) ((alloc.vec.Vec (tables.Terms Clause0_Bits))
    × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let i1 ← Slice.index_usize functions i
    let other ← tables.aliased table i1
    let terms ← tables.Terms.new GatesInst.coremarkerCopyInst
    let s := alloc.vec.Vec.deref all
    let i2 ← Slice.index_usize functions i
    let i3 ← lift (i2 ^^^ other)
    let (gap, c1) ← tables.function GatesInst c s i3
    let s1 := alloc.vec.Vec.deref all
    let (other1, c2) ← tables.function GatesInst c1 s1 other
    let terms1 ← tables.Terms.add GatesInst.coremarkerCopyInst terms keep gap
    let terms2 ←
      tables.Terms.add GatesInst.coremarkerCopyInst terms1 (tables.Value.Fixed
        true) other1
    let out1 ← alloc.vec.Vec.push out terms2
    ok (cont (iter1, c2, out1))

/-- [frazil::tables::alias]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.alias_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (table : tables.Table)
  (functions : Slice Std.U128) (all : alloc.vec.Vec Clause0_Bits)
  (keep : tables.Value Clause0_Bits)
  (out : alloc.vec.Vec (tables.Terms Clause0_Bits)) :
  Result ((alloc.vec.Vec (tables.Terms Clause0_Bits)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => tables.alias_loop.body GatesInst table functions
      all keep iter1 c1 out1)
    (iter, c, out)

/-- [frazil::tables::alias]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.alias
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (table : tables.Table) (functions : Slice Std.U128)
  (index : Slice Clause0_Bits) (fair : Slice Clause0_Bits) :
  Result ((alloc.vec.Vec (tables.Terms Clause0_Bits)) × C)
  := do
  let (all, c1) ← tables.products GatesInst c index
  let s := alloc.vec.Vec.deref all
  let (keep, c2) ← tables.keeps GatesInst c1 table s fair
  let i := Slice.len functions
  tables.alias_loop GatesInst { start := 0#usize, «end» := i } c2 table
    functions all keep (alloc.vec.Vec.new (tables.Terms Clause0_Bits))

/-- [frazil::tables::digits]: loop body 1:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.digits_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i1 ← x >>> i
    let i2 ← lift (i1 &&& 1#usize)
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← i3 <<< x
    let (i5, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U128)
        out i
    let i6 ← lift (i5 ||| i4)
    let out1 := index_mut_back i6
    ok (cont (iter1, out1))

/-- [frazil::tables::digits]: loop 1:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.digits_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U128)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, out1) => tables.digits_loop0_loop0.body i iter1 out1)
    (iter, out)

/-- [frazil::tables::digits]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.digits_loop0.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 1#usize <<< n
    let out1 ←
      tables.digits_loop0_loop0 { start := 0#usize, «end» := i1 } out i
    ok (cont (iter1, out1))

/-- [frazil::tables::digits]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.digits_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (out : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, out1) => tables.digits_loop0.body n iter1 out1)
    (iter, out)

/-- [frazil::tables::digits]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.digits (n : Std.Usize) : Result (alloc.vec.Vec Std.U128) := do
  let out ← alloc.vec.from_elem core.clone.CloneU128 0#u128 n
  tables.digits_loop0 { start := 0#usize, «end» := n } n out

/-- [frazil::tables::least]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.least_loop.body
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U128)) (alloc.vec.Vec Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 128#usize - g
    let i2 ← core.num.U128.MAX >>> i1
    let i3 ← i2 >>> i
    let i4 ← i3 <<< i
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [frazil::tables::least]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.least_loop
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize)
  (out : alloc.vec.Vec Std.U128) :
  Result (alloc.vec.Vec Std.U128)
  := do
  loop
    (fun (iter1, out1) => tables.least_loop.body g iter1 out1)
    (iter, out)

/-- [frazil::tables::least]:
    Source: 'frazil/src/tables.rs' -/
@[reducible]
def _root_.frazil.tables.least
  (g : Std.Usize) («end» : Std.Usize) : Result (alloc.vec.Vec Std.U128) := do
  tables.least_loop { start := 1#usize, «end» } g (alloc.vec.Vec.new Std.U128)

/-- [frazil::tables::cells]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.cells_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (all : Slice Clause0_Bits) (iter : core.ops.range.Range Std.Usize) 
  (c : C) (out : alloc.vec.Vec (tables.Value Clause0_Bits)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (tables.Value Clause0_Bits))) ((alloc.vec.Vec (tables.Value Clause0_Bits))
    × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some x =>
    let i ← 1#u128 <<< x
    let (v, c1) ← tables.function GatesInst c all i
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, c1, out1))

/-- [frazil::tables::cells]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.cells_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (all : Slice Clause0_Bits)
  (out : alloc.vec.Vec (tables.Value Clause0_Bits)) :
  Result ((alloc.vec.Vec (tables.Value Clause0_Bits)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => tables.cells_loop.body GatesInst all iter1 c1
      out1)
    (iter, c, out)

/-- [frazil::tables::cells]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.cells
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (all : Slice Clause0_Bits) :
  Result ((alloc.vec.Vec (tables.Value Clause0_Bits)) × C)
  := do
  let i := Slice.len all
  let out := alloc.vec.Vec.with_capacity (tables.Value Clause0_Bits) i
  let i1 := Slice.len all
  tables.cells_loop GatesInst { start := 0#usize, «end» := i1 } c all out

/-- [frazil::tables::verdict]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.verdict_loop0.body
  {B : Type} (coremarkerCopyInst : core.marker.Copy B)
  (hot : Slice (tables.Value B)) (steps : Slice (tables.Value B))
  (j : Std.Usize) (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (terms : tables.Terms B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (tables.Terms B))
    (tables.Terms B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some i =>
    let i1 ← j + g
    let i2 ← i1 - i
    let i3 ← i2 % g
    let v ← Slice.index_usize hot i3
    let i4 ← i - 1#usize
    let v1 ← Slice.index_usize steps i4
    let terms1 ← tables.Terms.add coremarkerCopyInst terms v v1
    ok (cont (iter1, terms1))

/-- [frazil::tables::verdict]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.verdict_loop0
  {B : Type} (coremarkerCopyInst : core.marker.Copy B)
  (iter : core.ops.range.Range Std.Usize) (hot : Slice (tables.Value B))
  (steps : Slice (tables.Value B)) (j : Std.Usize) (g : Std.Usize)
  (terms : tables.Terms B) :
  Result (tables.Terms B)
  := do
  loop
    (fun (iter1, terms1) => tables.verdict_loop0.body coremarkerCopyInst hot
      steps j g iter1 terms1)
    (iter, terms)

/-- [frazil::tables::verdict]: loop body 1:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.verdict_loop1.body
  {B : Type} (coremarkerCopyInst : core.marker.Copy B)
  (hot : Slice (tables.Value B)) (j : Std.Usize) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (terms : tables.Terms B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (tables.Terms B))
    (tables.Terms B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some i =>
    let i1 ← j + i
    let i2 ← i1 % g
    let v ← Slice.index_usize hot i2
    let terms1 ←
      tables.Terms.add coremarkerCopyInst terms v (tables.Value.Fixed true)
    ok (cont (iter1, terms1))

/-- [frazil::tables::verdict]: loop 1:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.verdict_loop1
  {B : Type} (coremarkerCopyInst : core.marker.Copy B)
  (iter : core.ops.range.Range Std.Usize) (hot : Slice (tables.Value B))
  (j : Std.Usize) (g : Std.Usize) (terms : tables.Terms B) :
  Result (tables.Terms B)
  := do
  loop
    (fun (iter1, terms1) => tables.verdict_loop1.body coremarkerCopyInst hot j
      g iter1 terms1)
    (iter, terms)

/-- [frazil::tables::verdict]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.verdict
  {B : Type} (coremarkerCopyInst : core.marker.Copy B)
  (hot : Slice (tables.Value B)) (steps : Slice (tables.Value B))
  (ahead : Std.Usize) (j : Std.Usize) :
  Result (tables.Terms B)
  := do
  let g := Slice.len hot
  let terms ← tables.Terms.new coremarkerCopyInst
  let i ← g - ahead
  let terms1 ←
    tables.verdict_loop0 coremarkerCopyInst { start := 1#usize, «end» := i }
      hot steps j g terms
  let i1 ← ahead + 1#usize
  tables.verdict_loop1 coremarkerCopyInst { start := 0#usize, «end» := i1 } hot
    j g terms1

/-- [frazil::tables::factors]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.factors
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (top : tables.Table) (ahead : Std.Usize) (cell : Slice Clause0_Bits)
  (p : ((Slice Clause0_Bits) × (Slice Clause0_Bits))) :
  Result ((Array (alloc.vec.Vec (tables.Value Clause0_Bits)) 2#usize) × C)
  := do
  let (index, fair) := p
  let g := alloc.vec.Vec.len top.cells
  let i ← g - ahead
  let v ← tables.least g i
  let s := alloc.vec.Vec.deref v
  let (terms, c1) ← tables.alias GatesInst c top s index fair
  let (steps, c2) ← tables.ends GatesInst c1 terms
  let (all, c3) ← tables.products GatesInst c2 cell
  let s1 := alloc.vec.Vec.deref all
  let (v1, c4) ← tables.cells GatesInst c3 s1
  ok (Array.make 2#usize [ v1, steps ], c4)

/-- [frazil::tables::verdicts]: loop body 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop_body]
def _root_.frazil.tables.verdicts_loop.body
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (ahead : Std.Usize) (steps : alloc.vec.Vec (tables.Value Clause0_Bits))
  (hot : alloc.vec.Vec (tables.Value Clause0_Bits))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Bits)) ((alloc.vec.Vec Clause0_Bits) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some j =>
    let s := alloc.vec.Vec.deref hot
    let s1 := alloc.vec.Vec.deref steps
    let t ← tables.verdict GatesInst.coremarkerCopyInst s s1 ahead j
    let ((products, linear), c1) ←
      tables.Terms.form GatesInst.coremarkerCopyInst GatesInst t c none
    let (t1, c2) ← GatesInst.last c1 products linear
    let out1 ← alloc.vec.Vec.push out t1
    ok (cont (iter1, c2, out1))

/-- [frazil::tables::verdicts]: loop 0:
    Source: 'frazil/src/tables.rs' -/
@[rust_loop]
def _root_.frazil.tables.verdicts_loop
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C) (ahead : Std.Usize)
  (steps : alloc.vec.Vec (tables.Value Clause0_Bits))
  (hot : alloc.vec.Vec (tables.Value Clause0_Bits))
  (out : alloc.vec.Vec Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  loop
    (fun (iter1, c1, out1) => tables.verdicts_loop.body GatesInst ahead steps
      hot iter1 c1 out1)
    (iter, c, out)

/-- [frazil::tables::verdicts]:
    Source: 'frazil/src/tables.rs' -/
def _root_.frazil.tables.verdicts
  {C : Type} {Clause0_Bits : Type} (GatesInst : tables.Gates C Clause0_Bits)
  (c : C) (top : tables.Table) (ahead : Std.Usize) (cell : Slice Clause0_Bits)
  (p : ((Slice Clause0_Bits) × (Slice Clause0_Bits))) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  let (index, fair) := p
  let g := alloc.vec.Vec.len top.cells
  let i ← g - ahead
  let v ← tables.least g i
  let s := alloc.vec.Vec.deref v
  let (terms, c1) ← tables.alias GatesInst c top s index fair
  let (steps, c2) ← tables.ends GatesInst c1 terms
  let (all, c3) ← tables.products GatesInst c2 cell
  let s1 := alloc.vec.Vec.deref all
  let (hot, c4) ← tables.cells GatesInst c3 s1
  tables.verdicts_loop GatesInst { start := 0#usize, «end» := g } c4 ahead
    steps hot (alloc.vec.Vec.new Clause0_Bits)

end frazil
