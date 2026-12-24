-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::tables::normal]: loop body 1:
    Source: 'serac/src/tables.rs' -/
@[rust_loop_body]
def _root_.serac.tables.normal_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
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
      let i6 ← lift (i5 &&& 1#u64)
      let i7 ← i6 <<< j
      let out1 ← lift (out ^^^ i7)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [serac::tables::normal]: loop 1:
    Source: 'serac/src/tables.rs' -/
@[rust_loop]
def _root_.serac.tables.normal_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) (i : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => tables.normal_loop0_loop0.body i iter1 out1)
    (iter, out)

/-- [serac::tables::normal]: loop body 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop_body]
def _root_.serac.tables.normal_loop0.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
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

/-- [serac::tables::normal]: loop 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop]
def _root_.serac.tables.normal_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => tables.normal_loop0.body n iter1 out1)
    (iter, out)

/-- [serac::tables::normal]:
    Source: 'serac/src/tables.rs' -/
@[reducible]
def _root_.serac.tables.normal (table : Std.U64) (n : Std.Usize) : Result Std.U64 := do
  tables.normal_loop0 { start := 0#usize, «end» := n } n table

/-- [serac::tables::column]: loop body 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop_body]
def _root_.serac.tables.column_loop.body
  (cells : Slice (Std.U64 × Std.U8)) (side : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (table : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some j =>
    let i ←
      if side = 0#usize
      then do
           let (i1, _) ← Slice.index_usize cells j
           ok i1
      else do
           let (_, i1) ← Slice.index_usize cells j
           ok (UScalar.cast .U64 i1)
    let i1 ← i >>> k
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← i2 <<< j
    let table1 ← lift (table ||| i3)
    ok (cont (iter1, table1))

/-- [serac::tables::column]: loop 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop]
def _root_.serac.tables.column_loop
  (iter : core.ops.range.Range Std.Usize) (cells : Slice (Std.U64 × Std.U8))
  (side : Std.Usize) (k : Std.Usize) (table : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, table1) => tables.column_loop.body cells side k iter1 table1)
    (iter, table)

/-- [serac::tables::column]:
    Source: 'serac/src/tables.rs' -/
def _root_.serac.tables.column
  (cells : Slice (Std.U64 × Std.U8)) (side : Std.Usize) (k : Std.Usize) :
  Result Std.U64
  := do
  let i := Slice.len cells
  let table ←
    tables.column_loop { start := 0#usize, «end» := i } cells side k 0#u64
  let i1 := Slice.len cells
  let i2 ← core.num.Usize.trailing_zeros i1
  let i3 ← lift (UScalar.cast .Usize i2)
  tables.normal table i3

/-- [serac::tables::terms]: loop body 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop_body]
def _root_.serac.tables.terms_loop.body
  {Clause0_Clause0_Bits : Type} (all : Slice Clause0_Clause0_Bits)
  (form : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Clause0_Bits)) (alloc.vec.Vec Clause0_Clause0_Bits))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some a =>
    let i ← form >>> a
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let t ← Slice.index_usize all a
      let parts1 ← alloc.vec.Vec.push parts t
      ok (cont (iter1, parts1))
    else ok (cont (iter1, parts))

/-- [serac::tables::terms]: loop 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop]
def _root_.serac.tables.terms_loop
  {Clause0_Clause0_Bits : Type} (iter : core.ops.range.Range Std.Usize)
  (all : Slice Clause0_Clause0_Bits) (form : Std.U64)
  (parts : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (alloc.vec.Vec Clause0_Clause0_Bits)
  := do
  loop
    (fun (iter1, parts1) => tables.terms_loop.body all form iter1 parts1)
    (iter, parts)

/-- [serac::tables::terms]:
    Source: 'serac/src/tables.rs' -/
def _root_.serac.tables.terms
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (SumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown) 
  (c : C) (all : Slice Clause0_Clause0_Bits) (form : Std.U64)
  (further : Slice Clause0_Clause0_Bits) :
  Result ((Option Clause0_Clause0_Bits) × C)
  := do
  let parts ←
    alloc.slice.Slice.to_vec
      SumsInst.nunatak_corescircuitGatesInst.coremarkerCopyInst.cloneInst
      further
  let i := Slice.len all
  let parts1 ←
    tables.terms_loop { start := 1#usize, «end» := i } all form parts
  let b ← alloc.vec.Vec.is_empty Global parts1
  if b
  then ok (none, c)
  else
    let s := alloc.vec.Vec.deref parts1
    let i1 ← lift (form &&& 1#u64)
    let (t, c1) ← SumsInst.sum c s (i1 = 1#u64)
    ok (some t, c1)

/-- [serac::tables::choice]: loop body 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop_body]
def _root_.serac.tables.choice_loop.body
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (SumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (cells : Slice (Std.U64 × Std.U8)) (all : Slice Clause0_Clause0_Bits)
  (keep : Clause0_Clause0_Bits) (further : Slice Clause0_Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
  Clause0_Clause0_Bits))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
    Clause0_Clause0_Bits)))) ((alloc.vec.Vec (Clause0_Clause0_Bits ×
    Clause0_Clause0_Bits × (Option Clause0_Clause0_Bits))) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let form ← tables.column cells 1#usize i
    let i1 ← 1#i32 <<< i
    let i2 ← 1#u64 <<< i1
    let i3 ← lift (form ^^^ i2)
    let s ← lift (Array.to_slice (Std.Array.empty Clause0_Clause0_Bits))
    let (o1, c1) ← tables.terms SumsInst c all i3 s
    let both ←
      core.option.Option.expect o1 (Rust.toStr
        "an alias that differs from its index")
    let (o2, c2) ← tables.terms SumsInst c1 all form further
    let out1 ← alloc.vec.Vec.push out (keep, both, o2)
    ok (cont (iter1, c2, out1))

/-- [serac::tables::choice]: loop 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop]
def _root_.serac.tables.choice_loop
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (SumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (cells : Slice (Std.U64 × Std.U8)) (all : Slice Clause0_Clause0_Bits)
  (keep : Clause0_Clause0_Bits) (further : Slice Clause0_Clause0_Bits)
  (out : alloc.vec.Vec (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
  Clause0_Clause0_Bits))) :
  Result ((alloc.vec.Vec (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
    Clause0_Clause0_Bits))) × C)
  := do
  loop
    (fun (iter1, c1, out1) => tables.choice_loop.body SumsInst cells all keep
      further iter1 c1 out1)
    (iter, c, out)

/-- [serac::tables::choice]:
    Source: 'serac/src/tables.rs' -/
def _root_.serac.tables.choice
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (SumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown) 
  (c : C) (cells : Slice (Std.U64 × Std.U8)) (all : Slice Clause0_Clause0_Bits)
  (keep : Clause0_Clause0_Bits) (further : Slice Clause0_Clause0_Bits) :
  Result ((alloc.vec.Vec (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
    Clause0_Clause0_Bits))) × C)
  := do
  let i := Slice.len cells
  let i1 ← core.num.Usize.trailing_zeros i
  let i2 ← lift (UScalar.cast .Usize i1)
  tables.choice_loop SumsInst { start := 0#usize, «end» := i2 } c cells all
    keep further (alloc.vec.Vec.new (Clause0_Clause0_Bits ×
    Clause0_Clause0_Bits × (Option Clause0_Clause0_Bits)))

/-- [serac::tables::below]: loop body 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop_body]
def _root_.serac.tables.below_loop.body
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (SumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (cells : Slice (Std.U64 × Std.U8)) (all : Slice Clause0_Clause0_Bits)
  (fair : Slice Clause0_Clause0_Bits) (iter : core.ops.range.Range Std.Usize)
  (c : C) (carry : Option Clause0_Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (Option
    Clause0_Clause0_Bits)) (C × (Option Clause0_Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, carry))
  | some k =>
    let form ← tables.column cells 0#usize k
    match carry with
    | none =>
      let s ← lift (Array.to_slice (Std.Array.empty Clause0_Clause0_Bits))
      let (o1, c1) ← tables.terms SumsInst c all form s
      match o1 with
      | none =>
        if form = 1#u64
        then let t ← Slice.index_usize fair k
             ok (cont (iter1, c1, some t))
        else ok (cont (iter1, c1, none))
      | some t =>
        let t1 ← Slice.index_usize fair k
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ (t1, t) ] : Array
            (Clause0_Clause0_Bits × Clause0_Clause0_Bits) 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let (t2, c2) ← SumsInst.nunatak_corescircuitGatesInst.keep c1 ret none
        ok (cont (iter1, c2, some t2))
    | some x =>
      let t ← Slice.index_usize fair k
      let (left, c1) ← SumsInst.nunatak_corescircuitGatesInst.xor c t x
      let s ← lift (Array.to_slice (Array.make 1#usize [ x ]))
      let (o1, c2) ← tables.terms SumsInst c1 all form s
      let right ← lift (core.option.Option.unwrap_or o1 x)
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ (left, right) ] : Array
          (Clause0_Clause0_Bits × Clause0_Clause0_Bits) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let (t1, c3) ← SumsInst.nunatak_corescircuitGatesInst.keep c2 ret carry
      ok (cont (iter1, c3, some t1))

/-- [serac::tables::below]: loop 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop]
def _root_.serac.tables.below_loop
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (SumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (cells : Slice (Std.U64 × Std.U8)) (all : Slice Clause0_Clause0_Bits)
  (fair : Slice Clause0_Clause0_Bits) (carry : Option Clause0_Clause0_Bits) :
  Result (C × (Option Clause0_Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, carry1) => tables.below_loop.body SumsInst cells all fair
      iter1 c1 carry1)
    (iter, c, carry)

/-- [serac::tables::below]:
    Source: 'serac/src/tables.rs' -/
def _root_.serac.tables.below
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (SumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown) 
  (c : C) (cells : Slice (Std.U64 × Std.U8)) (all : Slice Clause0_Clause0_Bits)
  (fair : Slice Clause0_Clause0_Bits) :
  Result (Clause0_Clause0_Bits × C)
  := do
  let i := Slice.len fair
  let (c1, carry) ←
    tables.below_loop SumsInst { start := 0#usize, «end» := i } c cells all
      fair none
  let t ← core.option.Option.expect carry (Rust.toStr "a threshold above 0")
  ok (t, c1)

/-- [serac::tables::products]: loop body 1:
    Source: 'serac/src/tables.rs' -/
@[rust_loop_body]
def _root_.serac.tables.products_loop0_loop0.body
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

/-- [serac::tables::products]: loop 1:
    Source: 'serac/src/tables.rs' -/
@[rust_loop]
def _root_.serac.tables.products_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (high : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, high1) => tables.products_loop0_loop0.body iter1 high1)
    (iter, high)

/-- [serac::tables::products]: loop body 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop_body]
def _root_.serac.tables.products_loop0.body
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type}
  (nunatak_corescircuitGatesInst : nunatak_cores.circuit.Gates C Clause0_Bits
  Clause0_Shown) (bits : Slice Clause0_Bits)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Bits)) ((alloc.vec.Vec Clause0_Bits) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some a =>
    let i ← lift (UScalar.cast .U32 a)
    let i1 ← core.num.U32.count_ones i
    let d ← lift (UScalar.cast .Usize i1)
    let i2 ← core.num.Usize.next_power_of_two d
    let i3 ← i2 / 2#usize
    let high ← tables.products_loop0_loop0 { start := 0#usize, «end» := i3 } a
    let (c1, next) ←
      if d = 1#usize
      then
        do
        let i4 ← core.num.Usize.trailing_zeros a
        let i5 ← lift (UScalar.cast .Usize i4)
        let next1 ← Slice.index_usize bits i5
        ok (c, next1)
      else
        do
        let i4 ← lift (a ^^^ high)
        let t ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            Clause0_Bits) out i4
        let t1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            Clause0_Bits) out high
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ (t, t1) ] : Array
            (Clause0_Bits × Clause0_Bits) 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let (next1, c2) ← nunatak_corescircuitGatesInst.keep c ret none
        ok (c2, next1)
    let out1 ← alloc.vec.Vec.push out next
    ok (cont (iter1, c1, out1))

/-- [serac::tables::products]: loop 0:
    Source: 'serac/src/tables.rs' -/
@[rust_loop]
def _root_.serac.tables.products_loop0
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type}
  (nunatak_corescircuitGatesInst : nunatak_cores.circuit.Gates C Clause0_Bits
  Clause0_Shown) (iter : core.ops.range.Range Std.Usize) (c : C)
  (bits : Slice Clause0_Bits) (out : alloc.vec.Vec Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  loop
    (fun (iter1, c1, out1) => tables.products_loop0.body
      nunatak_corescircuitGatesInst bits iter1 c1 out1)
    (iter, c, out)

/-- [serac::tables::products]:
    Source: 'serac/src/tables.rs' -/
def _root_.serac.tables.products
  {C : Type} {Clause0_Bits : Type} {Clause0_Shown : Type}
  (nunatak_corescircuitGatesInst : nunatak_cores.circuit.Gates C Clause0_Bits
  Clause0_Shown) (c : C) (bits : Slice Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Bits) × C)
  := do
  let t ← Slice.index_usize bits 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ t ] : Array Clause0_Bits
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len bits
  let i1 ← 1#usize <<< i
  tables.products_loop0 nunatak_corescircuitGatesInst
    { start := 1#usize, «end» := i1 } c bits ret

/-- [serac::tables::{impl serac::tables::Sums<seed_engine::program::Wire, seed_engine::program::Public> for nunatak_cores::circuit::Builder}::sum]:
    Source: 'serac/src/tables.rs' -/
def _root_.serac.nunatak_cores.circuit.Builder.Insts.SeracTablesSumsWirePublic.sum
  (self : nunatak_cores.circuit.Builder)
  (parts : Slice seed_engine.program.Wire) (one : Bool) :
  Result (seed_engine.program.Wire × nunatak_cores.circuit.Builder)
  := do
  let (w, p) ← seed_engine.program.Program.sum_of self.program parts one
  ok (w, { self with program := p })

/-- Trait implementation: [serac::tables::{impl serac::tables::Sums<seed_engine::program::Wire, seed_engine::program::Public> for nunatak_cores::circuit::Builder}]
    Source: 'serac/src/tables.rs' -/
@[reducible]
def _root_.serac.nunatak_cores.circuit.Builder.Insts.SeracTablesSumsWirePublic : tables.Sums
  nunatak_cores.circuit.Builder seed_engine.program.Wire
  seed_engine.program.Public := {
  nunatak_corescircuitGatesInst :=
    nunatak_cores.circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic
  sum := nunatak_cores.circuit.Builder.Insts.SeracTablesSumsWirePublic.sum
}

/-- [serac::tables::row]:
    Source: 'serac/src/tables.rs' -/
def _root_.serac.tables.row (scale : Std.Usize) : Result Std.Usize := do
  let i ← lift (UScalar.cast_fromBool .Usize (scale > 320#usize))
  let i1 ← lift (UScalar.cast_fromBool .Usize (scale > 384#usize))
  i + i1

end serac
