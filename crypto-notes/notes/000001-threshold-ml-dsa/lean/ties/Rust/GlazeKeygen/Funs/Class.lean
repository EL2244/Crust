-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.GlazeKeygen.Funs.GlazeCoreSrcParams
import Rust.GlazeKeygen.Funs.Lib
import Rust.GlazeKeygen.Funs.Sets
import Rust.GlazeKeygen.Funs.Tables
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze_keygen::class::WEIGHT]
    Source: 'glaze/keygen/src/class.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.class.WEIGHT : Std.U32 := 30#u32

/-- [glaze_keygen::class::UNIT]
    Source: 'glaze/keygen/src/class.rs' -/
@[global_simps, irreducible]
def _root_.glaze_keygen.class.UNIT : Result Std.U64 := 1#u64 <<< 16#i32

/-- [glaze_keygen::class::CENTRE]
    Source: 'glaze/keygen/src/class.rs' -/
@[global_simps, irreducible] def _root_.glaze_keygen.class.CENTRE : Std.U64 := 100000#u64

/-- [glaze_keygen::class::{impl core::clone::Clone for glaze_keygen::class::Class}::clone]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.Insts.CoreCloneClone.clone
  (self : class.Class) : Result class.Class := do
  let l ← glaze.list.List.Insts.CoreCloneClone.clone self.list
  let v ←
    alloc.vec.CloneVec.clone glaze.params.Row.Insts.CoreCloneClone self.rows
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.sizes
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 2#usize
      core.clone.CloneU64) self.levels
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      2#usize core.clone.CloneU64) self.centre
  ok { list := l, rows := v, sizes := v1, levels := v2, centre := o }

/-- Trait implementation: [glaze_keygen::class::{impl core::clone::Clone for glaze_keygen::class::Class}]
    Source: 'glaze/keygen/src/class.rs' -/
@[reducible]
def _root_.glaze_keygen.class.Class.Insts.CoreCloneClone : core.clone.Clone class.Class := {
  clone := class.Class.Insts.CoreCloneClone.clone
}

/-- [glaze_keygen::class::numerators]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.numerators_loop.body
  (row : glaze.params.Row) (thousandths : Std.U64) (parts : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    2#usize)) (Array Std.U64 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← Array.index_usize row.widths p
    let w ← lift (IScalar.hcast .U128 i)
    let i1 ← lift (UScalar.cast .U128 parts)
    let den ← 1000000000#u128 * i1
    let i2 ← lift (UScalar.cast .U128 thousandths)
    let i3 ← 2#u128 * i2
    let i4 ← i3 * w
    let i5 ← i4 * w
    let i6 ← class.UNIT
    let i7 ← lift (UScalar.cast .U128 i6)
    let i8 ← i5 * i7
    let i9 ← i8 + den
    let i10 ← 2#u128 * den
    let i11 ← i9 / i10
    let i12 ← lift (UScalar.cast .U64 i11)
    let a ← Array.update out p i12
    ok (cont (iter1, a))

/-- [glaze_keygen::class::numerators]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.numerators_loop
  (iter : core.ops.range.Range Std.Usize) (row : glaze.params.Row)
  (thousandths : Std.U64) (parts : Std.U64) (out : Array Std.U64 2#usize) :
  Result (Array Std.U64 2#usize)
  := do
  loop
    (fun (iter1, out1) => class.numerators_loop.body row thousandths parts
      iter1 out1)
    (iter, out)

/-- [glaze_keygen::class::numerators]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.numerators
  (row : glaze.params.Row) (thousandths : Std.U64) (parts : Std.U64) :
  Result (Array Std.U64 2#usize)
  := do
  let out := Array.repeat 2#usize 0#u64
  class.numerators_loop { start := 0#usize, «end» := 2#usize } row thousandths
    parts out

/-- [glaze_keygen::class::rows_of]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.rows_of_loop.body
  (list : glaze.list.List) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec glaze.params.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze.params.Row)) (Option (alloc.vec.Vec glaze.params.Row)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some rows))
  | some x =>
    let s ← glaze.list.List.impl.rows list
    let i ← Slice.index_usize s x
    let o1 ← glaze.list.row i
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let rows1 ← alloc.vec.Vec.push rows val
      ok (cont (iter1, rows1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec glaze.params.Row) residual
      ok (done o2)

/-- [glaze_keygen::class::rows_of]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.rows_of_loop
  (iter : core.ops.range.Range Std.Usize) (list : glaze.list.List)
  (rows : alloc.vec.Vec glaze.params.Row) :
  Result (Option (alloc.vec.Vec glaze.params.Row))
  := do
  loop
    (fun (iter1, rows1) => class.rows_of_loop.body list iter1 rows1)
    (iter, rows)

/-- [glaze_keygen::class::rows_of]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.rows_of
  (list : glaze.list.List) :
  Result (Option (alloc.vec.Vec glaze.params.Row))
  := do
  let s ← glaze.list.List.impl.rows list
  let i := Slice.len s
  class.rows_of_loop { start := 0#usize, «end» := i } list (alloc.vec.Vec.new
    glaze.params.Row)

/-- [glaze_keygen::class::sized]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.sized_loop.body
  (rows : Slice glaze.params.Row) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some x =>
    let r ← Slice.index_usize rows x
    ok (cont (iter1, found || (r.signers = size)))

/-- [glaze_keygen::class::sized]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.sized_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice glaze.params.Row)
  (size : Std.Usize) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => class.sized_loop.body rows size iter1 found1)
    (iter, found)

/-- [glaze_keygen::class::sized]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.sized
  (rows : Slice glaze.params.Row) (size : Std.Usize) : Result Bool := do
  let i := Slice.len rows
  class.sized_loop { start := 0#usize, «end» := i } rows size false

/-- [glaze_keygen::class::tabled]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.tabled_loop.body
  (first : glaze.params.Row) (sizes : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some x =>
    let i ← Slice.index_usize sizes x
    let o1 ← tables.weights first.t first.n i
    let b := core.option.Option.is_some o1
    ok (cont (iter1, all && b))

/-- [glaze_keygen::class::tabled]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.tabled_loop
  (iter : core.ops.range.Range Std.Usize) (first : glaze.params.Row)
  (sizes : Slice Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => class.tabled_loop.body first sizes iter1 all1)
    (iter, all)

/-- [glaze_keygen::class::tabled]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.tabled
  (first : glaze.params.Row) (sizes : Slice Std.Usize) : Result Bool := do
  let i := Slice.len sizes
  class.tabled_loop { start := 0#usize, «end» := i } first sizes true

/-- [glaze_keygen::class::omega]: loop body 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.omega_loop0_loop0.body
  (beta : Slice (alloc.vec.Vec Std.I64)) (j : Std.Usize) (m : Std.Usize)
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let v ← Slice.index_usize beta s
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v a
    let i1 ← m - j
    let i2 ← i1 - 1#usize
    let i3 ← sets.choose i2 a
    let i4 ← s - 1#usize
    let i5 ← i4 - a
    let i6 ← sets.choose j i5
    let i7 ← i3 * i6
    let i8 ← lift (UScalar.hcast .I64 i7)
    let i9 ← i * i8
    let out1 ← out + i9
    ok (cont (iter1, out1))

/-- [glaze_keygen::class::omega]: loop 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.omega_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (beta : Slice (alloc.vec.Vec Std.I64)) (j : Std.Usize) (m : Std.Usize)
  (out : Std.I64) (s : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => class.omega_loop0_loop0.body beta j m s iter1 out1)
    (iter, out)

/-- [glaze_keygen::class::omega]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.omega_loop0.body
  (beta : Slice (alloc.vec.Vec Std.I64)) (j : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let out1 ←
      class.omega_loop0_loop0 { start := 0#usize, «end» := s } beta j m out s
    ok (cont (iter1, out1))

/-- [glaze_keygen::class::omega]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.omega_loop0
  (iter : core.ops.range.Range Std.Usize)
  (beta : Slice (alloc.vec.Vec Std.I64)) (j : Std.Usize) (m : Std.Usize)
  (out : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => class.omega_loop0.body beta j m iter1 out1)
    (iter, out)

/-- [glaze_keygen::class::omega]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.omega
  (beta : Slice (alloc.vec.Vec Std.I64)) (j : Std.Usize) : Result Std.I64 := do
  let m := Slice.len beta
  class.omega_loop0 { start := 1#usize, «end» := m } beta j m 0#i64

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::new]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.new_loop0.body
  (rows : alloc.vec.Vec glaze.params.Row)
  (iter : core.ops.range.Range Std.Usize) (sizes : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sizes)
  | some size =>
    let s := alloc.vec.Vec.deref rows
    let b ← class.sized s size
    if b
    then let sizes1 ← alloc.vec.Vec.push sizes size
         ok (cont (iter1, sizes1))
    else ok (cont (iter1, sizes))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::new]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec glaze.params.Row) (sizes : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, sizes1) => class.Class.new_loop0.body rows iter1 sizes1)
    (iter, sizes)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::new]: loop body 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.new_loop1.body
  (f : glaze.params.Format) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.I64 2#usize) (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.Usize) (i8 : Std.U32) (i9 : Std.Usize)
  (i10 : Std.U8) (i11 : Std.I64) (i12 : Std.I64)
  (given : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (levels : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 2#usize))) (alloc.vec.Vec (Array Std.U64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done levels)
  | some a1 =>
    let i13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) given
        a1
    let a2 ←
      class.numerators
        {
          format := f,
          t := i,
          n := i1,
          signers := i2,
          widths := a,
          dev1 := i3,
          dev2 := i4,
          b := i5,
          level := i6,
          chain := i7,
          cell_bits := i8,
          per_block := i9,
          number := i10,
          dev0 := i11,
          bar := i12
        } i13 1#u64
    let levels1 ← alloc.vec.Vec.push levels a2
    ok (cont (iter1, levels1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::new]: loop 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.new_loop1
  (iter : core.ops.range.Range Std.Usize) (f : glaze.params.Format)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (a : Array Std.I64 2#usize)
  (i3 : Std.I64) (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.Usize)
  (i8 : Std.U32) (i9 : Std.Usize) (i10 : Std.U8) (i11 : Std.I64)
  (i12 : Std.I64) (given : alloc.vec.Vec Std.U64)
  (levels : alloc.vec.Vec (Array Std.U64 2#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 2#usize))
  := do
  loop
    (fun (iter1, levels1) => class.Class.new_loop1.body f i i1 i2 a i3 i4 i5 i6
      i7 i8 i9 i10 i11 i12 given iter1 levels1)
    (iter, levels)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::new]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.new
  (list : glaze.list.List) : Result (Option class.Class) := do
  let o ← class.rows_of list
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val
    if b
    then ok none
    else
      let first ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze.params.Row) val 0#usize
      let i ← first.n + 1#usize
      let sizes ←
        class.Class.new_loop0 { start := first.t, «end» := i } val
          (alloc.vec.Vec.new Std.Usize)
      let o1 ← tables.variances first.t first.n
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i1 := alloc.vec.Vec.len val1
        let levels := alloc.vec.Vec.with_capacity (Array Std.U64 2#usize) i1
        let i2 := alloc.vec.Vec.len val1
        let levels1 ←
          class.Class.new_loop1 { start := 0#usize, «end» := i2 } first.format
            first.t first.n first.signers first.widths first.dev1 first.dev2
            first.b first.level first.chain first.cell_bits first.per_block
            first.number first.dev0 first.bar val1 levels
        let b1 ← glaze.params.Row.recentred first
        let centre ←
          if b1
          then
            do
            let i3 := alloc.vec.Vec.len val1
            let i4 ← lift (UScalar.cast .U64 i3)
            let a ← class.numerators first class.CENTRE i4
            ok (some a)
          else ok none
        let s := alloc.vec.Vec.deref sizes
        let b2 ← class.tabled first s
        if b2
        then
          let list1 ← glaze.list.List.Insts.CoreCloneClone.clone list
          ok (some
            { list := list1, rows := val, sizes, levels := levels1, centre })
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          class.Class residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      class.Class residual

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::n]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.n (self : class.Class) : Result Std.Usize := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze.params.Row) self.rows 0#usize
  ok r.n

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::m]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.m (self : class.Class) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.levels)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::parts]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.parts
  (self : class.Class) : Result (Std.Usize × Std.Usize) := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze.params.Row) self.rows 0#usize
  let i ← glaze.params.Format.l r.format
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze.params.Row) self.rows 0#usize
  let i1 ← glaze.params.Format.k r1.format
  ok (i, i1)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::polys]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.polys (self : class.Class) : Result Std.Usize := do
  let (i, _) ← class.Class.parts self
  let (_, i1) ← class.Class.parts self
  i + i1

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::scale]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.scale (self : class.Class) : Result Std.I64 := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze.params.Row) self.rows 0#usize
  glaze.list.scale r

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::shape]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.shape
  (self : class.Class) (v : Array Std.U64 2#usize) : Result gauss.Shape := do
  let i ← Array.index_usize v 0#usize
  let i1 ← class.UNIT
  let i2 ← Array.index_usize v 1#usize
  let i3 ← class.UNIT
  let (i4, _) ← class.Class.parts self
  let (_, i5) ← class.Class.parts self
  gauss.Shape.new (i, i1) (i2, i3) i4 i5

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::weights]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.weights
  (self : class.Class) (size : Std.Usize) :
  Result (alloc.vec.Vec Std.I32)
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      glaze.params.Row) self.rows 0#usize
  let i ← class.Class.n self
  let o ← tables.weights r.t i size
  match o with
  | none => ok (alloc.vec.Vec.new Std.I32)
  | some line => ok line

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::beta]: loop body 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.beta_loop0_loop0.body
  (line : alloc.vec.Vec Std.I32) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64)) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.I64)) × Std.Usize) ((alloc.vec.Vec (alloc.vec.Vec
    Std.I64)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (beta, next))
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) line
        next
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.I64)) beta s
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        a
    let i1 ← lift (IScalar.cast .I64 i)
    let next1 ← next + 1#usize
    let v1 := index_mut_back1 i1
    let beta1 := index_mut_back v1
    ok (cont (iter1, beta1, next1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::beta]: loop 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.beta_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (line : alloc.vec.Vec Std.I32)
  (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64)) (next : Std.Usize)
  (s : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.I64)) × Std.Usize)
  := do
  loop
    (fun (iter1, beta1, next1) => class.Class.beta_loop0_loop0.body line s
      iter1 beta1 next1)
    (iter, beta, next)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::beta]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.beta_loop0.body
  (idle : Std.Usize) (line : alloc.vec.Vec Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64)) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.I64)) × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec
    Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done beta)
  | some s =>
    let i ← s - 1#usize
    let i1 ← lift (core.num.Usize.saturating_sub i idle)
    let (beta1, next1) ←
      class.Class.beta_loop0_loop0 { start := i1, «end» := s } line beta next s
    ok (cont (iter1, beta1, next1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::beta]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.beta_loop0
  (iter : core.ops.range.Range Std.Usize) (idle : Std.Usize)
  (line : alloc.vec.Vec Std.I32) (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (next : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, beta1, next1) => class.Class.beta_loop0.body idle line iter1
      beta1 next1)
    (iter, beta, next)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::beta]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.beta
  (self : class.Class) (size : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.I64))
  := do
  let m ← class.Class.m self
  let i ← class.Class.n self
  let idle ← i - size
  let line ← class.Class.weights self size
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 m
  let beta ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneI64) v m
  class.Class.beta_loop0 { start := 1#usize, «end» := m } idle line beta
    0#usize

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::table]: loop body 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.table_loop0_loop0.body
  (d : Std.I64) (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64)) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (level : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done level)
  | some j =>
    let i ← -. d
    let i1 ← a + 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I64)) beta i1
    let i2 ← a - j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i2
    let i4 ← i * i3
    let level1 ← alloc.vec.Vec.push level i4
    ok (cont (iter1, level1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::table]: loop 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.table_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : Std.I64)
  (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64)) (a : Std.Usize)
  (level : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, level1) => class.Class.table_loop0_loop0.body d beta a iter1
      level1)
    (iter, level)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::table]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.table_loop0.body
  (m : Std.Usize) (idle : Std.Usize) (d : Std.I64)
  (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.I64))) (alloc.vec.Vec (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let level := alloc.vec.Vec.with_capacity Std.I64 m
    let i ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize a idle
    let i1 ← i + 1#usize
    let level1 ←
      class.Class.table_loop0_loop0 { start := 0#usize, «end» := i1 } d beta a
        level
    let out1 ← alloc.vec.Vec.push out level1
    ok (cont (iter1, out1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::table]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.table_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (idle : Std.Usize)
  (d : Std.I64) (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.I64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, out1) => class.Class.table_loop0.body m idle d beta iter1
      out1)
    (iter, out)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::table]: loop body 2:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.table_loop1.body
  (m : Std.Usize) (d : Std.I64) (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some j =>
    let i ← m - j
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ← d / i1
    let i3 ← i2 <<< class.WEIGHT
    let s := alloc.vec.Vec.deref beta
    let i4 ← class.omega s j
    let i5 ← d * i4
    let i6 ← i3 - i5
    let last1 ← alloc.vec.Vec.push last i6
    ok (cont (iter1, last1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::table]: loop 2:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.table_loop1
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (d : Std.I64)
  (beta : alloc.vec.Vec (alloc.vec.Vec Std.I64)) (last : alloc.vec.Vec Std.I64)
  :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, last1) => class.Class.table_loop1.body m d beta iter1 last1)
    (iter, last)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::table]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.table
  (self : class.Class) (size : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.I64))
  := do
  let m ← class.Class.m self
  let i ← class.Class.n self
  let idle ← i - size
  let d ← class.Class.scale self
  let beta ← class.Class.beta self size
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.I64) m
  let i1 ← m - 1#usize
  let out1 ←
    class.Class.table_loop0 { start := 0#usize, «end» := i1 } m idle d beta out
  let last := alloc.vec.Vec.with_capacity Std.I64 m
  let i2 ← m - 1#usize
  let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 idle
  let i4 ← i3 + 1#usize
  let last1 ←
    class.Class.table_loop1 { start := 0#usize, «end» := i4 } m d beta last
  alloc.vec.Vec.push out1 last1

/-- [glaze_keygen::class::absorb_line]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.absorb_line_loop.body
  (line : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some w =>
    let i ← Slice.index_usize line w
    let i1 ← lift (IScalar.hcast .U32 i)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [glaze_keygen::class::absorb_line]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.absorb_line_loop
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof)
  (line : Slice Std.I32) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => class.absorb_line_loop.body line iter1 x1)
    (iter, x)

/-- [glaze_keygen::class::absorb_line]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.absorb_line
  (x : mldsa.keccak.Xof) (line : Slice Std.I32) : Result mldsa.keccak.Xof := do
  let i := Slice.len line
  class.absorb_line_loop { start := 0#usize, «end» := i } x line

/-- [glaze_keygen::class::absorb_pair]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.absorb_pair
  (x : mldsa.keccak.Xof) (v : Array Std.U64 2#usize) :
  Result mldsa.keccak.Xof
  := do
  let i ← Array.index_usize v 0#usize
  let a ← lift (core.num.U64.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb x s
  let i1 ← Array.index_usize v 1#usize
  let a1 ← lift (core.num.U64.to_le_bytes i1)
  let s1 ← lift (Array.to_slice a1)
  mldsa.keccak.Xof.absorb x1 s1

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::digest]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.digest_loop0.body
  (v : alloc.vec.Vec glaze.params.Row) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze.params.Row) v r
    let a ← glaze.list.record r1
    let s ← lift (Array.to_slice a)
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::digest]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.digest_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec glaze.params.Row)
  (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => class.Class.digest_loop0.body v iter1 x1)
    (iter, x)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::digest]: loop body 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.digest_loop1.body
  (v : alloc.vec.Vec (Array Std.U64 2#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        2#usize)) v a
    let x1 ← class.absorb_pair x a1
    ok (cont (iter1, x1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::digest]: loop 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.digest_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 2#usize)) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => class.Class.digest_loop1.body v iter1 x1)
    (iter, x)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::digest]: loop body 2:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.digest_loop2.body
  (l : glaze.list.List) (v : alloc.vec.Vec glaze.params.Row)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done x)
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        s
    let v3 ←
      class.Class.weights
        { list := l, rows := v, sizes := v1, levels := v2, centre := o } i
    let s1 := alloc.vec.Vec.deref v3
    let x1 ← class.absorb_line x s1
    ok (cont (iter1, x1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::digest]: loop 2:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.digest_loop2
  (iter : core.ops.range.Range Std.Usize) (l : glaze.list.List)
  (v : alloc.vec.Vec glaze.params.Row) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => class.Class.digest_loop2.body l v v1 v2 o iter1 x1)
    (iter, x)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::digest]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.digest
  (self : class.Class) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice (Std.Array.empty (Slice Std.U8)))
  let x ← hash (Rust.toStr "glaze/key-class") s
  let i := alloc.vec.Vec.len self.rows
  let x1 ←
    class.Class.digest_loop0 { start := 0#usize, «end» := i } self.rows x
  let i1 := alloc.vec.Vec.len self.levels
  let x2 ←
    class.Class.digest_loop1 { start := 0#usize, «end» := i1 } self.levels x1
  let a := Array.repeat 2#usize 0#u64
  let a1 ← lift (core.option.Option.unwrap_or self.centre a)
  let x3 ← class.absorb_pair x2 a1
  let i2 := alloc.vec.Vec.len self.sizes
  let x4 ←
    class.Class.digest_loop2 { start := 0#usize, «end» := i2 } self.list
      self.rows self.sizes self.levels self.centre x3
  mldsa.keccak.Xof.digest64 x4

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::own_sets]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.own_sets_loop.body
  (i : Std.Usize) (sets1 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i1 ← Slice.index_usize sets1 x
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let i4 ← Slice.index_usize sets1 x
      let out1 ← alloc.vec.Vec.push out i4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::own_sets]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.own_sets_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (sets1 : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => class.Class.own_sets_loop.body i sets1 iter1 out1)
    (iter, out)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::own_sets]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.own_sets
  (self : class.Class) (i : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let sets1 ← glaze.list.List.impl.sets self.list
  let i1 := Slice.len sets1
  class.Class.own_sets_loop { start := 0#usize, «end» := i1 } i sets1
    (alloc.vec.Vec.new Std.U32)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::own_count]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.own_count_loop.body
  (l : glaze.list.List) (v : alloc.vec.Vec glaze.params.Row)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done count)
  | some x =>
    let i ←
      class.Class.n
        { list := l, rows := v, sizes := v1, levels := v2, centre := o }
    let i1 ← i - 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        x
    let i3 ← i2 - 1#usize
    let i4 ← sets.choose i1 i3
    let count1 ← count + i4
    ok (cont (iter1, count1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::own_count]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.own_count_loop
  (iter : core.ops.range.Range Std.Usize) (l : glaze.list.List)
  (v : alloc.vec.Vec glaze.params.Row) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => class.Class.own_count_loop.body l v v1 v2 o iter1
      count1)
    (iter, count)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::own_count]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.own_count (self : class.Class) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.sizes
  class.Class.own_count_loop { start := 0#usize, «end» := i } self.list
    self.rows self.sizes self.levels self.centre 0#usize

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::all_sets]: loop body 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.all_sets_loop0_loop0.body
  (i : Std.Usize) (others : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        others y
    let i2 ← sets.with i i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::all_sets]: loop 1:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.all_sets_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U32) (others : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => class.Class.all_sets_loop0_loop0.body i others iter1
      out1)
    (iter, out)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::all_sets]: loop body 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.class.Class.all_sets_loop0.body
  (l : glaze.list.List) (v : alloc.vec.Vec glaze.params.Row)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some x =>
    let i1 ←
      class.Class.n
        { list := l, rows := v, sizes := v1, levels := v2, centre := o }
    let i2 ← i1 - 1#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        x
    let i4 ← i3 - 1#usize
    let others ← sets.subsets i2 i4
    let i5 := alloc.vec.Vec.len others
    let out1 ←
      class.Class.all_sets_loop0_loop0 { start := 0#usize, «end» := i5 } i out
        others
    ok (cont (iter1, out1))

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::all_sets]: loop 0:
    Source: 'glaze/keygen/src/class.rs' -/
@[rust_loop]
def _root_.glaze_keygen.class.Class.all_sets_loop0
  (iter : core.ops.range.Range Std.Usize) (l : glaze.list.List)
  (v : alloc.vec.Vec glaze.params.Row) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U64 2#usize))
  (o : Option (Array Std.U64 2#usize)) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => class.Class.all_sets_loop0.body l v v1 v2 o i iter1
      out1)
    (iter, out)

/-- [glaze_keygen::class::{glaze_keygen::class::Class}::all_sets]:
    Source: 'glaze/keygen/src/class.rs' -/
def _root_.glaze_keygen.class.Class.all_sets
  (self : class.Class) (i : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let i1 := alloc.vec.Vec.len self.sizes
  class.Class.all_sets_loop0 { start := 0#usize, «end» := i1 } self.list
    self.rows self.sizes self.levels self.centre i (alloc.vec.Vec.new Std.U32)

end glaze_keygen
