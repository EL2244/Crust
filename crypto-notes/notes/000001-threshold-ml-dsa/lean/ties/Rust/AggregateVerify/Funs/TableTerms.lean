-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::table::terms::{impl core::clone::Clone for aggregate_verify::table::terms::TypeDims}::clone]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.TypeDims.Insts.CoreCloneClone.clone
  (self : table.terms.TypeDims) : Result table.terms.TypeDims := do
  ok self

/-- Trait implementation: [aggregate_verify::table::terms::{impl core::clone::Clone for aggregate_verify::table::terms::TypeDims}]
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[reducible]
def _root_.aggregate_verify.table.terms.TypeDims.Insts.CoreCloneClone : core.clone.Clone
  table.terms.TypeDims := {
  clone := table.terms.TypeDims.Insts.CoreCloneClone.clone
}

/-- [aggregate_verify::table::terms::{impl core::clone::Clone for aggregate_verify::table::terms::Run}::clone]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Run.Insts.CoreCloneClone.clone
  (self : table.terms.Run) : Result table.terms.Run := do
  ok self

/-- [aggregate_verify::table::terms::{impl core::clone::Clone for aggregate_verify::table::terms::Term<D>}::clone]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Term.Insts.CoreCloneClone.clone
  {D : Std.Usize} (self : table.terms.Term D) :
  Result (table.terms.Term D)
  := do
  let i ← lift (core.clone.impls.CloneU32.clone self.ty)
  let i1 ← lift (core.clone.impls.CloneU32.clone self.tpl)
  let r ← table.terms.Run.Insts.CoreCloneClone.clone self.run
  let e ← field.E.Insts.CoreCloneClone.clone self.coef
  ok { ty := i, tpl := i1, run := r, coef := e }

/-- Trait implementation: [aggregate_verify::table::terms::{impl core::clone::Clone for aggregate_verify::table::terms::Term<D>}]
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[reducible]
def _root_.aggregate_verify.table.terms.Term.Insts.CoreCloneClone (D : Std.Usize) : core.clone.Clone
  (table.terms.Term D) := {
  clone := table.terms.Term.Insts.CoreCloneClone.clone
}

/-- [aggregate_verify::table::terms::{impl core::clone::Clone for aggregate_verify::table::terms::Template<D>}::clone]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Template.Insts.CoreCloneClone.clone
  {D : Std.Usize} (self : table.terms.Template D) :
  Result (table.terms.Template D)
  := do
  let i ← lift (core.clone.impls.CloneU32.clone self.rb)
  let v ←
    alloc.vec.CloneVec.clone (BuiltinClone (Std.U8 × Std.U8 × Std.U8 × (field.E
      D))) self.entries
  ok { rb := i, entries := v }

/-- Trait implementation: [aggregate_verify::table::terms::{impl core::clone::Clone for aggregate_verify::table::terms::Template<D>}]
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[reducible]
def _root_.aggregate_verify.table.terms.Template.Insts.CoreCloneClone (D : Std.Usize) :
  core.clone.Clone (table.terms.Template D) := {
  clone := table.terms.Template.Insts.CoreCloneClone.clone
}

/-- [aggregate_verify::table::terms::{impl core::clone::Clone for aggregate_verify::table::terms::Terms<D>}::clone]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Terms.Insts.CoreCloneClone.clone
  {D : Std.Usize} (self : table.terms.Terms D) :
  Result (table.terms.Terms D)
  := do
  let i ← lift (core.clone.impls.CloneU32.clone self.mu_max)
  let i1 ← lift (core.clone.impls.CloneU32.clone self.m_max)
  let i2 ← lift (core.clone.impls.CloneU32.clone self.lty)
  let v ←
    alloc.vec.CloneVec.clone table.terms.TypeDims.Insts.CoreCloneClone
      self.types
  let v1 ←
    alloc.vec.CloneVec.clone (table.terms.Template.Insts.CoreCloneClone D)
      self.templates
  let v2 ←
    alloc.vec.CloneVec.clone (table.terms.Term.Insts.CoreCloneClone D)
      self.terms
  ok
    {
      mu_max := i,
      m_max := i1,
      lty := i2,
      types := v,
      templates := v1,
      terms := v2
    }

/-- [aggregate_verify::table::terms::ends_below]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.ends_below
  (start : Std.U64) (step : Std.U64) (len : Std.U64) (bits : Std.U32) :
  Result Bool
  := do
  let i ← len - 1#u64
  let o ← lift (U64.checked_mul step i)
  match o with
  | none => ok false
  | some x =>
    let i1 ← 1#u64 <<< bits
    if x < i1
    then let i2 ← 1#u64 <<< bits
         let i3 ← i2 - x
         ok (start < i3)
    else ok false

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::term_formed]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Terms.term_formed
  {D : Std.Usize} (self : table.terms.Terms D) (t : table.terms.Term D) :
  Result Bool
  := do
  let i ← lift (UScalar.cast .Usize t.ty)
  let i1 := alloc.vec.Vec.len self.types
  if i >= i1
  then ok false
  else
    let i2 ← lift (UScalar.cast .Usize t.tpl)
    let i3 := alloc.vec.Vec.len self.templates
    if i2 >= i3
    then ok false
    else
      let i4 ← lift (UScalar.cast .Usize t.ty)
      let ty ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          table.terms.TypeDims) self.types i4
      let i5 ← lift (UScalar.cast .Usize t.tpl)
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (table.terms.Template D)) self.templates i5
      if t1.rb != ty.rb
      then ok false
      else
        let b ← field.E.is_zero t.coef
        if b
        then ok false
        else
          if t.run.len = 0#u64
          then ok false
          else
            let b1 : Bool ←
              if t.run.sr = 0#u64
              then ok (t.run.sc = 0#u64)
              else ok false
            if b1 != (t.run.len = 1#u64)
            then ok false
            else
              let i6 ← ty.m - ty.rb
              let b2 ← table.terms.ends_below t.run.r0 t.run.sr t.run.len i6
              if b2
              then
                let i7 ← ty.mu - 6#u32
                table.terms.ends_below t.run.c0 t.run.sc t.run.len i7
              else ok false

/-- [aggregate_verify::table::terms::before]: loop body 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.terms.before_loop.body
  (a : Array Std.U64 11#usize) (b : Array Std.U64 11#usize) (i : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if i < 10#usize
  then
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    if i1 = i2
    then let i3 ← i + 1#usize
         ok (cont i3)
    else ok (done i)
  else ok (done i)

/-- [aggregate_verify::table::terms::before]: loop 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.terms.before_loop
  (a : Array Std.U64 11#usize) (b : Array Std.U64 11#usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun i1 => table.terms.before_loop.body a b i1)
    i

/-- [aggregate_verify::table::terms::before]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.before
  (a : Array Std.U64 11#usize) (b : Array Std.U64 11#usize) : Result Bool := do
  let i ← table.terms.before_loop a b 0#usize
  let i1 ← Array.index_usize a i
  let i2 ← Array.index_usize b i
  ok (i1 < i2)

/-- [aggregate_verify::table::terms::four]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.four
  {D : Std.Usize} (e : field.E D) : Result (Array Std.U64 4#usize) := do
  let i ← Array.index_usize e 0#usize
  let i1 ← Array.index_usize e 1#usize
  let i2 ← Array.index_usize e 2#usize
  if D > 3#usize
  then
    let i3 ← Array.index_usize e 3#usize
    ok (Array.make 4#usize [ i, i1, i2, i3 ])
  else ok (Array.make 4#usize [ i, i1, i2, 0#u64 ])

/-- [aggregate_verify::table::terms::term_key]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.term_key
  {D : Std.Usize} (t : table.terms.Term D) :
  Result (Array Std.U64 11#usize)
  := do
  let e ← table.terms.four t.coef
  let i ← lift (UScalar.cast .U64 t.ty)
  let i1 ← lift (UScalar.cast .U64 t.tpl)
  let i2 ← Array.index_usize e 0#usize
  let i3 ← Array.index_usize e 1#usize
  let i4 ← Array.index_usize e 2#usize
  let i5 ← Array.index_usize e 3#usize
  ok
    (Array.make 11#usize [
      i, i1, t.run.r0, t.run.sr, t.run.c0, t.run.sc, t.run.len, i2, i3, i4, i5
      ])

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::terms_formed]: loop body 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.terms.Terms.terms_formed_loop.body
  {D : Std.Usize} (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32)
  (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template D))
  (v2 : alloc.vec.Vec (table.terms.Term D))
  (iter : core.ops.range.Range Std.Usize) (pairs : Std.U64)
  (expanded : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i3 =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Term D)) v2 i3
    let b ←
      table.terms.Terms.term_formed
        {
          mu_max := i,
          m_max := i1,
          lty := i2,
          types := v,
          templates := v1,
          terms := v2
        } t
    if b
    then
      if t.run.len > pairs
      then ok (done false)
      else
        if i3 > 0#usize
        then
          let i4 ← i3 - 1#usize
          let t1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (table.terms.Term D)) v2 i4
          let a ← table.terms.term_key t1
          let a1 ← table.terms.term_key t
          let b1 ← table.terms.before a a1
          if b1
          then
            let i5 ← lift (UScalar.cast .Usize t.tpl)
            let t2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (table.terms.Template D)) v1 i5
            let i6 := alloc.vec.Vec.len t2.entries
            let i7 ← lift (UScalar.cast .U64 i6)
            let entries ← t.run.len * i7
            if entries > expanded
            then ok (done false)
            else
              let pairs1 ← pairs - t.run.len
              let expanded1 ← expanded - entries
              ok (cont (iter1, pairs1, expanded1))
          else ok (done false)
        else
          let i4 ← lift (UScalar.cast .Usize t.tpl)
          let t1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (table.terms.Template D)) v1 i4
          let i5 := alloc.vec.Vec.len t1.entries
          let i6 ← lift (UScalar.cast .U64 i5)
          let entries ← t.run.len * i6
          if entries > expanded
          then ok (done false)
          else
            let pairs1 ← pairs - t.run.len
            let expanded1 ← expanded - entries
            ok (cont (iter1, pairs1, expanded1))
    else ok (done false)

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::terms_formed]: loop 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.terms.Terms.terms_formed_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (i1 : Std.U32) (i2 : Std.U32) (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template D))
  (v2 : alloc.vec.Vec (table.terms.Term D)) (pairs : Std.U64)
  (expanded : Std.U64) :
  Result Bool
  := do
  loop
    (fun (iter1, pairs1, expanded1) => table.terms.Terms.terms_formed_loop.body
      i i1 i2 v v1 v2 iter1 pairs1 expanded1)
    (iter, pairs, expanded)

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::terms_formed]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Terms.terms_formed
  {D : Std.Usize} (self : table.terms.Terms D) : Result Bool := do
  let pairs ← 1#u64 <<< 30#i32
  let expanded ← 1#u64 <<< 26#i32
  let i := alloc.vec.Vec.len self.terms
  table.terms.Terms.terms_formed_loop { start := 0#usize, «end» := i }
    self.mu_max self.m_max self.lty self.types self.templates self.terms pairs
    expanded

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Template<D>}::formed]: loop body 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.terms.Template.formed_loop0.body
  {D : Std.Usize} (i : Std.U32)
  (v : alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D)))
  (iter : core.ops.range.Range Std.Usize) (least : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i1 =>
    let (sel, r, c, e) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        Std.U8 × Std.U8 × (field.E D))) v i1
    if sel >= 4#u8
    then ok (done false)
    else
      let i2 ← lift (UScalar.cast .U32 r)
      let i3 ← 1#u32 <<< i
      if i2 >= i3
      then ok (done false)
      else
        if c >= 64#u8
        then ok (done false)
        else
          let b ← field.E.is_zero e
          if b
          then ok (done false)
          else
            let i4 ← lift (UScalar.cast .U32 sel)
            let i5 ← 4096#u32 * i4
            let i6 ← lift (UScalar.cast .U32 r)
            let i7 ← 64#u32 * i6
            let i8 ← i5 + i7
            let i9 ← lift (UScalar.cast .U32 c)
            let «at» ← i8 + i9
            if «at» < least
            then ok (done false)
            else let least1 ← «at» + 1#u32
                 ok (cont (iter1, least1))

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Template<D>}::formed]: loop 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.terms.Template.formed_loop0
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D)))
  (least : Std.U32) :
  Result Bool
  := do
  loop
    (fun (iter1, least1) => table.terms.Template.formed_loop0.body i v iter1
      least1)
    (iter, least)

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Template<D>}::formed]: loop body 1:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.terms.Template.formed_loop1.body
  {D : Std.Usize} (i : Std.U32)
  (v : alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D)))
  (iter : core.ops.range.Range Std.Usize) (least : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i1 =>
    let (sel, r, c, e) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U8 ×
        Std.U8 × Std.U8 × (field.E D))) v i1
    if sel >= 4#u8
    then ok (done false)
    else
      let i2 ← lift (UScalar.cast .U32 r)
      let i3 ← 1#u32 <<< i
      if i2 >= i3
      then ok (done false)
      else
        if c >= 64#u8
        then ok (done false)
        else
          let b ← field.E.is_zero e
          if b
          then ok (done false)
          else
            let i4 ← lift (UScalar.cast .U32 sel)
            let i5 ← 4096#u32 * i4
            let i6 ← lift (UScalar.cast .U32 r)
            let i7 ← 64#u32 * i6
            let i8 ← i5 + i7
            let i9 ← lift (UScalar.cast .U32 c)
            let «at» ← i8 + i9
            if «at» < least
            then ok (done false)
            else let least1 ← «at» + 1#u32
                 ok (cont (iter1, least1))

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Template<D>}::formed]: loop 1:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.terms.Template.formed_loop1
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D)))
  (least : Std.U32) :
  Result Bool
  := do
  loop
    (fun (iter1, least1) => table.terms.Template.formed_loop1.body i v iter1
      least1)
    (iter, least)

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Template<D>}::formed]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Template.formed
  {D : Std.Usize} (self : table.terms.Template D) : Result Bool := do
  if self.rb = 5#u32
  then
    let b ← alloc.vec.Vec.is_empty Global self.entries
    if b
    then ok false
    else
      let i := alloc.vec.Vec.len self.entries
      table.terms.Template.formed_loop0 { start := 0#usize, «end» := i }
        self.rb self.entries 0#u32
  else
    if self.rb = 6#u32
    then
      let b ← alloc.vec.Vec.is_empty Global self.entries
      if b
      then ok false
      else
        let i := alloc.vec.Vec.len self.entries
        table.terms.Template.formed_loop1 { start := 0#usize, «end» := i }
          self.rb self.entries 0#u32
    else ok false

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::templates_formed]: loop body 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.terms.Terms.templates_formed_loop.body
  {D : Std.Usize} (v : alloc.vec.Vec (table.terms.Template D))
  (iter : core.ops.range.Range Std.Usize) (room : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let tp ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Template D)) v j
    let b ← table.terms.Template.formed tp
    if b
    then
      let i := alloc.vec.Vec.len tp.entries
      if i > room
      then ok (done false)
      else
        let i1 := alloc.vec.Vec.len tp.entries
        let room1 ← room - i1
        ok (cont (iter1, room1))
    else ok (done false)

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::templates_formed]: loop 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.terms.Terms.templates_formed_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (table.terms.Template D)) (room : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, room1) => table.terms.Terms.templates_formed_loop.body v iter1
      room1)
    (iter, room)

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::templates_formed]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Terms.templates_formed
  {D : Std.Usize} (self : table.terms.Terms D) : Result Bool := do
  let room ← 1#usize <<< 22#i32
  let i := alloc.vec.Vec.len self.templates
  table.terms.Terms.templates_formed_loop { start := 0#usize, «end» := i }
    self.templates room

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::types_formed]: loop body 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.terms.Terms.types_formed_loop.body
  (i : Std.U32) (i1 : Std.U32) (v : alloc.vec.Vec table.terms.TypeDims)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i2 =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        table.terms.TypeDims) v i2
    if t.mu > i
    then ok (done false)
    else
      if t.m > i1
      then ok (done false)
      else
        if t.mu < 6#u32
        then ok (done false)
        else
          if t.m < t.rb
          then ok (done false)
          else
            if t.rb = 5#u32
            then ok (cont iter1)
            else if t.rb = 6#u32
                 then ok (cont iter1)
                 else ok (done false)

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::types_formed]: loop 0:
    Source: 'aggregate/verify/src/table/terms.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.terms.Terms.types_formed_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (i1 : Std.U32)
  (v : alloc.vec.Vec table.terms.TypeDims) :
  Result Bool
  := do
  loop
    (fun iter1 => table.terms.Terms.types_formed_loop.body i i1 v iter1)
    iter

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::types_formed]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Terms.types_formed
  {D : Std.Usize} (self : table.terms.Terms D) : Result Bool := do
  let i := alloc.vec.Vec.len self.types
  table.terms.Terms.types_formed_loop { start := 0#usize, «end» := i }
    self.mu_max self.m_max self.types

/-- [aggregate_verify::table::terms::{aggregate_verify::table::terms::Terms<D>}::check_form]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.Terms.check_form
  {D : Std.Usize} (self : table.terms.Terms D) :
  Result (core.result.Result Unit base.Error)
  := do
  if self.lty > 16#u32
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    if self.mu_max > 29#u32
    then ok (core.result.Result.Err base.Error.Encoding)
    else
      if self.m_max > 30#u32
      then ok (core.result.Result.Err base.Error.Encoding)
      else
        if self.m_max < 6#u32
        then ok (core.result.Result.Err base.Error.Encoding)
        else
          let i := alloc.vec.Vec.len self.types
          let i1 ← 1#usize <<< self.lty
          if i != i1
          then ok (core.result.Result.Err base.Error.Encoding)
          else
            let i2 := alloc.vec.Vec.len self.terms
            let i3 ← 1#usize <<< 22#i32
            if i2 > i3
            then ok (core.result.Result.Err base.Error.Encoding)
            else
              let b ← table.terms.Terms.types_formed self
              if b
              then
                let b1 ← table.terms.Terms.templates_formed self
                if b1
                then
                  let b2 ← table.terms.Terms.terms_formed self
                  if b2
                  then ok (core.result.Result.Ok ())
                  else ok (core.result.Result.Err base.Error.Encoding)
                else ok (core.result.Result.Err base.Error.Encoding)
              else ok (core.result.Result.Err base.Error.Encoding)

/-- [aggregate_verify::table::terms::from_four]:
    Source: 'aggregate/verify/src/table/terms.rs' -/
def _root_.aggregate_verify.table.terms.from_four
  (D : Std.Usize) (w : Array Std.U64 4#usize) : Result (field.E D) := do
  let e ← field.E.ZERO D
  let i ← Array.index_usize w 0#usize
  let a ← Array.update e 0#usize i
  let i1 ← Array.index_usize w 1#usize
  let a1 ← Array.update a 1#usize i1
  let i2 ← Array.index_usize w 2#usize
  let (_, index_mut_back) ← Array.index_mut_usize a1 2#usize
  if D > 3#usize
  then
    let i3 ← Array.index_usize w 3#usize
    let a2 := index_mut_back i2
    let a3 ← Array.update a2 3#usize i3
    ok a3
  else let a2 := index_mut_back i2
       ok a2

end aggregate_verify
