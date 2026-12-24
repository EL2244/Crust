-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelped.Types
import Rust.PingoHelped.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::rows::{impl core::cmp::PartialEq<glaze_helped::rows::Kind> for glaze_helped::rows::Kind}::eq]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : rows.Kind) (other : rows.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze_helped::rows::{impl core::cmp::PartialEq<glaze_helped::rows::Kind> for glaze_helped::rows::Kind}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
impl_def rows.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq rows.Kind
  rows.Kind := {
  eq := rows.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    rows.Kind.Insts.CoreCmpPartialEqKind
}

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::named]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.named (self : rows.Row) : Result Bool := do
  core.cmp.PartialEq.ne.trait_default rows.Kind.Insts.CoreCmpPartialEqKind
    self.kind rows.Kind.Ramp

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::named]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.named (self : rows.Plan) : Result Bool := do
  if self.forms != 0#u8
  then ok true
  else rows.Row.named self.row

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::turns]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.turns (self : rows.Row) : Result Std.Usize := do
  let b ← rows.Row.named self
  if b
  then ok 1#usize
  else pingo.params.Row.turns self.base

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::turns]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.turns (self : rows.Plan) : Result Std.Usize := do
  let b ← rows.Plan.named self
  if b
  then ok 1#usize
  else rows.Row.turns self.row

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::forms]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.impl.forms (self : rows.Plan) : Result Std.U8 := do
  ok self.forms

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::row]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.impl.row (self : rows.Plan) : Result rows.Row := do
  ok self.row

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::all]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.all (self : rows.Plan) : Result Std.U64 := do
  let i ← 1#u64 <<< self.row.base.n
  i - 1#u64

/-- [glaze_helped::rows::size]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.size (set : Std.U64) : Result Std.Usize := do
  let i ← core.num.U64.count_ones set
  ok (UScalar.cast .Usize i)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::can_be_active]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.can_be_active_loop.body
  (r : rows.Row) (v : alloc.vec.Vec Std.U64) (set : Std.U64)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (rows.Row ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, fine))
  | some m =>
    let b ← rows.Kind.Insts.CoreCmpPartialEqKind.eq r.kind rows.Kind.Triangle
    let corners ← if b
                  then do
                       let i ← m + 1#usize
                       ok (i = count)
                  else ok false
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let i1 ← lift (set &&& i)
    let i2 ← rows.size i1
    let i3 ← if corners
             then ok 2#usize
             else ok 1#usize
    ok (cont (iter1, fine && (i2 = i3)))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::can_be_active]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.can_be_active_loop
  (iter : core.ops.range.Range Std.Usize) (r : rows.Row)
  (v : alloc.vec.Vec Std.U64) (set : Std.U64) (count : Std.Usize) (fine : Bool)
  :
  Result (rows.Row × Bool)
  := do
  loop
    (fun (iter1, fine1) => rows.Plan.can_be_active_loop.body r v set count
      iter1 fine1)
    (iter, fine)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::can_be_active]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.can_be_active
  (self : rows.Plan) (set : Std.U64) : Result Bool := do
  let count := alloc.vec.Vec.len self.lists
  let i ← rows.Plan.all self
  let i1 ← lift (~~~ i)
  let i2 ← lift (set &&& i1)
  let (r, fine) ←
    rows.Plan.can_be_active_loop { start := 0#usize, «end» := count } 
      self.row self.lists set count (i2 = 0#u64)
  if fine
  then let i3 ← rows.size set
       ok (i3 = r.base.active)
  else ok false

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::is_open]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.is_open (self : rows.Plan) : Result Bool := do
  if self.row.base.t < self.row.base.n
  then ok (¬ self.closed)
  else ok false

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::approving]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.approving
  (self : rows.Plan) (set : Std.U64) (signers : Std.U64) : Result Bool := do
  let b ← rows.Plan.is_open self
  let signers1 ← if b
                 then rows.Plan.all self
                 else ok signers
  let i ← lift (~~~ signers1)
  let i1 ← lift (set &&& i)
  if i1 = 0#u64
  then let i2 ← rows.size set
       ok (i2 = self.approvers)
  else ok false

end glaze_helped
