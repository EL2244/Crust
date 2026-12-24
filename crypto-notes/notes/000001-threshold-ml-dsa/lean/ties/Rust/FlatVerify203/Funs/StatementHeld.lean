-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Keys
import Rust.FlatVerify203.Funs.Pins
import Rust.FlatVerify203.Funs.Primes
import Rust.FlatVerify203.Funs.Statement
import Rust.FlatVerify203.Funs.StatementHeldPlain
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::statement::held::{aggregate_flat_verify_203::statement::held::Statement<'a>}::count]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Statement.count
  (self : statement.held.Statement) : Result Std.Usize := do
  ok (Slice.len self.indices)

/-- [aggregate_flat_verify_203::statement::held::{aggregate_flat_verify_203::statement::held::Statement<'a>}::new]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Statement.new
  (pin : pins.Pin) (held1 : keys.Held) (bitmap : Slice Std.U8)
  (indices : Slice Std.Usize) (w1 : Slice (Array Std.U8 768#usize))
  (ct : Slice Std.U8) (hashed : statement.held.Hashed) :
  Result statement.held.Statement
  := do
  let s := alloc.vec.Vec.deref hashed.mu
  let s1 := alloc.vec.Vec.deref hashed.challenges
  ok { pin, held := held1, bitmap, indices, mu := s, w1, challenges := s1, ct }

/-- [aggregate_flat_verify_203::statement::held::with_matrices]: loop body 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.statement.held.with_matrices_loop.body
  (held1 : keys.Held) (indices : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let s ← keys.Held.impl.keys held1
    let i ← Slice.index_usize indices j
    let k ← Slice.index_usize s i
    let b ← keys.Key.has_short_matrix k
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_flat_verify_203::statement::held::with_matrices]: loop 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.statement.held.with_matrices_loop
  (iter : core.ops.range.Range Std.Usize) (held1 : keys.Held)
  (indices : Slice Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => statement.held.with_matrices_loop.body held1 indices iter1)
    iter

/-- [aggregate_flat_verify_203::statement::held::with_matrices]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.with_matrices
  (held1 : keys.Held) (indices : Slice Std.Usize) : Result Bool := do
  let i := Slice.len indices
  statement.held.with_matrices_loop { start := 0#usize, «end» := i } held1
    indices

/-- [aggregate_flat_verify_203::statement::held::addresses]: loop body 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.statement.held.addresses_loop.body
  (held1 : keys.Held) (indices : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let s ← keys.Held.impl.keys held1
    let i ← Slice.index_usize indices j
    let k ← Slice.index_usize s i
    let i1 ← keys.Key.address k
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::statement::held::addresses]: loop 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.statement.held.addresses_loop
  (iter : core.ops.range.Range Std.Usize) (held1 : keys.Held)
  (indices : Slice Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => statement.held.addresses_loop.body held1 indices
      iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::statement::held::addresses]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.addresses
  (held1 : keys.Held) (indices : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len indices
  statement.held.addresses_loop { start := 0#usize, «end» := i } held1 indices
    (alloc.vec.Vec.new Std.U64)

/-- [aggregate_flat_verify_203::statement::held::listed]: loop body 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.statement.held.listed_loop.body
  (indices : Slice Std.Usize) (keys1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let i ← Slice.index_usize indices j
    if i >= keys1
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_flat_verify_203::statement::held::listed]: loop 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.statement.held.listed_loop
  (iter : core.ops.range.Range Std.Usize) (indices : Slice Std.Usize)
  (keys1 : Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => statement.held.listed_loop.body indices keys1 iter1)
    iter

/-- [aggregate_flat_verify_203::statement::held::listed]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.listed
  (indices : Slice Std.Usize) (keys1 : Std.Usize) : Result Bool := do
  let i := Slice.len indices
  statement.held.listed_loop { start := 0#usize, «end» := i } indices keys1

/-- [aggregate_flat_verify_203::statement::held::admit]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.admit
  {T0 : Type} (TextsInst : statement.held.Texts T0) (pin : pins.Pin)
  (held1 : keys.Held) (indices : Slice Std.Usize) (messages : T0) :
  Result (core.result.Result Unit Refused)
  := do
  let s ← keys.Held.impl.keys held1
  let keys1 := Slice.len s
  let o ← TextsInst.count messages
  let counted : Bool ←
    match o with
    | none => ok true
    | some count => ok (count = keys1)
  if counted
  then
    let b ← statement.held.listed indices keys1
    if b
    then
      let b1 ← pins.Pin.digested pin
      if b1
      then
        let v ← statement.held.addresses held1 indices
        let b2 ← statement.held.plain.apart v
        if b2
        then
          let b3 ← statement.held.with_matrices held1 indices
          if b3
          then ok (core.result.Result.Ok ())
          else ok (core.result.Result.Err Refused.Address)
        else ok (core.result.Result.Err Refused.Address)
      else ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Refused.Unsupported)
  else ok (core.result.Result.Err Refused.Unsupported)

/-- [aggregate_flat_verify_203::statement::held::{aggregate_flat_verify_203::statement::held::Hashed}::new]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Hashed.new
  {T0 : Type} {T1 : Type} (runRunnerInst : run.Runner T0) (TextsInst :
  statement.held.Texts T1) (run1 : T0) (pin : pins.Pin) (held1 : keys.Held)
  (indices : Slice Std.Usize) (messages : T1)
  (w1 : Slice (Array Std.U8 768#usize)) (ct : Slice Std.U8) :
  Result (core.result.Result statement.held.Hashed Refused)
  := do
  let b ← core.slice.Slice.is_empty indices
  if b
  then ok (core.result.Result.Err Refused.Unsupported)
  else
    let i := Slice.len indices
    let i1 ← pins.Pin.slots pin i
    let i2 ← 1#usize <<< pin.n
    if i1 > i2
    then ok (core.result.Result.Err Refused.Unsupported)
    else
      let r ← statement.held.admit TextsInst pin held1 indices messages
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b1 ←
          pins.Form.Insts.CoreCmpPartialEqForm.eq pin.form pins.Form.Half
        let clear ← if b1
                    then ok (Slice.len indices)
                    else ok 0#usize
        let i3 := Slice.len w1
        if i3 != clear
        then
          ok (core.result.Result.Err (Refused.Proof check.Check.ObjectShort))
        else
          let i4 := Slice.len ct
          let i5 ← primes.ct_bytes pin
          if i4 != i5
          then
            ok (core.result.Result.Err (Refused.Proof check.Check.ObjectShort))
          else
            let mu ←
              statement.held.plain.representatives runRunnerInst TextsInst run1
                held1 indices messages
            let s := alloc.vec.Vec.deref mu
            let challenges ←
              statement.held.plain.challenges runRunnerInst run1 s w1
            ok (core.result.Result.Ok { mu, challenges })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          statement.held.Hashed (core.convert.FromSame Refused) residual

/-- [aggregate_flat_verify_203::statement::held::put_clear]: loop body 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.statement.held.put_clear_loop.body
  (challenges : Slice (Array Std.U8 48#usize))
  (w1 : Slice (Array Std.U8 768#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize challenges j
    let s ← lift (Array.to_slice a)
    let out1 ← statement.put_words out s
    let a1 ← Slice.index_usize w1 j
    let s1 ← lift (Array.to_slice a1)
    let out2 ← statement.put_words out1 s1
    ok (cont (iter1, out2))

/-- [aggregate_flat_verify_203::statement::held::put_clear]: loop 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.statement.held.put_clear_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (challenges : Slice (Array Std.U8 48#usize))
  (w1 : Slice (Array Std.U8 768#usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => statement.held.put_clear_loop.body challenges w1
      iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_203::statement::held::put_clear]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.put_clear
  (out : alloc.vec.Vec Std.U64) (challenges : Slice (Array Std.U8 48#usize))
  (w1 : Slice (Array Std.U8 768#usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len w1
  statement.held.put_clear_loop { start := 0#usize, «end» := i } out challenges
    w1

/-- [aggregate_flat_verify_203::statement::held::put_representatives]: loop body 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.statement.held.put_representatives_loop.body
  (mu : Slice (Array Std.U8 64#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize mu j
    let s ← lift (Array.to_slice a)
    let out1 ← statement.put_words out s
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_203::statement::held::put_representatives]: loop 0:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.statement.held.put_representatives_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (mu : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => statement.held.put_representatives_loop.body mu iter1
      out1)
    (iter, out)

/-- [aggregate_flat_verify_203::statement::held::put_representatives]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.put_representatives
  (out : alloc.vec.Vec Std.U64) (mu : Slice (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len mu
  statement.held.put_representatives_loop { start := 0#usize, «end» := i } out
    mu

/-- [aggregate_flat_verify_203::statement::held::{aggregate_flat_verify_203::statement::held::Statement<'a>}::words]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Statement.words
  (self : statement.held.Statement) : Result (alloc.vec.Vec Std.U64) := do
  let s ← keys.Held.impl.keys self.held
  let i := Slice.len s
  let i1 ← lift (UScalar.cast .U64 i)
  let o ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i1
  let o1 ← statement.put_words o self.bitmap
  let i2 ← statement.held.Statement.count self
  let i3 ← lift (UScalar.cast .U64 i2)
  let o2 ← alloc.vec.Vec.push o1 i3
  let a ← keys.Held.impl.digest self.held
  let s1 ← lift (Array.to_slice a)
  let o3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 o2 s1
  let o4 ← statement.held.put_representatives o3 self.mu
  let o5 ← statement.held.put_clear o4 self.challenges self.w1
  statement.put_words o5 self.ct

/-- [aggregate_flat_verify_203::statement::held::{aggregate_flat_verify_203::statement::held::Statement<'a>}::slots]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Statement.slots
  (self : statement.held.Statement) : Result Std.Usize := do
  let i ← statement.held.Statement.count self
  pins.Pin.slots self.pin i

/-- [aggregate_flat_verify_203::statement::held::{aggregate_flat_verify_203::statement::held::Statement<'a>}::signer]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Statement.signer
  (self : statement.held.Statement) (j : Std.Usize) : Result keys.Key := do
  let s ← keys.Held.impl.keys self.held
  let i ← Slice.index_usize self.indices j
  Slice.index_usize s i

/-- [aggregate_flat_verify_203::statement::held::{impl core::clone::Clone for aggregate_flat_verify_203::statement::held::Messages<'a>}::clone]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Messages.Insts.CoreCloneClone.clone
  (self : statement.held.Messages) : Result statement.held.Messages := do
  ok self

/-- Trait implementation: [aggregate_flat_verify_203::statement::held::{impl core::clone::Clone for aggregate_flat_verify_203::statement::held::Messages<'a>}]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.statement.held.Messages.Insts.CoreCloneClone : core.clone.Clone
  statement.held.Messages := {
  clone := statement.held.Messages.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_flat_verify_203::statement::held::{impl core::marker::Copy for aggregate_flat_verify_203::statement::held::Messages<'a>}]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.statement.held.Messages.Insts.CoreMarkerCopy : core.marker.Copy
  statement.held.Messages := {
  cloneInst := statement.held.Messages.Insts.CoreCloneClone
}

/-- [aggregate_flat_verify_203::statement::held::{aggregate_flat_verify_203::statement::held::Messages<'a>}::listed]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Messages.listed
  (self : statement.held.Messages) : Result (Option Std.Usize) := do
  match self with
  | statement.held.Messages.One _ => ok none
  | statement.held.Messages.ByIndex all => let i := Slice.len all
                                           ok (some i)

/-- [aggregate_flat_verify_203::statement::held::{aggregate_flat_verify_203::statement::held::Messages<'a>}::at]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Messages.at
  (self : statement.held.Messages) (index : Std.Usize) :
  Result (Slice Std.U8)
  := do
  match self with
  | statement.held.Messages.One m => ok m
  | statement.held.Messages.ByIndex all =>
    let m ← Slice.index_usize all index
    let _ ← Slice.index_usize all index
    ok m

/-- [aggregate_flat_verify_203::statement::held::{impl aggregate_flat_verify_203::statement::held::Texts for aggregate_flat_verify_203::statement::held::Messages<'_0>}::of]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Messages.Insts.Aggregate_flat_verify_203StatementHeldTexts.of
  (self : statement.held.Messages) (index : Std.Usize) :
  Result (Slice Std.U8)
  := do
  statement.held.Messages.at self index

/-- [aggregate_flat_verify_203::statement::held::{impl aggregate_flat_verify_203::statement::held::Texts for aggregate_flat_verify_203::statement::held::Messages<'_0>}::count]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Messages.Insts.Aggregate_flat_verify_203StatementHeldTexts.count
  (self : statement.held.Messages) : Result (Option Std.Usize) := do
  statement.held.Messages.listed self

/-- Trait implementation: [aggregate_flat_verify_203::statement::held::{impl aggregate_flat_verify_203::statement::held::Texts for aggregate_flat_verify_203::statement::held::Messages<'_0>}]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.statement.held.Messages.Insts.Aggregate_flat_verify_203StatementHeldTexts :
  statement.held.Texts statement.held.Messages := {
  count :=
    statement.held.Messages.Insts.Aggregate_flat_verify_203StatementHeldTexts.count
  of :=
    statement.held.Messages.Insts.Aggregate_flat_verify_203StatementHeldTexts.of
}

/-- [aggregate_flat_verify_203::statement::held::{impl core::clone::Clone for aggregate_flat_verify_203::statement::held::Statement<'a>}::clone]:
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
def _root_.aggregate_flat_verify_203.statement.held.Statement.Insts.CoreCloneClone.clone
  (self : statement.held.Statement) : Result statement.held.Statement := do
  ok self

/-- Trait implementation: [aggregate_flat_verify_203::statement::held::{impl core::clone::Clone for aggregate_flat_verify_203::statement::held::Statement<'a>}]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.statement.held.Statement.Insts.CoreCloneClone : core.clone.Clone
  statement.held.Statement := {
  clone := statement.held.Statement.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_flat_verify_203::statement::held::{impl core::marker::Copy for aggregate_flat_verify_203::statement::held::Statement<'a>}]
    Source: 'aggregate/flat-verify/src/statement/held.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.statement.held.Statement.Insts.CoreMarkerCopy : core.marker.Copy
  statement.held.Statement := {
  cloneInst := statement.held.Statement.Insts.CoreCloneClone
}

end aggregate_flat_verify_203
