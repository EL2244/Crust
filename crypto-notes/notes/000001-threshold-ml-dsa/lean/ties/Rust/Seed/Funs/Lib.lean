-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::{impl core::clone::Clone for varve::Abort}::clone]:
    Source: 'varve/src/lib.rs' -/
def _root_.varve.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [varve::{impl core::clone::Clone for varve::Abort}]
    Source: 'varve/src/lib.rs' -/
@[reducible]
def _root_.varve.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [varve::{impl core::marker::Copy for varve::Abort}]
    Source: 'varve/src/lib.rs' -/
@[reducible]
def _root_.varve.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- [varve::{impl core::fmt::Debug for varve::Abort}::fmt]:
    Source: 'varve/src/lib.rs' -/
def _root_.varve.Abort.Insts.CoreFmtDebug.fmt
  (self : Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | Abort.Malformed => core.fmt.Formatter.write_str f (Rust.toStr "Malformed")
  | Abort.TooFew => core.fmt.Formatter.write_str f (Rust.toStr "TooFew")
  | Abort.Order => core.fmt.Formatter.write_str f (Rust.toStr "Order")
  | Abort.Signing => core.fmt.Formatter.write_str f (Rust.toStr "Signing")

/-- Trait implementation: [varve::{impl core::fmt::Debug for varve::Abort}]
    Source: 'varve/src/lib.rs' -/
@[reducible]
def _root_.varve.Abort.Insts.CoreFmtDebug : core.fmt.Debug Abort := {
  fmt := Abort.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [varve::{impl core::marker::StructuralPartialEq for varve::Abort}]
    Source: 'varve/src/lib.rs' -/
@[reducible]
def _root_.varve.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- [varve::{impl core::cmp::PartialEq<varve::Abort> for varve::Abort}::eq]:
    Source: 'varve/src/lib.rs' -/
def _root_.varve.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : Abort) (other : Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [varve::{impl core::cmp::PartialEq<varve::Abort> for varve::Abort}]
    Source: 'varve/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [varve::{impl core::cmp::Eq for varve::Abort}::assert_fields_are_eq]:
    Source: 'varve/src/lib.rs' -/
def _root_.varve.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [varve::{impl core::cmp::Eq for varve::Abort}]
    Source: 'varve/src/lib.rs' -/
@[reducible]
def _root_.varve.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [varve::named]: loop body 1:
    Source: 'varve/src/lib.rs' -/
@[rust_loop_body]
def _root_.varve.named_loop0_loop0.body
  (signed : Slice (Array Std.U8 32#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count1)
  | some l =>
    let a ← Slice.index_usize signed l
    let a1 ← Slice.index_usize signed i
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
    if b
    then let count2 ← count1 + 1#usize
         ok (cont (iter1, count2))
    else ok (cont (iter1, count1))

/-- [varve::named]: loop 1:
    Source: 'varve/src/lib.rs' -/
@[rust_loop]
def named_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (signed : Slice (Array Std.U8 32#usize)) (i : Std.Usize) (count1 : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count2) => named_loop0_loop0.body signed i iter1 count2)
    (iter, count1)

/-- [varve::named]: loop body 0:
    Source: 'varve/src/lib.rs' -/
@[rust_loop_body]
def _root_.varve.named_loop0.body
  (setup1 : setup.Setup) (signed : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option (Array Std.U8
    32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let i1 := Slice.len signed
    let count1 ←
      named_loop0_loop0 { start := 0#usize, «end» := i1 } signed i 0#usize
    if count1 >= setup1.t
    then
      let a := Array.repeat 32#usize 0#u8
      let a1 ← Slice.index_usize signed i
      let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a1 a
      if b
      then let a2 ← Slice.index_usize signed i
           ok (done (some a2))
      else ok (cont iter1)
    else ok (cont iter1)

/-- [varve::named]: loop 0:
    Source: 'varve/src/lib.rs' -/
@[rust_loop]
def named_loop0
  (iter : core.ops.range.Range Std.Usize) (setup1 : setup.Setup)
  (signed : Slice (Array Std.U8 32#usize)) :
  Result (Option (Array Std.U8 32#usize))
  := do
  loop
    (fun iter1 => named_loop0.body setup1 signed iter1)
    iter

/-- [varve::named]:
    Source: 'varve/src/lib.rs' -/
def named
  (setup1 : setup.Setup) (signed : Slice (Array Std.U8 32#usize)) :
  Result (Option (Array Std.U8 32#usize))
  := do
  let i := Slice.len signed
  named_loop0 { start := 0#usize, «end» := i } setup1 signed

end varve
