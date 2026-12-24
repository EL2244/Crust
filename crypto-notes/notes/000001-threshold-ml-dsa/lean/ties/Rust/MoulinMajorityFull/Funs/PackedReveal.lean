-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.PackedReveal
import Rust.MoulinMajorityFull.Types.Quorum
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::reveal::{moulin_majority_full::packed::reveal::Reveal}::len]:
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
def _root_.moulin_majority_full.packed.reveal.Reveal.len
  (self : packed.reveal.Reveal) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.covers)

/-- [moulin_majority_full::packed::reveal::{moulin_majority_full::packed::reveal::Kind}::side]:
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
def _root_.moulin_majority_full.packed.reveal.Kind.side
  (self : packed.reveal.Kind) : Result Std.Usize := do
  match self with
  | packed.reveal.Kind.Square => ok 0#usize
  | packed.reveal.Kind.Masked => ok 0#usize
  | packed.reveal.Kind.Mixed => ok 0#usize
  | packed.reveal.Kind.Nx => ok 1#usize
  | packed.reveal.Kind.Tie => ok 2#usize
  | packed.reveal.Kind.Good => ok 2#usize

/-- [moulin_majority_full::packed::reveal::{impl core::cmp::PartialEq<moulin_majority_full::packed::reveal::Kind> for moulin_majority_full::packed::reveal::Kind}::eq]:
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
def _root_.moulin_majority_full.packed.reveal.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : packed.reveal.Kind) (other : packed.reveal.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [moulin_majority_full::packed::reveal::{moulin_majority_full::packed::reveal::Reveal}::replies]:
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
def _root_.moulin_majority_full.packed.reveal.Reveal.replies
  (self : packed.reveal.Reveal) (k : Std.Usize) : Result Std.Usize := do
  let i ← packed.reveal.Kind.side self.kind
  if i > 0#usize
  then let i1 ← packed.reveal.Reveal.len self
       k * i1
  else
    let b ←
      packed.reveal.Kind.Insts.CoreCmpPartialEqKind.eq self.kind
        packed.reveal.Kind.Square
    if b
    then let i1 ← packed.reveal.Reveal.len self
         2#usize * i1
    else packed.reveal.Reveal.len self

/-- [moulin_majority_full::packed::reveal::counts]: loop body 0:
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.reveal.counts_loop.body
  (reveals : Slice packed.reveal.Reveal) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sides : Array Std.Usize 3#usize)
  (revealed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    3#usize) × Std.Usize) ((Array Std.Usize 3#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sides, revealed))
  | some i =>
    let r ← Slice.index_usize reveals i
    let i1 ← packed.reveal.Reveal.replies r k
    let r1 ← Slice.index_usize reveals i
    let i2 ← packed.reveal.Kind.side r1.kind
    let i3 ← Array.index_usize sides i2
    let i4 ← i3 + i1
    let a ← Array.update sides i2 i4
    let r2 ← Slice.index_usize reveals i
    let i5 ← packed.reveal.Reveal.len r2
    let revealed1 ← revealed + i5
    ok (cont (iter1, a, revealed1))

/-- [moulin_majority_full::packed::reveal::counts]: loop 0:
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.reveal.counts_loop
  (iter : core.ops.range.Range Std.Usize)
  (reveals : Slice packed.reveal.Reveal) (k : Std.Usize)
  (sides : Array Std.Usize 3#usize) (revealed : Std.Usize) :
  Result ((Array Std.Usize 3#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, sides1, revealed1) => packed.reveal.counts_loop.body reveals k
      iter1 sides1 revealed1)
    (iter, sides, revealed)

/-- [moulin_majority_full::packed::reveal::counts]:
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
def _root_.moulin_majority_full.packed.reveal.counts
  (reveals : Slice packed.reveal.Reveal) (k : Std.Usize) :
  Result ((Array Std.Usize 3#usize) × Std.Usize)
  := do
  let sides := Array.repeat 3#usize 0#usize
  let i := Slice.len reveals
  packed.reveal.counts_loop { start := 0#usize, «end» := i } reveals k sides
    0#usize

/-- [moulin_majority_full::packed::reveal::{impl core::clone::Clone for moulin_majority_full::packed::reveal::Kind}::clone]:
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
def _root_.moulin_majority_full.packed.reveal.Kind.Insts.CoreCloneClone.clone
  (self : packed.reveal.Kind) : Result packed.reveal.Kind := do
  ok self

/-- [moulin_majority_full::packed::reveal::{impl core::clone::Clone for moulin_majority_full::packed::reveal::Reveal}::clone]:
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
def _root_.moulin_majority_full.packed.reveal.Reveal.Insts.CoreCloneClone.clone
  (self : packed.reveal.Reveal) : Result packed.reveal.Reveal := do
  let k ← packed.reveal.Kind.Insts.CoreCloneClone.clone self.kind
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.covers
  ok { kind := k, covers := v }

/-- Trait implementation: [moulin_majority_full::packed::reveal::{impl core::clone::Clone for moulin_majority_full::packed::reveal::Reveal}]
    Source: 'moulin/majority-full/src/packed/reveal.rs' -/
@[reducible]
def _root_.moulin_majority_full.packed.reveal.Reveal.Insts.CoreCloneClone : core.clone.Clone
  packed.reveal.Reveal := {
  clone := packed.reveal.Reveal.Insts.CoreCloneClone.clone
}

end moulin_majority_full
