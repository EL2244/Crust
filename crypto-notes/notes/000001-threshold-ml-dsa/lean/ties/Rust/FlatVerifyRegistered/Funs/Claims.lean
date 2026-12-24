-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::claims::powers_of_x]: loop body 0:
    Source: 'aggregate/flat-verify/src/claims.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.claims.powers_of_x_loop.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some b =>
    let i ← 1#u64 <<< b
    let e1 ← e.E.from_k i
    let all1 ← alloc.vec.Vec.push all e1
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::claims::powers_of_x]: loop 0:
    Source: 'aggregate/flat-verify/src/claims.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.claims.powers_of_x_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, all1) => claims.powers_of_x_loop.body iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::claims::powers_of_x]:
    Source: 'aggregate/flat-verify/src/claims.rs' -/
def _root_.aggregate_flat_verify_registered.claims.powers_of_x : Result (alloc.vec.Vec e.E) := do
  let all := alloc.vec.Vec.with_capacity e.E 64#usize
  claims.powers_of_x_loop { start := 0#usize, «end» := 64#usize } all

/-- [aggregate_flat_verify_registered::claims::{aggregate_flat_verify_registered::claims::BitWeights}::table]:
    Source: 'aggregate/flat-verify/src/claims.rs' -/
def _root_.aggregate_flat_verify_registered.claims.BitWeights.table
  (self : claims.BitWeights) : Result (alloc.vec.Vec e.E) := do
  match self with
  | claims.BitWeights.Eq p => let s := alloc.vec.Vec.deref p
                              e.eq_table s
  | claims.BitWeights.Word => claims.powers_of_x

/-- [aggregate_flat_verify_registered::claims::{aggregate_flat_verify_registered::claims::BitWeights}::fits]:
    Source: 'aggregate/flat-verify/src/claims.rs' -/
def _root_.aggregate_flat_verify_registered.claims.BitWeights.fits (self : claims.BitWeights) : Result Bool := do
  match self with
  | claims.BitWeights.Eq p => let i := alloc.vec.Vec.len p
                              ok (i = 6#usize)
  | claims.BitWeights.Word => ok true

/-- [aggregate_flat_verify_registered::claims::{aggregate_flat_verify_registered::claims::Claim}::split]:
    Source: 'aggregate/flat-verify/src/claims.rs' -/
def _root_.aggregate_flat_verify_registered.claims.Claim.split
  (self : claims.Claim) (layout : pins.Layout) :
  Result (Option ((alloc.vec.Vec e.E) × (alloc.vec.Vec e.E)))
  := do
  let i := alloc.vec.Vec.len self.slot
  if i != layout.slot_bits
  then ok none
  else
    let i1 := alloc.vec.Vec.len self.word
    if i1 != layout.word_bits
    then ok none
    else
      let b ← claims.BitWeights.fits self.bits
      if b
      then
        let word ← layout.word_bits - layout.column_word_bits
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            e.E) self.slot { «end» := layout.row_slot_bits }
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            e.E) self.word { «end» := word }
        let v ← joined e.E.Insts.CoreMarkerCopy s s1
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            e.E) self.word { start := word }
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            e.E) self.slot { start := layout.row_slot_bits }
        let v1 ← joined e.E.Insts.CoreMarkerCopy s2 s3
        ok (some (v, v1))
      else ok none

/-- [aggregate_flat_verify_registered::claims::half_claims]:
    Source: 'aggregate/flat-verify/src/claims.rs' -/
def _root_.aggregate_flat_verify_registered.claims.half_claims
  (link1 : link.BitClaim) (sample : claims.Sample) :
  Result (alloc.vec.Vec claims.Claim)
  := do
  let v ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone link1.slot
  let v1 ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone link1.word
  let v2 ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone link1.bit
  let v3 ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone sample.slot
  let v4 ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone sample.word
  let both ←
    alloc.vec.Vec.push (alloc.vec.Vec.new claims.Claim)
      ({
         slot := v3,
         word := v4,
         bits := claims.BitWeights.Word,
         value := sample.value
       } : claims.Claim)
  alloc.vec.Vec.push both
    ({
       slot := v,
       word := v1,
       bits := (claims.BitWeights.Eq v2),
       value := link1.value
     } : claims.Claim)

end aggregate_flat_verify_registered
