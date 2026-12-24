-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.AllocSrcVecMod
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::adder::{impl core::clone::Clone for nunatak_stateless::adder::Role}::clone]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Role.Insts.CoreCloneClone.clone
  (self : adder.Role) : Result adder.Role := do
  ok self

/-- Trait implementation: [nunatak_stateless::adder::{impl core::clone::Clone for nunatak_stateless::adder::Role}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Role.Insts.CoreCloneClone : core.clone.Clone adder.Role := {
  clone := adder.Role.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::adder::{impl core::marker::Copy for nunatak_stateless::adder::Role}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Role.Insts.CoreMarkerCopy : core.marker.Copy adder.Role := {
  cloneInst := adder.Role.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::adder::{impl core::marker::StructuralPartialEq for nunatak_stateless::adder::Role}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Role.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq adder.Role := {
}

/-- [nunatak_stateless::adder::{impl core::cmp::PartialEq<nunatak_stateless::adder::Role> for nunatak_stateless::adder::Role}::eq]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Role.Insts.CoreCmpPartialEqRole.eq
  (self : adder.Role) (other : adder.Role) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [nunatak_stateless::adder::{impl core::cmp::PartialEq<nunatak_stateless::adder::Role> for nunatak_stateless::adder::Role}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
impl_def adder.Role.Insts.CoreCmpPartialEqRole : core.cmp.PartialEq adder.Role
  adder.Role := {
  eq := adder.Role.Insts.CoreCmpPartialEqRole.eq
  ne := core.cmp.PartialEq.ne.trait_default
    adder.Role.Insts.CoreCmpPartialEqRole
}

/-- [nunatak_stateless::adder::{impl core::cmp::Eq for nunatak_stateless::adder::Role}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Role.Insts.CoreCmpEq.assert_fields_are_eq
  (self : adder.Role) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::adder::{impl core::cmp::Eq for nunatak_stateless::adder::Role}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Role.Insts.CoreCmpEq : core.cmp.Eq adder.Role := {
  partialEqInst := adder.Role.Insts.CoreCmpPartialEqRole
  assert_fields_are_eq := adder.Role.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::adder::role_place]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.role_place (role : adder.Role) : Result Std.Usize := do
  match role with
  | adder.Role.Dealer => ok 0#usize
  | adder.Role.First => ok 1#usize
  | adder.Role.Second => ok 2#usize

/-- [nunatak_stateless::adder::{impl core::clone::Clone for nunatak_stateless::adder::Plan}::clone]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Plan.Insts.CoreCloneClone.clone
  (self : adder.Plan) : Result adder.Plan := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.low)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.top)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.digits
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      core.clone.CloneUsize) self.nodes
  ok { low := i, top := i1, digits := v, nodes := v1 }

/-- Trait implementation: [nunatak_stateless::adder::{impl core::clone::Clone for nunatak_stateless::adder::Plan}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Plan.Insts.CoreCloneClone : core.clone.Clone adder.Plan := {
  clone := adder.Plan.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::adder::{impl core::marker::StructuralPartialEq for nunatak_stateless::adder::Plan}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Plan.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq adder.Plan := {
}

/-- [nunatak_stateless::adder::{impl core::cmp::PartialEq<nunatak_stateless::adder::Plan> for nunatak_stateless::adder::Plan}::eq]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Plan.Insts.CoreCmpPartialEqPlan.eq
  (self : adder.Plan) (other : adder.Plan) : Result Bool := do
  if self.low = other.low
  then
    if self.top = other.top
    then
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize
          self.digits other.digits
      if b
      then
        alloc.vec.partial_eq.PartialEqVec.eq (core.cmp.PartialEqVec
          core.cmp.PartialEqUsize) self.nodes other.nodes
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [nunatak_stateless::adder::{impl core::cmp::PartialEq<nunatak_stateless::adder::Plan> for nunatak_stateless::adder::Plan}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
impl_def adder.Plan.Insts.CoreCmpPartialEqPlan : core.cmp.PartialEq adder.Plan
  adder.Plan := {
  eq := adder.Plan.Insts.CoreCmpPartialEqPlan.eq
  ne := core.cmp.PartialEq.ne.trait_default
    adder.Plan.Insts.CoreCmpPartialEqPlan
}

/-- [nunatak_stateless::adder::{impl core::cmp::Eq for nunatak_stateless::adder::Plan}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Plan.Insts.CoreCmpEq.assert_fields_are_eq
  (self : adder.Plan) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::adder::{impl core::cmp::Eq for nunatak_stateless::adder::Plan}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Plan.Insts.CoreCmpEq : core.cmp.Eq adder.Plan := {
  partialEqInst := adder.Plan.Insts.CoreCmpPartialEqPlan
  assert_fields_are_eq := adder.Plan.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_stateless::adder::NONCE_SERIAL]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.adder.NONCE_SERIAL : Std.Usize := 0#usize

/-- [nunatak_stateless::adder::COMMIT_SERIAL]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.adder.COMMIT_SERIAL : Std.Usize := 1#usize

/-- [nunatak_stateless::adder::NONCE_PAIRS]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.adder.NONCE_PAIRS : Std.Usize := 2#usize

/-- [nunatak_stateless::adder::COMMIT_GROUPS]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.adder.COMMIT_GROUPS : Std.Usize := 3#usize

/-- [nunatak_stateless::adder::plan_of]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.plan_of (which : Std.Usize) : Result adder.Plan := do
  if which = adder.NONCE_SERIAL
  then
    let s ← lift (Array.to_slice (Array.make 2#usize [ 0#usize, 1#usize ]))
    let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize s
    let nodes ←
      alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)) v
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ 6#usize, 2#usize ]))
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s1
    let nodes1 ← alloc.vec.Vec.push nodes v1
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ 7#usize, 3#usize ]))
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s2
    let nodes2 ← alloc.vec.Vec.push nodes1 v2
    let s3 ← lift (Array.to_slice (Array.make 2#usize [ 8#usize, 4#usize ]))
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s3
    let nodes3 ← alloc.vec.Vec.push nodes2 v3
    let s4 ← lift (Array.to_slice (Array.make 2#usize [ 9#usize, 5#usize ]))
    let v4 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s4
    let nodes4 ← alloc.vec.Vec.push nodes3 v4
    let s5 ←
      lift (Array.to_slice
        (Array.make 6#usize [
          2#usize, 3#usize, 3#usize, 3#usize, 3#usize, 3#usize
          ]))
    let v5 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s5
    ok { low := 17#usize, top := 3#usize, digits := v5, nodes := nodes4 }
  else
    if which = adder.COMMIT_SERIAL
    then
      let s ← lift (Array.to_slice (Array.make 2#usize [ 0#usize, 1#usize ]))
      let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize s
      let nodes ←
        alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)) v
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ 5#usize, 2#usize ]))
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s1
      let nodes1 ← alloc.vec.Vec.push nodes v1
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ 6#usize, 3#usize ]))
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s2
      let nodes2 ← alloc.vec.Vec.push nodes1 v2
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ 7#usize, 4#usize ]))
      let v3 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s3
      let nodes3 ← alloc.vec.Vec.push nodes2 v3
      let a := Array.repeat 5#usize 3#usize
      let s4 ← lift (Array.to_slice a)
      let v4 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s4
      ok { low := 15#usize, top := 4#usize, digits := v4, nodes := nodes3 }
    else
      if which = adder.NONCE_PAIRS
      then
        let s ← lift (Array.to_slice (Array.make 2#usize [ 0#usize, 1#usize ]))
        let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize s
        let nodes ←
          alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)) v
        let s1 ←
          lift (Array.to_slice (Array.make 2#usize [ 2#usize, 3#usize ]))
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s1
        let nodes1 ← alloc.vec.Vec.push nodes v1
        let s2 ←
          lift (Array.to_slice (Array.make 2#usize [ 4#usize, 5#usize ]))
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s2
        let nodes2 ← alloc.vec.Vec.push nodes1 v2
        let s3 ←
          lift (Array.to_slice
            (Array.make 3#usize [ 6#usize, 7#usize, 8#usize ]))
        let v3 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s3
        let nodes3 ← alloc.vec.Vec.push nodes2 v3
        let s4 ←
          lift (Array.to_slice
            (Array.make 6#usize [
              2#usize, 3#usize, 3#usize, 3#usize, 3#usize, 3#usize
              ]))
        let v4 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s4
        ok { low := 17#usize, top := 3#usize, digits := v4, nodes := nodes3 }
      else
        let s ←
          lift (Array.to_slice
            (Array.make 3#usize [ 0#usize, 1#usize, 2#usize ]))
        let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize s
        let nodes ←
          alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)) v
        let s1 ←
          lift (Array.to_slice
            (Array.make 3#usize [ 5#usize, 3#usize, 4#usize ]))
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s1
        let nodes1 ← alloc.vec.Vec.push nodes v1
        let a := Array.repeat 5#usize 3#usize
        let s2 ← lift (Array.to_slice a)
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneUsize s2
        ok { low := 15#usize, top := 4#usize, digits := v2, nodes := nodes1 }

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::width]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Plan.width (self : adder.Plan) : Result Std.Usize := do
  self.low + self.top

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::node_exchanges]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Plan.node_exchanges_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (nd : Std.Usize)
  (ex : alloc.vec.Vec Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (latest : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done latest)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v k
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    if c >= nd
    then
      let i1 ← c - nd
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          ex i1
      if i2 > latest
      then
        let i3 ← c - nd
        let latest1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            ex i3
        ok (cont (iter1, latest1))
      else ok (cont (iter1, latest))
    else ok (cont (iter1, latest))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::node_exchanges]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Plan.node_exchanges_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (nd : Std.Usize)
  (ex : alloc.vec.Vec Std.Usize) (k : Std.Usize) (latest : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, latest1) => adder.Plan.node_exchanges_loop0_loop0.body v nd ex
      k iter1 latest1)
    (iter, latest)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::node_exchanges]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Plan.node_exchanges_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (nd : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ex : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ex)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v k
    let i := alloc.vec.Vec.len v1
    let latest ←
      adder.Plan.node_exchanges_loop0_loop0 { start := 0#usize, «end» := i } v
        nd ex k 0#usize
    let next ← latest + 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        ex k
    let ex1 := index_mut_back next
    ok (cont (iter1, ex1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::node_exchanges]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Plan.node_exchanges_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (nd : Std.Usize)
  (ex : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, ex1) => adder.Plan.node_exchanges_loop0.body v nd iter1 ex1)
    (iter, ex)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::node_exchanges]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Plan.node_exchanges
  (self : adder.Plan) : Result (alloc.vec.Vec Std.Usize) := do
  let nd := alloc.vec.Vec.len self.digits
  let i := alloc.vec.Vec.len self.nodes
  let ex ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
  let i1 := alloc.vec.Vec.len self.nodes
  adder.Plan.node_exchanges_loop0 { start := 0#usize, «end» := i1 } self.nodes
    nd ex

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::exchanges]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Plan.exchanges (self : adder.Plan) : Result Std.Usize := do
  let ex ← adder.Plan.node_exchanges self
  let i := alloc.vec.Vec.len ex
  let i1 ← i - 1#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) ex i1
  i2 + 1#usize

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::needs_p]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Plan.needs_p_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (nd : Std.Usize)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (need : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done need)
  | some i =>
    let b : Bool ←
      if i > 0#usize
      then ok true
      else
        do
        let i1 ← nd + k
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) need
          i1
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v k
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) need
        i1
    let need1 := index_mut_back b
    ok (cont (iter1, need1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::needs_p]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Plan.needs_p_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (nd : Std.Usize)
  (need : alloc.vec.Vec Bool) (k : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, need1) => adder.Plan.needs_p_loop0_loop0.body v nd k iter1
      need1)
    (iter, need)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::needs_p]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Plan.needs_p_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (nd : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (need : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done need)
  | some step =>
    let i := alloc.vec.Vec.len v
    let i1 ← i - 1#usize
    let k ← i1 - step
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v k
    let i2 := alloc.vec.Vec.len v1
    let need1 ←
      adder.Plan.needs_p_loop0_loop0 { start := 0#usize, «end» := i2 } v nd
        need k
    ok (cont (iter1, need1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::needs_p]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Plan.needs_p_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (nd : Std.Usize)
  (need : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, need1) => adder.Plan.needs_p_loop0.body v nd iter1 need1)
    (iter, need)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::needs_p]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Plan.needs_p (self : adder.Plan) : Result (alloc.vec.Vec Bool) := do
  let nd := alloc.vec.Vec.len self.digits
  let i := alloc.vec.Vec.len self.nodes
  let i1 ← nd + i
  let need ← alloc.vec.from_elem core.clone.CloneBool false i1
  let i2 := alloc.vec.Vec.len self.nodes
  adder.Plan.needs_p_loop0 { start := 0#usize, «end» := i2 } self.nodes nd need

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::places]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Plan.places_loop.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (p : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let out1 ← alloc.vec.Vec.push out p
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v d
    let p1 ← p + i
    ok (cont (iter1, out1, p1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::places]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Plan.places_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (p : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1, p1) => adder.Plan.places_loop.body v iter1 out1 p1)
    (iter, out, p)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Plan}::places]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Plan.places
  (self : adder.Plan) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.digits
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := alloc.vec.Vec.len self.digits
  adder.Plan.places_loop { start := 0#usize, «end» := i1 } self.digits out
    0#usize

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Wire}::drop]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Wire.Insts.CoreOpsDropDrop.drop
  (self : adder.Wire) : Result adder.Wire := do
  let (v, index_mut_back) ← Array.index_mut_usize self.half 0#usize
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) v
  let a := index_mut_back v1
  let (v2, index_mut_back1) ← Array.index_mut_usize a 1#usize
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) v2
  let a1 := index_mut_back1 v3
  ok { half := a1 }

/-- Trait implementation: [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Wire}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Wire.Insts.CoreOpsDropDrop : core.ops.drop.Drop adder.Wire := {
  drop := adder.Wire.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::adder::{impl core::clone::Clone for nunatak_stateless::adder::Lin}::clone]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Lin.Insts.CoreCloneClone.clone
  (self : adder.Lin) : Result adder.Lin := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.wires
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU64)
      self.coefs
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.constant
  ok { wires := v, coefs := v1, constant := v2 }

/-- Trait implementation: [nunatak_stateless::adder::{impl core::clone::Clone for nunatak_stateless::adder::Lin}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Lin.Insts.CoreCloneClone : core.clone.Clone adder.Lin := {
  clone := adder.Lin.Insts.CoreCloneClone.clone
}

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Lin}::drop]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Lin.Insts.CoreOpsDropDrop.drop
  (self : adder.Lin) : Result adder.Lin := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.coefs
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.constant
  ok { self with coefs := v, constant := v1 }

/-- Trait implementation: [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Lin}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Lin.Insts.CoreOpsDropDrop : core.ops.drop.Drop adder.Lin := {
  drop := adder.Lin.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::adder::{impl core::default::Default for nunatak_stateless::adder::Rel}::default]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Rel.Insts.CoreDefaultDefault.default : Result adder.Rel := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U64)
  let v2 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U64)
  ok { products := v, factors := v1, linear := v2 }

/-- Trait implementation: [nunatak_stateless::adder::{impl core::default::Default for nunatak_stateless::adder::Rel}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Rel.Insts.CoreDefaultDefault : core.default.Default adder.Rel := {
  default := adder.Rel.Insts.CoreDefaultDefault.default
}

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Rel}::push]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Rel.push_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) factors i
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v1
    let v4 ← alloc.vec.Vec.push v v2
    let factors1 := index_mut_back v3
    ok (cont (iter1, v4, factors1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Rel}::push]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Rel.push_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1, factors1) => adder.Rel.push_loop.body iter1 v1 factors1)
    (iter, v, factors)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Rel}::push]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Rel.push
  (self : adder.Rel) (factors : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (linear : alloc.vec.Vec Std.U64) :
  Result adder.Rel
  := do
  let i := alloc.vec.Vec.len factors
  let i1 ← lift (UScalar.cast .U32 i)
  let v ← alloc.vec.Vec.push self.products i1
  let i2 := alloc.vec.Vec.len factors
  let v1 ←
    adder.Rel.push_loop { start := 0#usize, «end» := i2 } self.factors factors
  let v2 ← alloc.vec.Vec.push self.linear linear
  ok { products := v, factors := v1, linear := v2 }

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Rel}::drop]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Rel.Insts.CoreOpsDropDrop.drop_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Rel}::drop]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Rel.Insts.CoreOpsDropDrop.drop_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1) => adder.Rel.Insts.CoreOpsDropDrop.drop_loop0.body iter1
      v1)
    (iter, v)

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Rel}::drop]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Rel.Insts.CoreOpsDropDrop.drop_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Rel}::drop]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Rel.Insts.CoreOpsDropDrop.drop_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1) => adder.Rel.Insts.CoreOpsDropDrop.drop_loop1.body iter1
      v1)
    (iter, v)

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Rel}::drop]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Rel.Insts.CoreOpsDropDrop.drop
  (self : adder.Rel) : Result adder.Rel := do
  let i := alloc.vec.Vec.len self.factors
  let v ←
    adder.Rel.Insts.CoreOpsDropDrop.drop_loop0 { start := 0#usize, «end» := i }
      self.factors
  let i1 := alloc.vec.Vec.len self.linear
  let v1 ←
    adder.Rel.Insts.CoreOpsDropDrop.drop_loop1
      { start := 0#usize, «end» := i1 } self.linear
  ok { self with factors := v, linear := v1 }

/-- Trait implementation: [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Rel}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Rel.Insts.CoreOpsDropDrop : core.ops.drop.Drop adder.Rel := {
  drop := adder.Rel.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Halves}::drop]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Halves.Insts.CoreOpsDropDrop.drop
  (self : adder.Halves) : Result adder.Halves := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self
  ok a

/-- Trait implementation: [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Halves}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Halves.Insts.CoreOpsDropDrop : core.ops.drop.Drop adder.Halves := {
  drop := adder.Halves.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Planes}::drop]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Planes.Insts.CoreOpsDropDrop.drop
  (self : adder.Planes) : Result adder.Planes := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self
  ok v

/-- Trait implementation: [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Planes}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Planes.Insts.CoreOpsDropDrop : core.ops.drop.Drop adder.Planes := {
  drop := adder.Planes.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::adder::wipe_opened]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.wipe_opened_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    ((alloc.vec.Vec Std.U64) × Std.Usize))) (Slice ((alloc.vec.Vec Std.U64) ×
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let ((v, i1), index_mut_back) ← Slice.index_mut_usize values i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) v
    let s := index_mut_back (v1, i1)
    ok (cont (iter1, s))

/-- [nunatak_stateless::adder::wipe_opened]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.wipe_opened_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (Slice ((alloc.vec.Vec Std.U64) × Std.Usize))
  := do
  loop
    (fun (iter1, values1) => adder.wipe_opened_loop.body iter1 values1)
    (iter, values)

/-- [nunatak_stateless::adder::wipe_opened]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.wipe_opened
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (Slice ((alloc.vec.Vec Std.U64) × Std.Usize))
  := do
  let i := Slice.len values
  adder.wipe_opened_loop { start := 0#usize, «end» := i } values

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Opened}::drop]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Opened.Insts.CoreOpsDropDrop.drop
  (self : adder.Opened) : Result adder.Opened := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self)
  let s1 ← adder.wipe_opened s
  let v := deref_mut_back s1
  ok v

/-- Trait implementation: [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Opened}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Opened.Insts.CoreOpsDropDrop : core.ops.drop.Drop adder.Opened := {
  drop := adder.Opened.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::adder::DEALT]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.adder.DEALT : Std.Usize := 48#usize

/-- [nunatak_stateless::adder::OPENED]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.adder.OPENED : Std.Usize := 12#usize

/-- [nunatak_stateless::adder::DEALER]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.adder.DEALER : Std.Usize := 0#usize

/-- [nunatak_stateless::adder::FIRST]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.adder.FIRST : Std.Usize := 1#usize

/-- [nunatak_stateless::adder::SECOND]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.adder.SECOND : Std.Usize := 2#usize

/-- [nunatak_stateless::adder::xor]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.xor_loop.body
  (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← Slice.index_usize x w
    let i1 ← Slice.index_usize y w
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out w
    let i2 ← lift (i ^^^ i1)
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::xor]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.xor_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => adder.xor_loop.body x y iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::xor]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.xor
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len x
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len x
  adder.xor_loop { start := 0#usize, «end» := i1 } x y out

/-- [nunatak_stateless::adder::and]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.and_loop.body
  (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← Slice.index_usize x w
    let i1 ← Slice.index_usize y w
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out w
    let i2 ← lift (i &&& i1)
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::and]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.and_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => adder.and_loop.body x y iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::and]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.and
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len x
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len x
  adder.and_loop { start := 0#usize, «end» := i1 } x y out

/-- [nunatak_stateless::adder::linear_part]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.linear_part
  (h : Std.Usize) (message : Slice Std.U64) (constant : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  if h = 0#usize
  then adder.xor message constant
  else alloc.slice.Slice.to_vec core.clone.CloneU64 message

/-- [nunatak_stateless::adder::sink]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.sink_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (set : Slice Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize))
    (Slice Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some step =>
    let j ← i - step
    let i1 ← j - 1#usize
    let before ← Slice.index_usize set i1
    let after ← Slice.index_usize set j
    if before > after
    then
      let i2 ← j - 1#usize
      let set1 ← Slice.update set i2 after
      let s ← Slice.update set1 j before
      ok (cont (iter1, s))
    else ok (cont (iter1, set))

/-- [nunatak_stateless::adder::sink]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.sink_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (i : Std.Usize) :
  Result (Slice Std.Usize)
  := do
  loop
    (fun (iter1, set1) => adder.sink_loop.body i iter1 set1)
    (iter, set)

/-- [nunatak_stateless::adder::sink]:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.sink
  (set : Slice Std.Usize) (i : Std.Usize) : Result (Slice Std.Usize) := do
  adder.sink_loop { start := 0#usize, «end» := i } set i

/-- [nunatak_stateless::adder::chosen]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.chosen_loop0.body
  (list : Slice Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (set : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some i =>
    let i1 ← s >>> i
    let i2 ← lift (i1 &&& 1#usize)
    if i2 = 1#usize
    then
      let i3 ← Slice.index_usize list i
      let set1 ← alloc.vec.Vec.push set i3
      ok (cont (iter1, set1))
    else ok (cont (iter1, set))

/-- [nunatak_stateless::adder::chosen]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.chosen_loop0
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (s : Std.Usize) (set : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, set1) => adder.chosen_loop0.body list s iter1 set1)
    (iter, set)

/-- [nunatak_stateless::adder::chosen]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.chosen_loop1.body
  (iter : core.ops.range.Range Std.Usize) (set : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut set)
    let s1 ← adder.sink s i
    let set1 := deref_mut_back s1
    ok (cont (iter1, set1))

/-- [nunatak_stateless::adder::chosen]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.chosen_loop1
  (iter : core.ops.range.Range Std.Usize) (set : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, set1) => adder.chosen_loop1.body iter1 set1)
    (iter, set)

/-- [nunatak_stateless::adder::chosen]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.chosen
  (list : Slice Std.Usize) (s : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len list
  let set ←
    adder.chosen_loop0 { start := 0#usize, «end» := i } list s
      (alloc.vec.Vec.new Std.Usize)
  let i1 := alloc.vec.Vec.len set
  adder.chosen_loop1 { start := 1#usize, «end» := i1 } set

/-- [nunatak_stateless::adder::digit_test]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.digit_test
  (sum : Std.Usize) (size : Std.Usize) (propagate : Bool) : Result Std.U8 := do
  if propagate
  then let i ← size - 1#usize
       if sum = i
       then ok 1#u8
       else ok 0#u8
  else if sum >= size
       then ok 1#u8
       else ok 0#u8

/-- [nunatak_stateless::adder::normal_form]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.normal_form_loop0_loop0.body
  (propagate : Bool) (size : Std.Usize) (rho : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some a =>
    let i ← a + rho
    let i1 ← adder.digit_test i size propagate
    let i2 ← 8#usize * rho
    let i3 ← i2 + a
    let a1 ← Array.update t i3 i1
    ok (cont (iter1, a1))

/-- [nunatak_stateless::adder::normal_form]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.normal_form_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (propagate : Bool) (size : Std.Usize)
  (t : Array Std.U8 64#usize) (rho : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, t1) => adder.normal_form_loop0_loop0.body propagate size rho
      iter1 t1)
    (iter, t)

/-- [nunatak_stateless::adder::normal_form]: loop body 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.normal_form_loop0_loop1_loop0.body
  (rho : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (t : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some a =>
    let i1 ← a >>> i
    let i2 ← lift (i1 &&& 1#usize)
    if i2 = 1#usize
    then
      let i3 ← 8#usize * rho
      let i4 ← 1#usize <<< i
      let i5 ← lift (a ^^^ i4)
      let i6 ← i3 + i5
      let i7 ← Array.index_usize t i6
      let i8 ← 8#usize * rho
      let i9 ← i8 + a
      let i10 ← Array.index_usize t i9
      let i11 ← lift (i10 ^^^ i7)
      let a1 ← Array.update t i9 i11
      ok (cont (iter1, a1))
    else ok (cont (iter1, t))

/-- [nunatak_stateless::adder::normal_form]: loop 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.normal_form_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U8 64#usize)
  (rho : Std.Usize) (i : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, t1) => adder.normal_form_loop0_loop1_loop0.body rho i iter1
      t1)
    (iter, t)

/-- [nunatak_stateless::adder::normal_form]: loop body 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.normal_form_loop0_loop1.body
  (size : Std.Usize) (rho : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (t : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let t1 ←
      adder.normal_form_loop0_loop1_loop0 { start := 0#usize, «end» := size } t
        rho i
    ok (cont (iter1, t1))

/-- [nunatak_stateless::adder::normal_form]: loop 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.normal_form_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (t : Array Std.U8 64#usize) (rho : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, t1) => adder.normal_form_loop0_loop1.body size rho iter1 t1)
    (iter, t)

/-- [nunatak_stateless::adder::normal_form]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.normal_form_loop0.body
  (width : Std.Usize) (propagate : Bool) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some rho =>
    let t1 ←
      adder.normal_form_loop0_loop0 { start := 0#usize, «end» := size }
        propagate size t rho
    let t2 ←
      adder.normal_form_loop0_loop1 { start := 0#usize, «end» := width } size
        t1 rho
    ok (cont (iter1, t2))

/-- [nunatak_stateless::adder::normal_form]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.normal_form_loop0
  (iter : core.ops.range.Range Std.Usize) (width : Std.Usize)
  (propagate : Bool) (size : Std.Usize) (t : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, t1) => adder.normal_form_loop0.body width propagate size iter1
      t1)
    (iter, t)

/-- [nunatak_stateless::adder::normal_form]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.normal_form
  (width : Std.Usize) (propagate : Bool) : Result (Array Std.U8 64#usize) := do
  let size ← 1#usize <<< width
  let t := Array.repeat 64#usize 0#u8
  adder.normal_form_loop0 { start := 0#usize, «end» := size } width propagate
    size t

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Adder}::drop]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.Insts.CoreOpsDropDrop.drop_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Adder}::drop]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.Insts.CoreOpsDropDrop.drop_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1) => adder.Adder.Insts.CoreOpsDropDrop.drop_loop0.body iter1
      v1)
    (iter, v)

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Adder}::drop]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.Insts.CoreOpsDropDrop.drop_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) v1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Adder}::drop]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.Insts.CoreOpsDropDrop.drop_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1) => adder.Adder.Insts.CoreOpsDropDrop.drop_loop1.body iter1
      v1)
    (iter, v)

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Adder}::drop]: loop body 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.Insts.CoreOpsDropDrop.drop_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))) (alloc.vec.Vec
    (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))) v i
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let s1 ← adder.wipe_opened s
    let v2 := deref_mut_back s1
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Adder}::drop]: loop 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.Insts.CoreOpsDropDrop.drop_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  := do
  loop
    (fun (iter1, v1) => adder.Adder.Insts.CoreOpsDropDrop.drop_loop2.body iter1
      v1)
    (iter, v)

/-- [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Adder}::drop]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.Insts.CoreOpsDropDrop.drop
  (self : adder.Adder) : Result adder.Adder := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed_a
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed_b
  let i := alloc.vec.Vec.len self.index_a
  let v ←
    adder.Adder.Insts.CoreOpsDropDrop.drop_loop0
      { start := 0#usize, «end» := i } self.index_a
  let i1 := alloc.vec.Vec.len self.index_b
  let v1 ←
    adder.Adder.Insts.CoreOpsDropDrop.drop_loop1
      { start := 0#usize, «end» := i1 } self.index_b
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.r
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.top_open
  let i2 := alloc.vec.Vec.len self.opened
  let v4 ←
    adder.Adder.Insts.CoreOpsDropDrop.drop_loop2
      { start := 0#usize, «end» := i2 } self.opened
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.out
  ok
    {
      self
        with
        seed_a := a,
        seed_b := a1,
        index_a := v,
        index_b := v1,
        r := v2,
        opened := v4,
        top_open := v3,
        out := v5
    }

/-- Trait implementation: [nunatak_stateless::adder::{impl core::ops::drop::Drop for nunatak_stateless::adder::Adder}]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Adder.Insts.CoreOpsDropDrop : core.ops.drop.Drop adder.Adder := {
  drop := adder.Adder.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::new]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.new
  (which : Std.Usize) (role : adder.Role) (words : Std.Usize)
  (seed_a : Array Std.U8 32#usize) (seed_b : Array Std.U8 32#usize)
  (index_a : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (index_b : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (r : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result adder.Adder
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 words
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 words
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 97#u8, 100#u8, 100#u8, 101#u8, 114#u8 ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let stream_a ← oracle.prf seed_a s s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 97#u8, 100#u8, 100#u8, 101#u8, 114#u8 ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let stream_b ← oracle.prf seed_b s2 s3
  let p ← adder.plan_of which
  let y ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [ { half := (Array.make 2#usize [ v, v1 ]) } ] :
      Array adder.Wire 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← adder.DEALT * words
  let v2 := alloc.vec.Vec.with_capacity Std.U64 i
  let a ←
    core.default.DefaultArray.default 3#usize (core.default.DefaultArray
      2#usize adder.Rel.Insts.CoreDefaultDefault)
  ok
    {
      plan := p,
      role,
      words,
      seed_a,
      seed_b,
      stream_a,
      stream_b,
      wires := ret,
      index_a,
      index_b,
      r,
      a := (alloc.vec.Vec.new Std.Usize),
      mono := (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)),
      pre := (alloc.vec.Vec.new Std.Usize),
      g := (alloc.vec.Vec.new adder.Lin),
      p := (alloc.vec.Vec.new adder.Lin),
      products := (alloc.vec.Vec.new ((alloc.vec.Vec Std.Usize) × Std.Usize)),
      pending := (alloc.vec.Vec.new (adder.Lin × Std.Usize × wiped.Words)),
      opened :=
        (alloc.vec.Vec.new
          (alloc.vec.Vec
          ((alloc.vec.Vec
          Std.U64)
          ×
          Std.Usize))),
      carry_mask := 0#usize,
      top_products := (alloc.vec.Vec.new Std.Usize),
      eta := (alloc.vec.Vec.new Std.Usize),
      top_open := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)),
      out := v2,
      inbox := (alloc.vec.Vec.new Std.U64),
      «at» := 0#usize,
      rel := a,
      malformed := false
    }

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::plan]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.impl.plan (self : adder.Adder) : Result adder.Plan := do
  ok self.plan

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::holds]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.holds (self : adder.Adder) (h : Std.Usize) : Result Bool := do
  match self.role with
  | adder.Role.Dealer => ok true
  | adder.Role.First => ok (h = 0#usize)
  | adder.Role.Second => ok (h = 1#usize)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::key]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.key
  (self : adder.Adder) (view : Array Std.U8 64#usize) :
  Result adder.Adder
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 97#u8, 100#u8, 100#u8, 101#u8, 114#u8 ]))
  let s1 ← lift (Array.to_slice view)
  let s2 ← oracle.prf self.seed_a s s1
  let s3 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 97#u8, 100#u8, 100#u8, 101#u8, 114#u8 ]))
  let s4 ← lift (Array.to_slice view)
  let s5 ← oracle.prf self.seed_b s3 s4
  ok { self with stream_a := s2, stream_b := s5 }

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::draw]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.draw_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U64) (b : Array Std.U8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U64) × (Array Std.U8 8#usize)) ((alloc.vec.Vec Std.U64)
    × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, stream))
  | some w =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let b1 := to_slice_mut_back s1
    let i ← lift (core.num.U64.from_le_bytes b1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out w
    let out1 := index_mut_back i
    ok (cont (iter1, stream1, out1, b1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::draw]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.draw_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U64) (b : Array Std.U8 8#usize) :
  Result ((alloc.vec.Vec Std.U64) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, stream1, out1, b1) => adder.Adder.draw_loop.body iter1 stream1
      out1 b1)
    (iter, stream, out, b)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::draw]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.draw
  (stream : mldsa.keccak.Stream) (words : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × mldsa.keccak.Stream)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 words
  let b := Array.repeat 8#usize 0#u8
  adder.Adder.draw_loop { start := 0#usize, «end» := words } stream out b

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::empty]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.empty
  (self : adder.Adder) : Result (alloc.vec.Vec Std.U64) := do
  ok (alloc.vec.Vec.new Std.U64)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::push_wire]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.push_wire
  (self : adder.Adder) (half0 : alloc.vec.Vec Std.U64)
  (half1 : alloc.vec.Vec Std.U64) :
  Result (Std.Usize × adder.Adder)
  := do
  let v ←
    alloc.vec.Vec.push self.wires
      ({ half := (Array.make 2#usize [ half0, half1 ]) } : adder.Wire)
  let i := alloc.vec.Vec.len v
  let i1 ← i - 1#usize
  ok (i1, { self with wires := v })

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::mask]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.mask
  (self : adder.Adder) : Result (Std.Usize × adder.Adder) := do
  let b ← adder.Adder.holds self 0#usize
  let (self1, h0) ←
    if b
    then
      do
      let (h01, s) ← adder.Adder.draw self.stream_a self.words
      ok ({ self with stream_a := s }, h01)
    else do
         let h01 ← adder.Adder.empty self
         ok (self, h01)
  let b1 ← adder.Adder.holds self1 1#usize
  let (self2, h1) ←
    if b1
    then
      do
      let (h11, s) ← adder.Adder.draw self1.stream_b self1.words
      ok ({ self1 with stream_b := s }, h11)
    else do
         let h11 ← adder.Adder.empty self1
         ok (self1, h11)
  adder.Adder.push_wire self2 h0 h1

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::halves]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.halves
  (self : adder.Adder) (x : Std.Usize) (y : Std.Usize) :
  Result adder.Halves
  := do
  let b ← adder.Adder.holds self 0#usize
  let (self1, h0) ←
    if b
    then
      do
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire)
          self.wires x
      let v ← Array.index_usize w.half 0#usize
      let s := alloc.vec.Vec.deref v
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire)
          self.wires y
      let v1 ← Array.index_usize w1.half 0#usize
      let s1 := alloc.vec.Vec.deref v1
      let h01 ← adder.xor s s1
      ok (self, h01)
    else do
         let h01 ← adder.Adder.empty self
         ok (self, h01)
  let b1 ← adder.Adder.holds self1 1#usize
  if b1
  then
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire)
        self1.wires x
    let v ← Array.index_usize w.half 1#usize
    let s := alloc.vec.Vec.deref v
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire)
        self1.wires y
    let v1 ← Array.index_usize w1.half 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let h1 ← adder.xor s s1
    ok (Array.make 2#usize [ h0, h1 ])
  else let h1 ← adder.Adder.empty self1
       ok (Array.make 2#usize [ h0, h1 ])

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::take]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.take_loop.body
  (v : alloc.vec.Vec Std.U64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i1 ← i + w
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out w
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::take]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.take_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (i : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.take_loop.body v i iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::take]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.take
  (self : adder.Adder) : Result ((alloc.vec.Vec Std.U64) × adder.Adder) := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 self.words
  let i ← self.at + self.words
  let v := self.inbox
  let i1 := alloc.vec.Vec.len v
  if i > i1
  then ok (out, { self with malformed := true })
  else
    let out1 ←
      adder.Adder.take_loop { start := 0#usize, «end» := self.words } v 
        self.at out
    let i2 ← self.at + self.words
    ok (out1, { self with «at» := i2 })

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.deal_loop.body
  (y : Array (alloc.vec.Vec Std.U64) 2#usize)
  (z : Array (alloc.vec.Vec Std.U64) 2#usize)
  (lin : Array (alloc.vec.Vec Std.U64) 2#usize) (x1 : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (x2 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, x2))
  | some w =>
    let v1 ← Array.index_usize y 0#usize
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 w
    let v2 ← Array.index_usize y 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2 w
    let i2 ← lift (i ^^^ i1)
    let v3 ← Array.index_usize z 0#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v3 w
    let v4 ← Array.index_usize z 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v4 w
    let i5 ← lift (i3 ^^^ i4)
    let i6 ← lift (i2 &&& i5)
    let v5 ← Array.index_usize lin 0#usize
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v5 w
    let i8 ← lift (i6 ^^^ i7)
    let v6 ← Array.index_usize lin 1#usize
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v6 w
    let value ← lift (i8 ^^^ i9)
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x1 w
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        x2 w
    let i11 ← lift (value ^^^ i10)
    let x21 := index_mut_back i11
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x21 w
    let v7 ← alloc.vec.Vec.push v i12
    ok (cont (iter1, v7, x21))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.deal_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (y : Array (alloc.vec.Vec Std.U64) 2#usize)
  (z : Array (alloc.vec.Vec Std.U64) 2#usize)
  (lin : Array (alloc.vec.Vec Std.U64) 2#usize) (x1 : alloc.vec.Vec Std.U64)
  (x2 : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1, x21) => adder.Adder.deal_loop.body y z lin x1 iter1 v1
      x21)
    (iter, v, x2)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.deal
  (self : adder.Adder) (y : Array (alloc.vec.Vec Std.U64) 2#usize)
  (z : Array (alloc.vec.Vec Std.U64) 2#usize)
  (lin : Array (alloc.vec.Vec Std.U64) 2#usize) :
  Result (Std.Usize × adder.Adder)
  := do
  let b ← adder.Adder.holds self 0#usize
  let (self1, x1) ←
    if b
    then
      do
      let (x11, s) ← adder.Adder.draw self.stream_a self.words
      ok ({ self with stream_a := s }, x11)
    else do
         let x11 ← adder.Adder.empty self
         ok (self, x11)
  let x2 ← adder.Adder.empty self1
  let b1 ←
    adder.Role.Insts.CoreCmpPartialEqRole.eq self1.role adder.Role.Dealer
  if b1
  then
    let x21 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 self1.words
    let (v, x22) ←
      adder.Adder.deal_loop { start := 0#usize, «end» := self1.words }
        self1.out y z lin x1 x21
    let b2 ←
      adder.Role.Insts.CoreCmpPartialEqRole.eq self1.role adder.Role.Second
    let (self2, x23) ←
      if b2
      then
        do
        let (x24, self3) ← adder.Adder.take { self1 with out := v }
        ok (self3, x24)
      else ok ({ self1 with out := v }, x22)
    let b3 ← adder.Adder.holds self2 0#usize
    let self3 ←
      if b3
      then
        do
        let v1 ← Array.index_usize y 0#usize
        let s := alloc.vec.Vec.deref v1
        let v2 ← Array.index_usize z 0#usize
        let s1 := alloc.vec.Vec.deref v2
        let v3 ← adder.and s s1
        let s2 := alloc.vec.Vec.deref v3
        let v4 ← Array.index_usize lin 0#usize
        let s3 := alloc.vec.Vec.deref v4
        let v5 ← adder.xor s2 s3
        let s4 := alloc.vec.Vec.deref v5
        let s5 := alloc.vec.Vec.deref x1
        let linear ← adder.xor s4 s5
        let (a, index_mut_back) ← Array.index_mut_usize self2.rel adder.DEALER
        let (r, index_mut_back1) ← Array.index_mut_usize a 0#usize
        let v6 ← Array.index_usize y 0#usize
        let v7 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v6
        let v8 ← Array.index_usize z 0#usize
        let v9 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v8
        let y1 ←
          lift (Std.Array.to_slice (Array.make 2#usize [ v7, v9 ] : Array
            (alloc.vec.Vec Std.U64) 2#usize))
        let ret := alloc.slice.Slice.into_vec y1
        let r1 ← adder.Rel.push r ret linear
        let a1 := index_mut_back1 r1
        let a2 := index_mut_back a1
        ok { self2 with rel := a2 }
      else ok self2
    let b4 ← adder.Adder.holds self3 1#usize
    let self4 ←
      if b4
      then
        do
        let v1 ← Array.index_usize y 1#usize
        let s := alloc.vec.Vec.deref v1
        let v2 ← Array.index_usize z 1#usize
        let s1 := alloc.vec.Vec.deref v2
        let v3 ← adder.and s s1
        let s2 := alloc.vec.Vec.deref v3
        let v4 ← Array.index_usize lin 1#usize
        let s3 := alloc.vec.Vec.deref v4
        let v5 ← adder.xor s2 s3
        let s4 := alloc.vec.Vec.deref v5
        let s5 := alloc.vec.Vec.deref x23
        let linear ← adder.xor s4 s5
        let (a, index_mut_back) ← Array.index_mut_usize self3.rel adder.DEALER
        let (r, index_mut_back1) ← Array.index_mut_usize a 1#usize
        let v6 ← Array.index_usize z 1#usize
        let v7 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v6
        let v8 ← Array.index_usize y 1#usize
        let v9 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v8
        let y1 ←
          lift (Std.Array.to_slice (Array.make 2#usize [ v7, v9 ] : Array
            (alloc.vec.Vec Std.U64) 2#usize))
        let ret := alloc.slice.Slice.into_vec y1
        let r1 ← adder.Rel.push r ret linear
        let a1 := index_mut_back1 r1
        let a2 := index_mut_back a1
        ok { self3 with rel := a2 }
      else ok self3
    adder.Adder.push_wire self4 x1 x23
  else
    let b2 ←
      adder.Role.Insts.CoreCmpPartialEqRole.eq self1.role adder.Role.Second
    let (self2, x21) ←
      if b2
      then do
           let (x22, self3) ← adder.Adder.take self1
           ok (self3, x22)
      else ok (self1, x2)
    let b3 ← adder.Adder.holds self2 0#usize
    let self3 ←
      if b3
      then
        do
        let v ← Array.index_usize y 0#usize
        let s := alloc.vec.Vec.deref v
        let v1 ← Array.index_usize z 0#usize
        let s1 := alloc.vec.Vec.deref v1
        let v2 ← adder.and s s1
        let s2 := alloc.vec.Vec.deref v2
        let v3 ← Array.index_usize lin 0#usize
        let s3 := alloc.vec.Vec.deref v3
        let v4 ← adder.xor s2 s3
        let s4 := alloc.vec.Vec.deref v4
        let s5 := alloc.vec.Vec.deref x1
        let linear ← adder.xor s4 s5
        let (a, index_mut_back) ← Array.index_mut_usize self2.rel adder.DEALER
        let (r, index_mut_back1) ← Array.index_mut_usize a 0#usize
        let v5 ← Array.index_usize y 0#usize
        let v6 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v5
        let v7 ← Array.index_usize z 0#usize
        let v8 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v7
        let y1 ←
          lift (Std.Array.to_slice (Array.make 2#usize [ v6, v8 ] : Array
            (alloc.vec.Vec Std.U64) 2#usize))
        let ret := alloc.slice.Slice.into_vec y1
        let r1 ← adder.Rel.push r ret linear
        let a1 := index_mut_back1 r1
        let a2 := index_mut_back a1
        ok { self2 with rel := a2 }
      else ok self2
    let b4 ← adder.Adder.holds self3 1#usize
    let self4 ←
      if b4
      then
        do
        let v ← Array.index_usize y 1#usize
        let s := alloc.vec.Vec.deref v
        let v1 ← Array.index_usize z 1#usize
        let s1 := alloc.vec.Vec.deref v1
        let v2 ← adder.and s s1
        let s2 := alloc.vec.Vec.deref v2
        let v3 ← Array.index_usize lin 1#usize
        let s3 := alloc.vec.Vec.deref v3
        let v4 ← adder.xor s2 s3
        let s4 := alloc.vec.Vec.deref v4
        let s5 := alloc.vec.Vec.deref x21
        let linear ← adder.xor s4 s5
        let (a, index_mut_back) ← Array.index_mut_usize self3.rel adder.DEALER
        let (r, index_mut_back1) ← Array.index_mut_usize a 1#usize
        let v5 ← Array.index_usize z 1#usize
        let v6 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v5
        let v7 ← Array.index_usize y 1#usize
        let v8 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v7
        let y1 ←
          lift (Std.Array.to_slice (Array.make 2#usize [ v6, v8 ] : Array
            (alloc.vec.Vec Std.U64) 2#usize))
        let ret := alloc.slice.Slice.into_vec y1
        let r1 ← adder.Rel.push r ret linear
        let a1 := index_mut_back1 r1
        let a2 := index_mut_back a1
        ok { self3 with rel := a2 }
      else ok self3
    adder.Adder.push_wire self4 x1 x21

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.product
  (self : adder.Adder) (y : Std.Usize) (z : Std.Usize) :
  Result (Std.Usize × adder.Adder)
  := do
  let yh ← adder.Adder.halves self y 0#usize
  let zh ← adder.Adder.halves self z 0#usize
  let lin ← adder.Adder.halves self 0#usize 0#usize
  adder.Adder.deal self yh zh lin

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::dealt]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.dealt
  (self : adder.Adder) : Result ((alloc.vec.Vec Std.U64) × adder.Adder) := do
  let i ← adder.DEALT * self.words
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let (out1, v) := core.mem.swap out self.out
  ok (out1, { self with out := v })

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::receive]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.receive
  (self : adder.Adder) (words : alloc.vec.Vec Std.U64) :
  Result adder.Adder
  := do
  let v := self.inbox
  let i := alloc.vec.Vec.len v
  if self.at != i
  then ok { self with inbox := words, «at» := 0#usize, malformed := true }
  else ok { self with inbox := words, «at» := 0#usize }

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::all_taken]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.all_taken (self : adder.Adder) : Result Bool := do
  let v := self.inbox
  let i := alloc.vec.Vec.len v
  ok (self.at = i)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop0.body
  (self : adder.Adder) (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (adder.Adder × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, wires))
  | some s =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.mono d
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v s
    let wires1 ← alloc.vec.Vec.push wires i
    ok (cont (iter1, wires1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop0
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) (d : Std.Usize)
  (wires : alloc.vec.Vec Std.Usize) :
  Result (adder.Adder × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, wires1) => adder.Adder.digit_value_loop0.body self d iter1
      wires1)
    (iter, wires)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop body 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop1_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (place : Std.Usize)
  (w : Std.Usize) (rho : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (equal : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done equal)
  | some j =>
    let i ← place + j
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i
    let bit ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 w
    let i1 ← rho >>> j
    let i2 ← lift (i1 &&& 1#usize)
    let bit1 ← if i2 = 1#usize
               then ok bit
               else ok (~~~ bit)
    let equal1 ← lift (equal &&& bit1)
    ok (cont (iter1, equal1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (place : Std.Usize)
  (w : Std.Usize) (rho : Std.Usize) (equal : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, equal1) => adder.Adder.digit_value_loop1_loop0_loop0.body v
      place w rho iter1 equal1)
    (iter, equal)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop body 4:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop1_loop0_loop1.body
  (table : Array Std.U8 64#usize) (w : Std.Usize) (rho : Std.Usize)
  (equal : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some s =>
    let i ← 8#usize * rho
    let i1 ← i + s
    let i2 ← Array.index_usize table i1
    if i2 = 1#u8
    then
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U64)) v s
      let (i3, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          v1 w
      let i4 ← lift (i3 ^^^ equal)
      let v2 := index_mut_back1 i4
      let v3 := index_mut_back v2
      ok (cont (iter1, v3))
    else ok (cont (iter1, v))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop 4:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop1_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (table : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (w : Std.Usize) (rho : Std.Usize)
  (equal : Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1) => adder.Adder.digit_value_loop1_loop0_loop1.body table w
      rho equal iter1 v1)
    (iter, v)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop body 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop1_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (place : Std.Usize)
  (width : Std.Usize) (size : Std.Usize) (table : Array Std.U8 64#usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some rho =>
    let equal ← lift (~~~ 0#u64)
    let equal1 ←
      adder.Adder.digit_value_loop1_loop0_loop0
        { start := 0#usize, «end» := width } v place w rho equal
    let v2 ←
      adder.Adder.digit_value_loop1_loop0_loop1
        { start := 0#usize, «end» := size } table v1 w rho equal1
    ok (cont (iter1, v2))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (place : Std.Usize)
  (width : Std.Usize) (size : Std.Usize) (table : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (w : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v2) => adder.Adder.digit_value_loop1_loop0.body v place width
      size table w iter1 v2)
    (iter, v1)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (place : Std.Usize)
  (width : Std.Usize) (size : Std.Usize) (table : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some w =>
    let v2 ←
      adder.Adder.digit_value_loop1_loop0 { start := 0#usize, «end» := size } v
        place width size table v1 w
    ok (cont (iter1, v2))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (place : Std.Usize)
  (width : Std.Usize) (size : Std.Usize) (table : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v2) => adder.Adder.digit_value_loop1.body v place width size
      table iter1 v2)
    (iter, v1)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop body 5:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop2.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v s
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v1
    let out1 ← alloc.vec.Vec.push out v2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]: loop 5:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.digit_value_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => adder.Adder.digit_value_loop2.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_value]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.digit_value
  (self : adder.Adder) (d : Std.Usize) (place : Std.Usize) (width : Std.Usize)
  (propagate : Bool) :
  Result adder.Lin
  := do
  let size ← 1#usize <<< width
  let i ← size - 1#usize
  let wires := alloc.vec.Vec.with_capacity Std.Usize i
  let (self1, wires1) ←
    adder.Adder.digit_value_loop0 { start := 1#usize, «end» := size } self d
      wires
  let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq self1.role adder.Role.Dealer
  if b
  then
    ok
      {
        wires := wires1,
        coefs := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)),
        constant := (alloc.vec.Vec.new Std.U64)
      }
  else
    let table ← adder.normal_form width propagate
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 self1.words
    let v1 ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v
        size
    let v2 ←
      adder.Adder.digit_value_loop1 { start := 0#usize, «end» := self1.words }
        self1.r place width size table v1
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v2 0#usize
    let constant ← alloc.vec.CloneVec.clone core.clone.CloneU64 v3
    let i1 ← size - 1#usize
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) i1
    let out1 ←
      adder.Adder.digit_value_loop2 { start := 1#usize, «end» := size } v2 out
    ok { wires := wires1, coefs := out1, constant }

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_values]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.digit_values_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : adder.Role)
  (i2 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (s : mldsa.keccak.Stream) (s1 : mldsa.keccak.Stream)
  (v2 : alloc.vec.Vec adder.Wire) (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v8 : alloc.vec.Vec Std.Usize)
  (v9 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v10 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v11 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (i3 : Std.Usize) (v12 : alloc.vec.Vec Std.Usize)
  (v13 : alloc.vec.Vec Std.Usize) (v14 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v15 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i4 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b : Bool)
  (places : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v16 : alloc.vec.Vec adder.Lin) (v17 : alloc.vec.Vec adder.Lin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    adder.Lin) × (alloc.vec.Vec adder.Lin)) ((alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec adder.Lin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v16, v17))
  | some d =>
    let width ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v d
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places d
    let generate ←
      adder.Adder.digit_value
        {
          plan := { low := i, top := i1, digits := v, nodes := v1 },
          role := r,
          words := i2,
          seed_a := a,
          seed_b := a1,
          stream_a := s,
          stream_b := s1,
          wires := v2,
          index_a := v3,
          index_b := v4,
          r := v5,
          a := v6,
          mono := v7,
          pre := v8,
          g := v16,
          p := v17,
          products := v9,
          pending := v10,
          opened := v11,
          carry_mask := i3,
          top_products := v12,
          eta := v13,
          top_open := v14,
          out := v15,
          inbox := w,
          «at» := i4,
          rel := a2,
          malformed := b
        } d i5 width false
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places d
    let propagate ←
      adder.Adder.digit_value
        {
          plan := { low := i, top := i1, digits := v, nodes := v1 },
          role := r,
          words := i2,
          seed_a := a,
          seed_b := a1,
          stream_a := s,
          stream_b := s1,
          wires := v2,
          index_a := v3,
          index_b := v4,
          r := v5,
          a := v6,
          mono := v7,
          pre := v8,
          g := v16,
          p := v17,
          products := v9,
          pending := v10,
          opened := v11,
          carry_mask := i3,
          top_products := v12,
          eta := v13,
          top_open := v14,
          out := v15,
          inbox := w,
          «at» := i4,
          rel := a2,
          malformed := b
        } d i6 width true
    let v18 ← alloc.vec.Vec.push v16 generate
    let v19 ← alloc.vec.Vec.push v17 propagate
    ok (cont (iter1, v18, v19))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_values]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.digit_values_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (r : adder.Role) (i2 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize) (s : mldsa.keccak.Stream)
  (s1 : mldsa.keccak.Stream) (v2 : alloc.vec.Vec adder.Wire)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v8 : alloc.vec.Vec Std.Usize)
  (v9 : alloc.vec.Vec adder.Lin) (v10 : alloc.vec.Vec adder.Lin)
  (v11 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v12 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v13 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (i3 : Std.Usize) (v14 : alloc.vec.Vec Std.Usize)
  (v15 : alloc.vec.Vec Std.Usize) (v16 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v17 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i4 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b : Bool)
  (places : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin))
  := do
  loop
    (fun (iter1, v18, v19) => adder.Adder.digit_values_loop0.body i i1 v v1 r
      i2 a a1 s s1 v2 v3 v4 v5 v6 v7 v8 v11 v12 v13 i3 v14 v15 v16 v17 w i4 a2
      b places iter1 v18 v19)
    (iter, v9, v10)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_values]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.digit_values_loop1.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec adder.Lin)
  (v1 : alloc.vec.Vec adder.Lin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    adder.Lin) × (alloc.vec.Vec adder.Lin)) ((alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec adder.Lin)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some _ =>
    let v2 ←
      alloc.vec.Vec.push v
        ({
           wires := (alloc.vec.Vec.new Std.Usize),
           coefs := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)),
           constant := (alloc.vec.Vec.new Std.U64)
         } : adder.Lin)
    let v3 ←
      alloc.vec.Vec.push v1
        ({
           wires := (alloc.vec.Vec.new Std.Usize),
           coefs := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)),
           constant := (alloc.vec.Vec.new Std.U64)
         } : adder.Lin)
    ok (cont (iter1, v2, v3))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_values]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.digit_values_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec adder.Lin)
  (v1 : alloc.vec.Vec adder.Lin) :
  Result ((alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin))
  := do
  loop
    (fun (iter1, v2, v3) => adder.Adder.digit_values_loop1.body iter1 v2 v3)
    (iter, v, v1)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::digit_values]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.digit_values (self : adder.Adder) : Result adder.Adder := do
  let places ← adder.Plan.places self.plan
  let i := alloc.vec.Vec.len self.plan.digits
  let (v, v1) ←
    adder.Adder.digit_values_loop0 { start := 0#usize, «end» := i }
      self.plan.low self.plan.top self.plan.digits self.plan.nodes self.role
      self.words self.seed_a self.seed_b self.stream_a self.stream_b 
      self.wires self.index_a self.index_b self.r self.a self.mono self.pre
      self.g self.p self.products self.pending self.opened self.carry_mask
      self.top_products self.eta self.top_open self.out self.inbox self.at
      self.rel self.malformed places
  let i1 := alloc.vec.Vec.len self.plan.nodes
  let (v2, v3) ←
    adder.Adder.digit_values_loop1 { start := 0#usize, «end» := i1 } v v1
  ok { self with g := v2, p := v3 }

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_round]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.deal_round_loop0.body
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : adder.Adder) (carry : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    Std.Usize) adder.Adder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let b ← adder.Adder.holds self 0#usize
    let (self1, h0) ←
      if b
      then
        do
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U64)) self.index_a i
        let s := alloc.vec.Vec.deref v
        let w ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            adder.Wire) self.wires carry
        let v1 ← Array.index_usize w.half 0#usize
        let s1 := alloc.vec.Vec.deref v1
        let h01 ← adder.xor s s1
        ok (self, h01)
      else do
           let h01 ← adder.Adder.empty self
           ok (self, h01)
    let b1 ← adder.Adder.holds self1 1#usize
    let (self2, h1) ←
      if b1
      then
        do
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U64)) self1.index_b i
        let s := alloc.vec.Vec.deref v
        let w ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            adder.Wire) self1.wires carry
        let v1 ← Array.index_usize w.half 1#usize
        let s1 := alloc.vec.Vec.deref v1
        let h11 ← adder.xor s s1
        ok (self1, h11)
      else do
           let h11 ← adder.Adder.empty self1
           ok (self1, h11)
    let (ai, self3) ← adder.Adder.push_wire self2 h0 h1
    let v ← alloc.vec.Vec.push self3.a ai
    let i1 ← i + 1#usize
    if i1 < width
    then
      let b2 ← adder.Adder.holds { self3 with a := v } 0#usize
      let y0 ←
        if b2
        then
          do
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U64)) self3.index_a i
          let s := alloc.vec.Vec.deref v1
          let w ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              adder.Wire) self3.wires carry
          let v2 ← Array.index_usize w.half 0#usize
          let s1 := alloc.vec.Vec.deref v2
          adder.xor s s1
        else adder.Adder.empty { self3 with a := v }
      let b3 ← adder.Adder.holds { self3 with a := v } 1#usize
      let y1 ←
        if b3
        then
          do
          let w ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              adder.Wire) self3.wires carry
          let v1 ← Array.index_usize w.half 1#usize
          alloc.vec.CloneVec.clone core.clone.CloneU64 v1
        else adder.Adder.empty { self3 with a := v }
      let b4 ← adder.Adder.holds { self3 with a := v } 0#usize
      let z0 ←
        if b4
        then
          do
          let w ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              adder.Wire) self3.wires carry
          let v1 ← Array.index_usize w.half 0#usize
          alloc.vec.CloneVec.clone core.clone.CloneU64 v1
        else adder.Adder.empty { self3 with a := v }
      let b5 ← adder.Adder.holds { self3 with a := v } 1#usize
      let z1 ←
        if b5
        then
          do
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U64)) self3.index_b i
          let s := alloc.vec.Vec.deref v1
          let w ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              adder.Wire) self3.wires carry
          let v2 ← Array.index_usize w.half 1#usize
          let s1 := alloc.vec.Vec.deref v2
          adder.xor s s1
        else adder.Adder.empty { self3 with a := v }
      let lin ← adder.Adder.halves { self3 with a := v } carry 0#usize
      let (carry1, self4) ←
        adder.Adder.deal { self3 with a := v } (Array.make 2#usize [ y0, y1 ])
          (Array.make 2#usize [ z0, z1 ]) lin
      ok (cont (iter1, self4, carry1))
    else ok (cont (iter1, { self3 with a := v }, carry))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_round]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.deal_round_loop0
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (width : Std.Usize) (carry : Std.Usize) :
  Result adder.Adder
  := do
  loop
    (fun (iter1, self1, carry1) => adder.Adder.deal_round_loop0.body width
      iter1 self1 carry1)
    (iter, self, carry)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_round]: loop body 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.deal_round_loop1_loop0.body
  (places : alloc.vec.Vec Std.Usize) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (m : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    (alloc.vec.Vec Std.Usize)) (adder.Adder × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, m))
  | some s =>
    let i ← core.num.Usize.wrapping_neg s
    let low ← lift (s &&& i)
    if s = low
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          places d
      let i2 ← lift (UScalar.cast .U64 low)
      let i3 ← core.num.U64.trailing_zeros i2
      let i4 ← lift (UScalar.cast .Usize i3)
      let i5 ← i1 + i4
      let i6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.a i5
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) m s
      let m1 := index_mut_back i6
      ok (cont (iter1, self, m1))
    else
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) m
          low
      let i2 ← lift (s ^^^ low)
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) m
          i2
      let (i4, self1) ← adder.Adder.product self i1 i3
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) m s
      let m1 := index_mut_back i4
      ok (cont (iter1, self1, m1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_round]: loop 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.deal_round_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (places : alloc.vec.Vec Std.Usize) (d : Std.Usize)
  (m : alloc.vec.Vec Std.Usize) :
  Result (adder.Adder × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, self1, m1) => adder.Adder.deal_round_loop1_loop0.body places d
      iter1 self1 m1)
    (iter, self, m)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_round]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.deal_round_loop1.body
  (places : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : adder.Plan) (r : adder.Role) (i : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize) (s : mldsa.keccak.Stream)
  (s1 : mldsa.keccak.Stream) (v : alloc.vec.Vec adder.Wire)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec adder.Lin) (v8 : alloc.vec.Vec adder.Lin)
  (v9 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v10 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v11 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (i1 : Std.Usize) (v12 : alloc.vec.Vec Std.Usize)
  (v13 : alloc.vec.Vec Std.Usize) (v14 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v15 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i2 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Plan ×
    adder.Role × Std.Usize × (Array Std.U8 32#usize) × (Array Std.U8 32#usize)
    × mldsa.keccak.Stream × mldsa.keccak.Stream × (alloc.vec.Vec adder.Wire) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) × (alloc.vec.Vec
    (adder.Lin × Std.Usize × wiped.Words)) × (alloc.vec.Vec (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) × Std.Usize × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.U64) × wiped.Words × Std.Usize × (Array
    (Array adder.Rel 2#usize) 3#usize) × Bool) (adder.Plan × adder.Role ×
    Std.Usize × (Array Std.U8 32#usize) × (Array Std.U8 32#usize) ×
    mldsa.keccak.Stream × mldsa.keccak.Stream × (alloc.vec.Vec adder.Wire) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    adder.Lin) × (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec ((alloc.vec.Vec
    Std.Usize) × Std.Usize)) × (alloc.vec.Vec (adder.Lin × Std.Usize ×
    wiped.Words)) × (alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) ×
    Std.Usize))) × Std.Usize × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    Std.U64) × wiped.Words × Std.Usize × (Array (Array adder.Rel 2#usize)
    3#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (p, r, i, a, a1, s, s1, v, v1, v2, v3, v4, v5, v7, v8, v9, v10,
      v11, i1, v12, v13, v14, v15, w, i2, a2, b))
  | some d =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        p.digits d
    let size ← 1#usize <<< i3
    let m ← alloc.vec.from_elem core.clone.CloneUsize 0#usize size
    let (self, m1) ←
      adder.Adder.deal_round_loop1_loop0 { start := 1#usize, «end» := size }
        {
          plan := p,
          role := r,
          words := i,
          seed_a := a,
          seed_b := a1,
          stream_a := s,
          stream_b := s1,
          wires := v,
          index_a := v1,
          index_b := v2,
          r := v3,
          a := v4,
          mono := v5,
          pre := v6,
          g := v7,
          p := v8,
          products := v9,
          pending := v10,
          opened := v11,
          carry_mask := i1,
          top_products := v12,
          eta := v13,
          top_open := v14,
          out := v15,
          inbox := w,
          «at» := i2,
          rel := a2,
          malformed := b
        } places d m
    let v16 ← alloc.vec.Vec.push self.mono m1
    ok (cont (iter1, self.plan, self.role, self.words, self.seed_a,
      self.seed_b, self.stream_a, self.stream_b, self.wires, self.index_a,
      self.index_b, self.r, self.a, v16, self.pre, self.g, self.p,
      self.products, self.pending, self.opened, self.carry_mask,
      self.top_products, self.eta, self.top_open, self.out, self.inbox,
      self.at, self.rel, self.malformed))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_round]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.deal_round_loop1
  (iter : core.ops.range.Range Std.Usize) (p : adder.Plan) (r : adder.Role)
  (i : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (s : mldsa.keccak.Stream) (s1 : mldsa.keccak.Stream)
  (v : alloc.vec.Vec adder.Wire) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec adder.Lin) (v8 : alloc.vec.Vec adder.Lin)
  (v9 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v10 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v11 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (i1 : Std.Usize) (v12 : alloc.vec.Vec Std.Usize)
  (v13 : alloc.vec.Vec Std.Usize) (v14 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v15 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i2 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b : Bool)
  (places : alloc.vec.Vec Std.Usize) :
  Result (adder.Plan × adder.Role × Std.Usize × (Array Std.U8 32#usize) ×
    (Array Std.U8 32#usize) × mldsa.keccak.Stream × mldsa.keccak.Stream ×
    (alloc.vec.Vec adder.Wire) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.Usize)) × (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) × (alloc.vec.Vec
    (adder.Lin × Std.Usize × wiped.Words)) × (alloc.vec.Vec (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) × Std.Usize × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.U64) × wiped.Words × Std.Usize × (Array
    (Array adder.Rel 2#usize) 3#usize) × Bool)
  := do
  loop
    (fun (iter1, p1, r1, i3, a3, a4, s2, s3, v16, v17, v18, v19, v20, v21, v22,
      v23, v24, v25, v26, v27, i4, v28, v29, v30, v31, w1, i5, a5, b1) =>
      adder.Adder.deal_round_loop1.body places iter1 p1 r1 i3 a3 a4 s2 s3 v16
      v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 i4 v28 v29 v30 v31 w1 i5 a5
      b1)
    (iter, p, r, i, a, a1, s, s1, v, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10,
      v11, i1, v12, v13, v14, v15, w, i2, a2, b)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_round]: loop body 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.deal_round_loop2.body
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize) (p : adder.Plan)
  (r : adder.Role) (i : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize) (s : mldsa.keccak.Stream)
  (s1 : mldsa.keccak.Stream) (v : alloc.vec.Vec adder.Wire)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (ret : alloc.vec.Vec Std.Usize) (v6 : alloc.vec.Vec adder.Lin)
  (v7 : alloc.vec.Vec adder.Lin)
  (v8 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v9 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v10 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (i1 : Std.Usize) (v11 : alloc.vec.Vec Std.Usize)
  (v12 : alloc.vec.Vec Std.Usize) (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v14 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i2 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Plan ×
    adder.Role × Std.Usize × (Array Std.U8 32#usize) × (Array Std.U8 32#usize)
    × mldsa.keccak.Stream × mldsa.keccak.Stream × (alloc.vec.Vec adder.Wire) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) × (alloc.vec.Vec
    (adder.Lin × Std.Usize × wiped.Words)) × (alloc.vec.Vec (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) × Std.Usize × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.U64) × wiped.Words × Std.Usize × (Array
    (Array adder.Rel 2#usize) 3#usize) × Bool) (adder.Plan × adder.Role ×
    Std.Usize × (Array Std.U8 32#usize) × (Array Std.U8 32#usize) ×
    mldsa.keccak.Stream × mldsa.keccak.Stream × (alloc.vec.Vec adder.Wire) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) × (alloc.vec.Vec
    (adder.Lin × Std.Usize × wiped.Words)) × (alloc.vec.Vec (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) × Std.Usize × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.U64) × wiped.Words × Std.Usize × (Array
    (Array adder.Rel 2#usize) 3#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (p, r, i, a, a1, s, s1, v, v1, v2, v3, v4, v5, ret, v6, v7, v8,
      v9, v10, i1, v11, v12, v13, v14, w, i2, a2, b1))
  | some i3 =>
    let i4 ← b + i3
    let i5 ← i4 - 1#usize
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v4
        i5
    let i7 ← i3 - 1#usize
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) ret
        i7
    let (next, self) ←
      adder.Adder.product
        {
          plan := p,
          role := r,
          words := i,
          seed_a := a,
          seed_b := a1,
          stream_a := s,
          stream_b := s1,
          wires := v,
          index_a := v1,
          index_b := v2,
          r := v3,
          a := v4,
          mono := v5,
          pre := ret,
          g := v6,
          p := v7,
          products := v8,
          pending := v9,
          opened := v10,
          carry_mask := i1,
          top_products := v11,
          eta := v12,
          top_open := v13,
          out := v14,
          inbox := w,
          «at» := i2,
          rel := a2,
          malformed := b1
        } i6 i8
    let v15 ← alloc.vec.Vec.push self.pre next
    ok (cont (iter1, self.plan, self.role, self.words, self.seed_a,
      self.seed_b, self.stream_a, self.stream_b, self.wires, self.index_a,
      self.index_b, self.r, self.a, self.mono, v15, self.g, self.p,
      self.products, self.pending, self.opened, self.carry_mask,
      self.top_products, self.eta, self.top_open, self.out, self.inbox,
      self.at, self.rel, self.malformed))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_round]: loop 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.deal_round_loop2
  (iter : core.ops.range.Range Std.Usize) (p : adder.Plan) (r : adder.Role)
  (i : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (s : mldsa.keccak.Stream) (s1 : mldsa.keccak.Stream)
  (v : alloc.vec.Vec adder.Wire) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (ret : alloc.vec.Vec Std.Usize) (v6 : alloc.vec.Vec adder.Lin)
  (v7 : alloc.vec.Vec adder.Lin)
  (v8 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v9 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v10 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (i1 : Std.Usize) (v11 : alloc.vec.Vec Std.Usize)
  (v12 : alloc.vec.Vec Std.Usize) (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v14 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i2 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b : Bool) (b1 : Std.Usize) :
  Result (adder.Plan × adder.Role × Std.Usize × (Array Std.U8 32#usize) ×
    (Array Std.U8 32#usize) × mldsa.keccak.Stream × mldsa.keccak.Stream ×
    (alloc.vec.Vec adder.Wire) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.Usize)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) ×
    Std.Usize)) × (alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words)) ×
    (alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))) ×
    Std.Usize × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec Std.U64) ×
    wiped.Words × Std.Usize × (Array (Array adder.Rel 2#usize) 3#usize) × Bool)
  := do
  loop
    (fun (iter1, p1, r1, i3, a3, a4, s2, s3, v15, v16, v17, v18, v19, v20,
      ret1, v21, v22, v23, v24, v25, i4, v26, v27, v28, v29, w1, i5, a5, b2) =>
      adder.Adder.deal_round_loop2.body b1 iter1 p1 r1 i3 a3 a4 s2 s3 v15 v16
      v17 v18 v19 v20 ret1 v21 v22 v23 v24 v25 i4 v26 v27 v28 v29 w1 i5 a5 b2)
    (iter, p, r, i, a, a1, s, s1, v, v1, v2, v3, v4, v5, ret, v6, v7, v8, v9,
      v10, i1, v11, v12, v13, v14, w, i2, a2, b)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_round]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.deal_round
  (self : adder.Adder) (view : Array Std.U8 64#usize) :
  Result adder.Adder
  := do
  let self1 ← adder.Adder.key self view
  let width ← adder.Plan.width self1.plan
  let self2 ←
    adder.Adder.deal_round_loop0 { start := 0#usize, «end» := width } self1
      width 0#usize
  let places ← adder.Plan.places self2.plan
  let i := alloc.vec.Vec.len self2.plan.digits
  let (p, r, i1, a, a1, s, s1, v, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, i2,
    v11, v12, v13, v14, w, i3, a2, b) ←
    adder.Adder.deal_round_loop1 { start := 0#usize, «end» := i } self2.plan
      self2.role self2.words self2.seed_a self2.seed_b self2.stream_a
      self2.stream_b self2.wires self2.index_a self2.index_b self2.r 
      self2.a self2.mono self2.pre self2.g self2.p self2.products self2.pending
      self2.opened self2.carry_mask self2.top_products self2.eta self2.top_open
      self2.out self2.inbox self2.at self2.rel self2.malformed places
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v4
      p.low
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ 0#usize, i4 ] : Array
      Std.Usize 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (p1, r1, i5, a3, a4, s2, s3, v15, v16, v17, v18, v19, v20, v21, v22, v23,
    v24, v25, v26, i6, v27, v28, v29, v30, w1, i7, a5, b1) ←
    adder.Adder.deal_round_loop2 { start := 2#usize, «end» := p.top } p r i1 a
      a1 s s1 v v1 v2 v3 v4 v5 ret v6 v7 v8 v9 v10 i2 v11 v12 v13 v14 w i3 a2 b
      p.low
  adder.Adder.digit_values
    {
      plan := p1,
      role := r1,
      words := i5,
      seed_a := a3,
      seed_b := a4,
      stream_a := s2,
      stream_b := s3,
      wires := v15,
      index_a := v16,
      index_b := v17,
      r := v18,
      a := v19,
      mono := v20,
      pre := v21,
      g := v22,
      p := v23,
      products := v24,
      pending := v25,
      opened := v26,
      carry_mask := i6,
      top_products := v27,
      eta := v28,
      top_open := v29,
      out := v30,
      inbox := w1,
      «at» := i7,
      rel := a5,
      malformed := b1
    }

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::openings_of]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.openings_of_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Bool))) (alloc.vec.Vec (Std.Usize × Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ← alloc.vec.Vec.push out (i, false)
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::openings_of]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.openings_of_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (alloc.vec.Vec (Std.Usize × Bool))
  := do
  loop
    (fun (iter1, out1) => adder.Adder.openings_of_loop0.body iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::openings_of]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.openings_of_loop1.body
  (k : Std.Usize) (need : Slice Bool) (nd : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Bool))) (alloc.vec.Vec (Std.Usize × Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if i > 0#usize
    then let out1 ← alloc.vec.Vec.push out (i, true)
         ok (cont (iter1, out1))
    else
      let i1 ← nd + k
      let b ← Slice.index_usize need i1
      if b
      then let out1 ← alloc.vec.Vec.push out (i, true)
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::openings_of]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.openings_of_loop1
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (need : Slice Bool)
  (nd : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (alloc.vec.Vec (Std.Usize × Bool))
  := do
  loop
    (fun (iter1, out1) => adder.Adder.openings_of_loop1.body k need nd iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::openings_of]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.openings_of
  (self : adder.Adder) (k : Std.Usize) (need : Slice Bool) :
  Result (alloc.vec.Vec (Std.Usize × Bool))
  := do
  let nd := alloc.vec.Vec.len self.plan.digits
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.nodes k
  let children ← alloc.vec.CloneVec.clone core.clone.CloneUsize v
  let i := alloc.vec.Vec.len children
  let last ← i - 1#usize
  let out ←
    adder.Adder.openings_of_loop0 { start := 0#usize, «end» := last }
      (alloc.vec.Vec.new (Std.Usize × Bool))
  let i1 := alloc.vec.Vec.len children
  adder.Adder.openings_of_loop1 { start := 0#usize, «end» := i1 } k need nd out

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::share]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.share_loop0_loop0.body
  (half : alloc.vec.Vec Std.U64) (coef : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) half
        w
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) coef
        w
    let i2 ← lift (i &&& i1)
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out w
    let i4 ← lift (i3 ^^^ i2)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::share]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.share_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (half : alloc.vec.Vec Std.U64) (coef : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.share_loop0_loop0.body half coef iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::share]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.share_loop0.body
  (self : adder.Adder) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v t
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire)
        self.wires i
    let half ← Array.index_usize w.half h
    let coef ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v1 t
    let out1 ←
      adder.Adder.share_loop0_loop0 { start := 0#usize, «end» := self.words }
        out half coef
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::share]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.share_loop0
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (h : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.share_loop0.body self v v1 h iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::share]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.share
  (self : adder.Adder) (value : adder.Lin) (h : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let (self1, value1, out) ←
    if h = 0#usize
    then
      do
      let out1 ← alloc.vec.CloneVec.clone core.clone.CloneU64 value.constant
      ok (self, value, out1)
    else
      do
      let out1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 self.words
      ok (self, value, out1)
  let i := alloc.vec.Vec.len value1.wires
  adder.Adder.share_loop0 { start := 0#usize, «end» := i } self1 value1.wires
    value1.coefs h out

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::masked_share]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.masked_share_loop.body
  (v : alloc.vec.Vec adder.Wire) (m : Std.Usize) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (own : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some w =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire) v
        m
    let v1 ← Array.index_usize w1.half h
    let mask ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 w
    let (i, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        own w
    let i1 ← lift (i ^^^ mask)
    let own1 := index_mut_back i1
    ok (cont (iter1, own1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::masked_share]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.masked_share_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec adder.Wire)
  (m : Std.Usize) (h : Std.Usize) (own : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, own1) => adder.Adder.masked_share_loop.body v m h iter1 own1)
    (iter, own)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::masked_share]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.masked_share
  (self : adder.Adder) (value : adder.Lin) (m : Std.Usize) (h : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let own ← adder.Adder.share self value h
  adder.Adder.masked_share_loop { start := 0#usize, «end» := self.words }
    self.wires m h own

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::say_half]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.say_half_loop.body
  (self : adder.Adder) (v : alloc.vec.Vec Std.Usize) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (adder.Adder × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, factors))
  | some t =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v t
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire)
        self.wires i
    let v1 ← Array.index_usize w.half h
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v1
    let factors1 ← alloc.vec.Vec.push factors v2
    ok (cont (iter1, factors1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::say_half]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.say_half_loop
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (v : alloc.vec.Vec Std.Usize) (h : Std.Usize)
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (adder.Adder × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, factors1) => adder.Adder.say_half_loop.body self v h iter1
      factors1)
    (iter, factors)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::say_half]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.say_half
  (self : adder.Adder) (value : adder.Lin) (m : Std.Usize) (h : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × adder.Adder)
  := do
  let i := alloc.vec.Vec.len value.wires
  let factors := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) i
  let i1 := alloc.vec.Vec.len value.wires
  let (self1, factors1) ←
    adder.Adder.say_half_loop { start := 0#usize, «end» := i1 } self
      value.wires h factors
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire)
      self1.wires m
  let v ← Array.index_usize w.half h
  let mask ← alloc.vec.CloneVec.clone core.clone.CloneU64 v
  let i2 ← adder.FIRST + h
  let (a, index_mut_back) ← Array.index_mut_usize self1.rel i2
  let (r, index_mut_back1) ← Array.index_mut_usize a 0#usize
  let r1 ← adder.Rel.push r factors1 mask
  let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq self1.role adder.Role.Dealer
  if b
  then
    let a1 := index_mut_back1 r1
    let a2 := index_mut_back a1
    ok (alloc.vec.Vec.new Std.U64, { self1 with rel := a2 })
  else
    let a1 := index_mut_back1 r1
    let a2 := index_mut_back a1
    let own ← adder.Adder.masked_share { self1 with rel := a2 } value m h
    let s := alloc.vec.Vec.deref own
    let s1 := alloc.vec.Vec.deref value.constant
    let linear ← adder.linear_part h s s1
    let i3 ← adder.FIRST + h
    let (a3, index_mut_back2) ← Array.index_mut_usize a2 i3
    let (r2, index_mut_back3) ← Array.index_mut_usize a3 1#usize
    let v1 ←
      alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
        core.clone.CloneU64) value.coefs
    let r3 ← adder.Rel.push r2 v1 linear
    let a4 := index_mut_back3 r3
    let a5 := index_mut_back2 a4
    ok (own, { self1 with rel := a5 })

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::say]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.say_loop.body
  (value : adder.Lin) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : adder.Adder) (message : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    (alloc.vec.Vec Std.U64)) (adder.Adder × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, message))
  | some h =>
    let b ← adder.Adder.holds self h
    if b
    then
      let (message1, self1) ← adder.Adder.say_half self value m h
      ok (cont (iter1, self1, message1))
    else ok (cont (iter1, self, message))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::say]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.say_loop
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (value : adder.Lin) (m : Std.Usize) (message : alloc.vec.Vec Std.U64) :
  Result (adder.Adder × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, self1, message1) => adder.Adder.say_loop.body value m iter1
      self1 message1)
    (iter, self, message)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::say]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.say
  (self : adder.Adder) (value : adder.Lin) :
  Result ((alloc.vec.Vec Std.U64) × adder.Adder)
  := do
  let (m, self1) ← adder.Adder.mask self
  let (self2, message) ←
    adder.Adder.say_loop { start := 0#usize, «end» := 2#usize } self1 value m
      (alloc.vec.Vec.new Std.U64)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 message
  let v1 ← alloc.vec.Vec.push self2.pending (value, m, v)
  ok (message, { self2 with pending := v1 })

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::open_node]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.open_node_loop.body
  (k : Std.Usize) (list : alloc.vec.Vec (Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    (alloc.vec.Vec Std.U64)) (adder.Adder × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.plan.nodes k
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) list j
    let child ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let (_, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) list j
    let value ←
      if b
      then
        do
        let l ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Lin)
            self.p child
        adder.Lin.Insts.CoreCloneClone.clone l
      else
        do
        let l ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Lin)
            self.g child
        adder.Lin.Insts.CoreCloneClone.clone l
    let (v1, self1) ← adder.Adder.say self value
    let s := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (cont (iter1, self1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::open_node]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.open_node_loop
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) (k : Std.Usize)
  (out : alloc.vec.Vec Std.U64) (list : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (adder.Adder × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, self1, out1) => adder.Adder.open_node_loop.body k list iter1
      self1 out1)
    (iter, self, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::open_node]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.open_node
  (self : adder.Adder) (k : Std.Usize) (need : Slice Bool)
  (out : alloc.vec.Vec Std.U64) :
  Result (adder.Adder × (alloc.vec.Vec Std.U64))
  := do
  let list ← adder.Adder.openings_of self k need
  let i := alloc.vec.Vec.len list
  adder.Adder.open_node_loop { start := 0#usize, «end» := i } self k out list

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::open]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.open_loop.body
  (e : Std.Usize) (need : alloc.vec.Vec Bool) (ex : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U64) × adder.Adder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) ex
        k
    if i = e
    then
      let s := alloc.vec.Vec.deref need
      let (self1, out1) ← adder.Adder.open_node self k s out
      ok (cont (iter1, self1, out1))
    else ok (cont (iter1, self, out))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::open]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.open_loop
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) (e : Std.Usize)
  (out : alloc.vec.Vec Std.U64) (need : alloc.vec.Vec Bool)
  (ex : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × adder.Adder)
  := do
  loop
    (fun (iter1, self1, out1) => adder.Adder.open_loop.body e need ex iter1
      self1 out1)
    (iter, self, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::open]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.open
  (self : adder.Adder) (e : Std.Usize) (view : Array Std.U8 64#usize) :
  Result ((alloc.vec.Vec Std.U64) × adder.Adder)
  := do
  let self1 ← adder.Adder.key self view
  let i ← adder.OPENED * self1.words
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let need ← adder.Plan.needs_p self1.plan
  let nd := alloc.vec.Vec.len self1.plan.digits
  let i1 ← adder.Plan.exchanges self1.plan
  if e = i1
  then
    let i2 := alloc.vec.Vec.len self1.plan.nodes
    let i3 ← nd + i2
    let i4 ← i3 - 1#usize
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Lin)
        self1.g i4
    let root ← adder.Lin.Insts.CoreCloneClone.clone l
    let (v, self2) ←
      adder.Adder.say
        {
          self1
            with
            pending :=
              (alloc.vec.Vec.new (adder.Lin × Std.Usize × wiped.Words))
        } root
    let (_, i5, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin ×
        Std.Usize × wiped.Words)) self2.pending 0#usize
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (out1, { self2 with carry_mask := i5 })
  else
    let ex ← adder.Plan.node_exchanges self1.plan
    let i2 := alloc.vec.Vec.len self1.plan.nodes
    adder.Adder.open_loop { start := 0#usize, «end» := i2 }
      {
        self1
          with
          pending := (alloc.vec.Vec.new (adder.Lin × Std.Usize × wiped.Words))
      } e out need ex

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_lists]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.product_lists_loop0_loop0.body
  (masks : Slice Std.Usize) (list : alloc.vec.Vec (Std.Usize × Bool))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (ops : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ops)
  | some j =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) list j
    if i1 = i
    then
      let (_, b) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Bool)) list j
      if b
      then
        let (i2, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × Bool)) list j
        if i2 > i
        then
          let (_, b1) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (Std.Usize × Bool)) list j
          if b1
          then
            let i3 ← Slice.index_usize masks j
            let ops1 ← alloc.vec.Vec.push ops i3
            ok (cont (iter1, ops1))
          else ok (cont (iter1, ops))
        else ok (cont (iter1, ops))
      else
        let i2 ← Slice.index_usize masks j
        let ops1 ← alloc.vec.Vec.push ops i2
        ok (cont (iter1, ops1))
    else
      let (i2, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Bool)) list j
      if i2 > i
      then
        let (_, b) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × Bool)) list j
        if b
        then
          let i3 ← Slice.index_usize masks j
          let ops1 ← alloc.vec.Vec.push ops i3
          ok (cont (iter1, ops1))
        else ok (cont (iter1, ops))
      else ok (cont (iter1, ops))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_lists]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.product_lists_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.Usize)
  (list : alloc.vec.Vec (Std.Usize × Bool)) (i : Std.Usize)
  (ops : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, ops1) => adder.Adder.product_lists_loop0_loop0.body masks list
      i iter1 ops1)
    (iter, ops)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_lists]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.product_lists_loop0.body
  (masks : Slice Std.Usize) (list : alloc.vec.Vec (Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := alloc.vec.Vec.len list
    let ops ←
      adder.Adder.product_lists_loop0_loop0 { start := 0#usize, «end» := i1 }
        masks list i (alloc.vec.Vec.new Std.Usize)
    let out1 ← alloc.vec.Vec.push out ops
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_lists]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.product_lists_loop0
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.Usize)
  (list : alloc.vec.Vec (Std.Usize × Bool))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, out1) => adder.Adder.product_lists_loop0.body masks list iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_lists]: loop body 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.product_lists_loop1.body
  (masks : Slice Std.Usize) (list : alloc.vec.Vec (Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize) (ops : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ops)
  | some j =>
    let (_, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) list j
    if b
    then
      let i ← Slice.index_usize masks j
      let ops1 ← alloc.vec.Vec.push ops i
      ok (cont (iter1, ops1))
    else ok (cont (iter1, ops))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_lists]: loop 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.product_lists_loop1
  (iter : core.ops.range.Range Std.Usize) (masks : Slice Std.Usize)
  (list : alloc.vec.Vec (Std.Usize × Bool)) (ops : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, ops1) => adder.Adder.product_lists_loop1.body masks list iter1
      ops1)
    (iter, ops)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_lists]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.product_lists
  (self : adder.Adder) (k : Std.Usize) (masks : Slice Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  let need ← adder.Plan.needs_p self.plan
  let s := alloc.vec.Vec.deref need
  let list ← adder.Adder.openings_of self k s
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.nodes k
  let children ← alloc.vec.CloneVec.clone core.clone.CloneUsize v
  let i := alloc.vec.Vec.len children
  let last ← i - 1#usize
  let out ←
    adder.Adder.product_lists_loop0 { start := 0#usize, «end» := last } masks
      list (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize))
  let nd := alloc.vec.Vec.len self.plan.digits
  let i1 ← nd + k
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) need i1
  if b
  then
    let i2 := alloc.vec.Vec.len list
    let ops ←
      adder.Adder.product_lists_loop1 { start := 0#usize, «end» := i2 } masks
        list (alloc.vec.Vec.new Std.Usize)
    alloc.vec.Vec.push out ops
  else ok out

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_place]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.product_place_loop.body
  (v : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (set : Slice Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    if found = count
    then
      let (v1, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ((alloc.vec.Vec Std.Usize) × Std.Usize)) v i
      let b ←
        alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
          core.cmp.PartialEqUsize v1 set
      if b
      then ok (cont (iter1, i))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_place]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.product_place_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (set : Slice Std.Usize) (count : Std.Usize) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => adder.Adder.product_place_loop.body v set count
      iter1 found1)
    (iter, found)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::product_place]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.product_place
  (self : adder.Adder) (set : Slice Std.Usize) : Result Std.Usize := do
  let count := alloc.vec.Vec.len self.products
  adder.Adder.product_place_loop { start := 0#usize, «end» := count }
    self.products set count count

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::mask_product]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.mask_product
  (self : adder.Adder) (set : Slice Std.Usize) :
  Result (Std.Usize × adder.Adder)
  := do
  let found ← adder.Adder.product_place self set
  let i := alloc.vec.Vec.len self.products
  if found < i
  then
    let (_, wire) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec Std.Usize) × Std.Usize)) self.products found
    ok (wire, self)
  else
    let n := Slice.len set
    let (self1, head) ←
      if n = 2#usize
      then do
           let head1 ← Slice.index_usize set 0#usize
           ok (self, head1)
      else
        do
        let i1 ← n - 1#usize
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) set
            { «end» := i1 }
        let (head1, self2) ← adder.Adder.mask_product self s
        ok (self2, head1)
    let i1 ← n - 1#usize
    let i2 ← Slice.index_usize set i1
    let (wire, self2) ← adder.Adder.product self1 head i2
    let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
    let v1 ← alloc.vec.Vec.push self2.products (v, wire)
    ok (wire, { self2 with products := v1 })
partial_fixpoint

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::pending_masks]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.pending_masks_loop.body
  (v : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin ×
        Std.Usize × wiped.Words)) v i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::pending_masks]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.pending_masks_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.pending_masks_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::pending_masks]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.pending_masks
  (self : adder.Adder) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.pending
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := alloc.vec.Vec.len self.pending
  adder.Adder.pending_masks_loop { start := 0#usize, «end» := i1 } self.pending
    out

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_sets]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.deal_sets_loop.body
  (ops : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : adder.Adder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder)
    adder.Adder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some s =>
    let set ← adder.chosen ops s
    let i := alloc.vec.Vec.len set
    if i >= 2#usize
    then
      let s1 := alloc.vec.Vec.deref set
      let (_, self1) ← adder.Adder.mask_product self s1
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_sets]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.deal_sets_loop
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (ops : Slice Std.Usize) :
  Result adder.Adder
  := do
  loop
    (fun (iter1, self1) => adder.Adder.deal_sets_loop.body ops iter1 self1)
    (iter, self)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_sets]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.deal_sets
  (self : adder.Adder) (ops : Slice Std.Usize) : Result adder.Adder := do
  let i := Slice.len ops
  let i1 ← 1#usize <<< i
  adder.Adder.deal_sets_loop { start := 1#usize, «end» := i1 } self ops

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_node]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.deal_node_loop.body
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder)
    adder.Adder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) lists l
    let s := alloc.vec.Vec.deref v
    let self1 ← adder.Adder.deal_sets self s
    ok (cont (iter1, self1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_node]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.deal_node_loop
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result adder.Adder
  := do
  loop
    (fun (iter1, self1) => adder.Adder.deal_node_loop.body lists iter1 self1)
    (iter, self)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_node]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.deal_node
  (self : adder.Adder) (k : Std.Usize) (masks : Slice Std.Usize)
  («at» : Std.Usize) :
  Result (Std.Usize × adder.Adder)
  := do
  let need ← adder.Plan.needs_p self.plan
  let s := alloc.vec.Vec.deref need
  let v ← adder.Adder.openings_of self k s
  let count := alloc.vec.Vec.len v
  let i ← «at» + count
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.Usize) masks { start := «at», «end» := i }
  let lists ← adder.Adder.product_lists self k s1
  let i1 := alloc.vec.Vec.len lists
  let self1 ←
    adder.Adder.deal_node_loop { start := 0#usize, «end» := i1 } self lists
  ok (count, self1)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_products]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.deal_products_loop0.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (p : adder.Plan)
  (r : adder.Role) (i : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize) (s : mldsa.keccak.Stream)
  (s1 : mldsa.keccak.Stream) (v : alloc.vec.Vec adder.Wire)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec adder.Lin) (v8 : alloc.vec.Vec adder.Lin)
  (v9 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v10 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v11 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (m1 : Std.Usize) (ret : alloc.vec.Vec Std.Usize)
  (v12 : alloc.vec.Vec Std.Usize) (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v14 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i1 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Plan ×
    adder.Role × Std.Usize × (Array Std.U8 32#usize) × (Array Std.U8 32#usize)
    × mldsa.keccak.Stream × mldsa.keccak.Stream × (alloc.vec.Vec adder.Wire) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) × (alloc.vec.Vec
    (adder.Lin × Std.Usize × wiped.Words)) × (alloc.vec.Vec (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) × Std.Usize × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.U64) × wiped.Words × Std.Usize × (Array
    (Array adder.Rel 2#usize) 3#usize) × Bool) (adder.Plan × adder.Role ×
    Std.Usize × (Array Std.U8 32#usize) × (Array Std.U8 32#usize) ×
    mldsa.keccak.Stream × mldsa.keccak.Stream × (alloc.vec.Vec adder.Wire) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) × (alloc.vec.Vec
    (adder.Lin × Std.Usize × wiped.Words)) × (alloc.vec.Vec (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) × Std.Usize × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.U64) × wiped.Words × Std.Usize × (Array
    (Array adder.Rel 2#usize) 3#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (p, r, i, a, a1, s, s1, v, v1, v2, v3, v4, v5, v6, v7, v8, v9,
      v10, v11, m1, ret, v12, v13, v14, w, i1, a2, b))
  | some i2 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v6
        i2
    let (wire, self) ←
      adder.Adder.product
        {
          plan := p,
          role := r,
          words := i,
          seed_a := a,
          seed_b := a1,
          stream_a := s,
          stream_b := s1,
          wires := v,
          index_a := v1,
          index_b := v2,
          r := v3,
          a := v4,
          mono := v5,
          pre := v6,
          g := v7,
          p := v8,
          products := v9,
          pending := v10,
          opened := v11,
          carry_mask := m1,
          top_products := ret,
          eta := v12,
          top_open := v13,
          out := v14,
          inbox := w,
          «at» := i1,
          rel := a2,
          malformed := b
        } i3 m
    let v15 ← alloc.vec.Vec.push self.top_products wire
    ok (cont (iter1, self.plan, self.role, self.words, self.seed_a,
      self.seed_b, self.stream_a, self.stream_b, self.wires, self.index_a,
      self.index_b, self.r, self.a, self.mono, self.pre, self.g, self.p,
      self.products, self.pending, self.opened, self.carry_mask, v15, 
      self.eta, self.top_open, self.out, self.inbox, self.at, self.rel,
      self.malformed))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_products]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.deal_products_loop0
  (iter : core.ops.range.Range Std.Usize) (p : adder.Plan) (r : adder.Role)
  (i : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (s : mldsa.keccak.Stream) (s1 : mldsa.keccak.Stream)
  (v : alloc.vec.Vec adder.Wire) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec adder.Lin) (v8 : alloc.vec.Vec adder.Lin)
  (v9 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v10 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v11 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (m : Std.Usize) (ret : alloc.vec.Vec Std.Usize)
  (v12 : alloc.vec.Vec Std.Usize) (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v14 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i1 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b : Bool) (m1 : Std.Usize) :
  Result (adder.Plan × adder.Role × Std.Usize × (Array Std.U8 32#usize) ×
    (Array Std.U8 32#usize) × mldsa.keccak.Stream × mldsa.keccak.Stream ×
    (alloc.vec.Vec adder.Wire) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.Usize)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) ×
    Std.Usize)) × (alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words)) ×
    (alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))) ×
    Std.Usize × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec Std.U64) ×
    wiped.Words × Std.Usize × (Array (Array adder.Rel 2#usize) 3#usize) × Bool)
  := do
  loop
    (fun (iter1, p1, r1, i2, a3, a4, s2, s3, v15, v16, v17, v18, v19, v20, v21,
      v22, v23, v24, v25, v26, m2, ret1, v27, v28, v29, w1, i3, a5, b1) =>
      adder.Adder.deal_products_loop0.body m1 iter1 p1 r1 i2 a3 a4 s2 s3 v15
      v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 m2 ret1 v27 v28 v29 w1 i3 a5
      b1)
    (iter, p, r, i, a, a1, s, s1, v, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10,
      v11, m, ret, v12, v13, v14, w, i1, a2, b)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_products]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.deal_products_loop1.body
  (e : Std.Usize) (masks : alloc.vec.Vec Std.Usize)
  (ex : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : adder.Adder) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    Std.Usize) adder.Adder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) ex
        k
    if i = e
    then
      let s := alloc.vec.Vec.deref masks
      let (i1, self1) ← adder.Adder.deal_node self k s «at»
      let at1 ← «at» + i1
      ok (cont (iter1, self1, at1))
    else ok (cont (iter1, self, «at»))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_products]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.deal_products_loop1
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) (e : Std.Usize)
  (masks : alloc.vec.Vec Std.Usize) (ex : alloc.vec.Vec Std.Usize)
  («at» : Std.Usize) :
  Result adder.Adder
  := do
  loop
    (fun (iter1, self1, at1) => adder.Adder.deal_products_loop1.body e masks ex
      iter1 self1 at1)
    (iter, self, «at»)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::deal_products]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.deal_products
  (self : adder.Adder) (e : Std.Usize) : Result adder.Adder := do
  let i ← adder.Plan.exchanges self.plan
  if e = i
  then
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array
        Std.Usize 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (p, r, i1, a, a1, s, s1, v, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10,
      v11, i2, v12, v13, v14, v15, w, i3, a2, b) ←
      adder.Adder.deal_products_loop0
        { start := 1#usize, «end» := self.plan.top } self.plan self.role
        self.words self.seed_a self.seed_b self.stream_a self.stream_b
        self.wires self.index_a self.index_b self.r self.a self.mono 
        self.pre self.g self.p self.products self.pending self.opened
        self.carry_mask ret self.eta self.top_open self.out self.inbox 
        self.at self.rel self.malformed self.carry_mask
    ok
      {
        plan := p,
        role := r,
        words := i1,
        seed_a := a,
        seed_b := a1,
        stream_a := s,
        stream_b := s1,
        wires := v,
        index_a := v1,
        index_b := v2,
        r := v3,
        a := v4,
        mono := v5,
        pre := v6,
        g := v7,
        p := v8,
        products := v9,
        pending := v10,
        opened := v11,
        carry_mask := i2,
        top_products := v12,
        eta := v13,
        top_open := v14,
        out := v15,
        inbox := w,
        «at» := i3,
        rel := a2,
        malformed := b
      }
  else
    let masks ← adder.Adder.pending_masks self
    let ex ← adder.Plan.node_exchanges self.plan
    let i1 := alloc.vec.Vec.len self.plan.nodes
    adder.Adder.deal_products_loop1 { start := 0#usize, «end» := i1 } self e
      masks ex 0#usize

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.expand_loop0.body
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (masks : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some i =>
    let (_, i1) ← Slice.index_usize ops i
    let masks1 ← alloc.vec.Vec.push masks i1
    ok (cont (iter1, masks1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.expand_loop0
  (iter : core.ops.range.Range Std.Usize)
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize))
  (masks : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, masks1) => adder.Adder.expand_loop0.body ops iter1 masks1)
    (iter, masks)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.expand_loop1.body
  (masks : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : adder.Adder) (wires : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    (alloc.vec.Vec Std.Usize)) (adder.Adder × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, wires))
  | some s =>
    let s1 := alloc.vec.Vec.deref masks
    let set ← adder.chosen s1 s
    let i := alloc.vec.Vec.len set
    let (self1, wire) ←
      if i = 1#usize
      then
        do
        let wire1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            set 0#usize
        ok (self, wire1)
      else
        do
        let s2 := alloc.vec.Vec.deref set
        let (wire1, self2) ← adder.Adder.mask_product self s2
        ok (self2, wire1)
    let wires1 ← alloc.vec.Vec.push wires wire
    ok (cont (iter1, self1, wires1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.expand_loop1
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (wires : alloc.vec.Vec Std.Usize) (masks : alloc.vec.Vec Std.Usize) :
  Result (adder.Adder × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, self1, wires1) => adder.Adder.expand_loop1.body masks iter1
      self1 wires1)
    (iter, self, wires)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop body 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.expand_loop2.body
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (constant : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done constant)
  | some i =>
    let s := alloc.vec.Vec.deref constant
    let (v, _) ← Slice.index_usize ops i
    let s1 := alloc.vec.Vec.deref v
    let constant1 ← adder.and s s1
    ok (cont (iter1, constant1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.expand_loop2
  (iter : core.ops.range.Range Std.Usize)
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize))
  (constant : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, constant1) => adder.Adder.expand_loop2.body ops iter1
      constant1)
    (iter, constant)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop body 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.expand_loop3.body
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (masks : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some i =>
    let (_, i1) ← Slice.index_usize ops i
    let masks1 ← alloc.vec.Vec.push masks i1
    ok (cont (iter1, masks1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.expand_loop3
  (iter : core.ops.range.Range Std.Usize)
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize))
  (masks : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, masks1) => adder.Adder.expand_loop3.body ops iter1 masks1)
    (iter, masks)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop body 5:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.expand_loop4_loop0.body
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (coef : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coef)
  | some i =>
    let i1 ← s >>> i
    let i2 ← lift (i1 &&& 1#usize)
    if i2 = 0#usize
    then
      let s1 := alloc.vec.Vec.deref coef
      let (v, _) ← Slice.index_usize ops i
      let s2 := alloc.vec.Vec.deref v
      let coef1 ← adder.and s1 s2
      ok (cont (iter1, coef1))
    else ok (cont (iter1, coef))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop 5:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.expand_loop4_loop0
  (iter : core.ops.range.Range Std.Usize)
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) (s : Std.Usize)
  (coef : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, coef1) => adder.Adder.expand_loop4_loop0.body ops s iter1
      coef1)
    (iter, coef)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop body 4:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.expand_loop4.body
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) (n : Std.Usize)
  (masks : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : adder.Plan) (r : adder.Role) (i : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize) (s : mldsa.keccak.Stream)
  (s1 : mldsa.keccak.Stream) (v : alloc.vec.Vec adder.Wire)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec adder.Lin) (v8 : alloc.vec.Vec adder.Lin)
  (v9 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v10 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v11 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (i1 : Std.Usize) (v12 : alloc.vec.Vec Std.Usize)
  (v13 : alloc.vec.Vec Std.Usize) (v14 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v15 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i2 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b : Bool)
  (wires : alloc.vec.Vec Std.Usize)
  (coefs : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Plan ×
    adder.Role × Std.Usize × (Array Std.U8 32#usize) × (Array Std.U8 32#usize)
    × mldsa.keccak.Stream × mldsa.keccak.Stream × (alloc.vec.Vec adder.Wire) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) × (alloc.vec.Vec
    (adder.Lin × Std.Usize × wiped.Words)) × (alloc.vec.Vec (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) × Std.Usize × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.U64) × wiped.Words × Std.Usize × (Array
    (Array adder.Rel 2#usize) 3#usize) × Bool × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) (adder.Plan × adder.Role ×
    Std.Usize × (Array Std.U8 32#usize) × (Array Std.U8 32#usize) ×
    mldsa.keccak.Stream × mldsa.keccak.Stream × (alloc.vec.Vec adder.Wire) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)) × (alloc.vec.Vec
    (adder.Lin × Std.Usize × wiped.Words)) × (alloc.vec.Vec (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) × Std.Usize × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.U64) × wiped.Words × Std.Usize × (Array
    (Array adder.Rel 2#usize) 3#usize) × Bool × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (p, r, i, a, a1, s, s1, v, v1, v2, v3, v4, v5, v6, v7, v8, v9,
      v10, v11, i1, v12, v13, v14, v15, w, i2, a2, b, wires, coefs))
  | some s2 =>
    let s3 := alloc.vec.Vec.deref masks
    let set ← adder.chosen s3 s2
    let i3 := alloc.vec.Vec.len set
    let (self, wire) ←
      if i3 = 1#usize
      then
        do
        let wire1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            set 0#usize
        ok
          (({
              plan := p,
              role := r,
              words := i,
              seed_a := a,
              seed_b := a1,
              stream_a := s,
              stream_b := s1,
              wires := v,
              index_a := v1,
              index_b := v2,
              r := v3,
              a := v4,
              mono := v5,
              pre := v6,
              g := v7,
              p := v8,
              products := v9,
              pending := v10,
              opened := v11,
              carry_mask := i1,
              top_products := v12,
              eta := v13,
              top_open := v14,
              out := v15,
              inbox := w,
              «at» := i2,
              rel := a2,
              malformed := b
            } : adder.Adder), wire1)
      else
        do
        let s4 := alloc.vec.Vec.deref set
        let (wire1, self1) ←
          adder.Adder.mask_product
            {
              plan := p,
              role := r,
              words := i,
              seed_a := a,
              seed_b := a1,
              stream_a := s,
              stream_b := s1,
              wires := v,
              index_a := v1,
              index_b := v2,
              r := v3,
              a := v4,
              mono := v5,
              pre := v6,
              g := v7,
              p := v8,
              products := v9,
              pending := v10,
              opened := v11,
              carry_mask := i1,
              top_products := v12,
              eta := v13,
              top_open := v14,
              out := v15,
              inbox := w,
              «at» := i2,
              rel := a2,
              malformed := b
            } s4
        ok (self1, wire1)
    let wires1 ← alloc.vec.Vec.push wires wire
    let i4 ← lift (~~~ 0#u64)
    let coef ← alloc.vec.from_elem core.clone.CloneU64 i4 self.words
    let coef1 ←
      adder.Adder.expand_loop4_loop0 { start := 0#usize, «end» := n } ops s2
        coef
    let coefs1 ← alloc.vec.Vec.push coefs coef1
    ok (cont (iter1, self.plan, self.role, self.words, self.seed_a,
      self.seed_b, self.stream_a, self.stream_b, self.wires, self.index_a,
      self.index_b, self.r, self.a, self.mono, self.pre, self.g, self.p,
      self.products, self.pending, self.opened, self.carry_mask,
      self.top_products, self.eta, self.top_open, self.out, self.inbox,
      self.at, self.rel, self.malformed, wires1, coefs1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]: loop 4:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.expand_loop4
  (iter : core.ops.range.Range Std.Usize) (p : adder.Plan) (r : adder.Role)
  (i : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (s : mldsa.keccak.Stream) (s1 : mldsa.keccak.Stream)
  (v : alloc.vec.Vec adder.Wire) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v6 : alloc.vec.Vec Std.Usize)
  (v7 : alloc.vec.Vec adder.Lin) (v8 : alloc.vec.Vec adder.Lin)
  (v9 : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize))
  (v10 : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v11 : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)))
  (i1 : Std.Usize) (v12 : alloc.vec.Vec Std.Usize)
  (v13 : alloc.vec.Vec Std.Usize) (v14 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v15 : alloc.vec.Vec Std.U64) (w : wiped.Words) (i2 : Std.Usize)
  (a2 : Array (Array adder.Rel 2#usize) 3#usize) (b : Bool)
  (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) (n : Std.Usize)
  (wires : alloc.vec.Vec Std.Usize)
  (coefs : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (masks : alloc.vec.Vec Std.Usize) :
  Result (adder.Plan × adder.Role × Std.Usize × (Array Std.U8 32#usize) ×
    (Array Std.U8 32#usize) × mldsa.keccak.Stream × mldsa.keccak.Stream ×
    (alloc.vec.Vec adder.Wire) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec
    Std.Usize)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec adder.Lin) ×
    (alloc.vec.Vec adder.Lin) × (alloc.vec.Vec ((alloc.vec.Vec Std.Usize) ×
    Std.Usize)) × (alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words)) ×
    (alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))) ×
    Std.Usize × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec Std.U64) ×
    wiped.Words × Std.Usize × (Array (Array adder.Rel 2#usize) 3#usize) × Bool
    × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, p1, r1, i3, a3, a4, s2, s3, v16, v17, v18, v19, v20, v21, v22,
      v23, v24, v25, v26, v27, i4, v28, v29, v30, v31, w1, i5, a5, b1, wires1,
      coefs1) => adder.Adder.expand_loop4.body ops n masks iter1 p1 r1 i3 a3 a4
      s2 s3 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 i4 v28 v29 v30 v31
      w1 i5 a5 b1 wires1 coefs1)
    (iter, p, r, i, a, a1, s, s1, v, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10,
      v11, i1, v12, v13, v14, v15, w, i2, a2, b, wires, coefs)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::expand]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.expand
  (self : adder.Adder) (ops : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (adder.Lin × adder.Adder)
  := do
  let n := Slice.len ops
  let dealer ←
    adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.Dealer
  let constant ←
    if dealer
    then ok (alloc.vec.Vec.new Std.U64)
    else
      do
      let i ← lift (~~~ 0#u64)
      alloc.vec.from_elem core.clone.CloneU64 i self.words
  if dealer
  then
    let masks := alloc.vec.Vec.with_capacity Std.Usize n
    let masks1 ←
      adder.Adder.expand_loop0 { start := 0#usize, «end» := n } ops masks
    let i ← 1#usize <<< n
    let (self1, wires) ←
      adder.Adder.expand_loop1 { start := 1#usize, «end» := i } self
        (alloc.vec.Vec.new Std.Usize) masks1
    ok
      ({ wires, coefs := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)), constant
       }, self1)
  else
    let constant1 ←
      adder.Adder.expand_loop2 { start := 0#usize, «end» := n } ops constant
    let masks := alloc.vec.Vec.with_capacity Std.Usize n
    let masks1 ←
      adder.Adder.expand_loop3 { start := 0#usize, «end» := n } ops masks
    let i ← 1#usize <<< n
    let (p, r, i1, a, a1, s, s1, v, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10,
      v11, i2, v12, v13, v14, v15, w, i3, a2, b, wires, coefs) ←
      adder.Adder.expand_loop4 { start := 1#usize, «end» := i } self.plan
        self.role self.words self.seed_a self.seed_b self.stream_a
        self.stream_b self.wires self.index_a self.index_b self.r self.a
        self.mono self.pre self.g self.p self.products self.pending self.opened
        self.carry_mask self.top_products self.eta self.top_open self.out
        self.inbox self.at self.rel self.malformed ops n (alloc.vec.Vec.new
        Std.Usize) (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)) masks1
    ok ({ wires, coefs, constant := constant1 },
      {
        plan := p,
        role := r,
        words := i1,
        seed_a := a,
        seed_b := a1,
        stream_a := s,
        stream_b := s1,
        wires := v,
        index_a := v1,
        index_b := v2,
        r := v3,
        a := v4,
        mono := v5,
        pre := v6,
        g := v7,
        p := v8,
        products := v9,
        pending := v10,
        opened := v11,
        carry_mask := i2,
        top_products := v12,
        eta := v13,
        top_open := v14,
        out := v15,
        inbox := w,
        «at» := i3,
        rel := a2,
        malformed := b
      })

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::sum]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.sum_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (coefs : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done coefs)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v1
    let coefs1 ← alloc.vec.Vec.push coefs v2
    ok (cont (iter1, coefs1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::sum]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (coefs : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, coefs1) => adder.Adder.sum_loop.body v iter1 coefs1)
    (iter, coefs)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::sum]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.sum
  (self : adder.Adder) (x : adder.Lin) (y : adder.Lin) : Result adder.Lin := do
  let wires ← alloc.vec.CloneVec.clone core.clone.CloneUsize x.wires
  let s := alloc.vec.Vec.deref y.wires
  let wires1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneUsize wires s
  let coefs ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU64)
      x.coefs
  let i := alloc.vec.Vec.len y.coefs
  let coefs1 ←
    adder.Adder.sum_loop { start := 0#usize, «end» := i } y.coefs coefs
  let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.Dealer
  if b
  then
    ok
      {
        wires := wires1,
        coefs := coefs1,
        constant := (alloc.vec.Vec.new Std.U64)
      }
  else
    let s1 := alloc.vec.Vec.deref x.constant
    let s2 := alloc.vec.Vec.deref y.constant
    let constant ← adder.xor s1 s2
    ok { wires := wires1, coefs := coefs1, constant }

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::combine_node]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.combine_node_loop0_loop0.body
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) («at» : Std.Usize)
  (list : alloc.vec.Vec (Std.Usize × Bool)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) (alloc.vec.Vec ((alloc.vec.Vec
    Std.U64) × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) list j
    if i1 = i
    then
      let (_, b) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Bool)) list j
      if b
      then
        let (i2, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × Bool)) list j
        if i2 > i
        then
          let (_, b1) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (Std.Usize × Bool)) list j
          if b1
          then
            let i3 ← «at» + j
            let p ← Slice.index_usize values i3
            let p1 ←
              (BuiltinClone ((alloc.vec.Vec Std.U64) × Std.Usize)).clone p
            let v1 ← alloc.vec.Vec.push v p1
            ok (cont (iter1, v1))
          else ok (cont (iter1, v))
        else ok (cont (iter1, v))
      else
        let i2 ← «at» + j
        let p ← Slice.index_usize values i2
        let p1 ← (BuiltinClone ((alloc.vec.Vec Std.U64) × Std.Usize)).clone p
        let v1 ← alloc.vec.Vec.push v p1
        ok (cont (iter1, v1))
    else
      let (i2, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Bool)) list j
      if i2 > i
      then
        let (_, b) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × Bool)) list j
        if b
        then
          let i3 ← «at» + j
          let p ← Slice.index_usize values i3
          let p1 ← (BuiltinClone ((alloc.vec.Vec Std.U64) × Std.Usize)).clone p
          let v1 ← alloc.vec.Vec.push v p1
          ok (cont (iter1, v1))
        else ok (cont (iter1, v))
      else ok (cont (iter1, v))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::combine_node]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.combine_node_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) («at» : Std.Usize)
  (list : alloc.vec.Vec (Std.Usize × Bool)) (i : Std.Usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))
  := do
  loop
    (fun (iter1, v1) => adder.Adder.combine_node_loop0_loop0.body values «at»
      list i iter1 v1)
    (iter, v)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::combine_node]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.combine_node_loop0.body
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) («at» : Std.Usize)
  (list : alloc.vec.Vec (Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) (g : adder.Lin)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    adder.Lin) (adder.Adder × adder.Lin))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, g))
  | some i =>
    let i1 := alloc.vec.Vec.len list
    let v ←
      adder.Adder.combine_node_loop0_loop0 { start := 0#usize, «end» := i1 }
        values «at» list i (alloc.vec.Vec.new ((alloc.vec.Vec Std.U64) ×
        Std.Usize))
    let s := alloc.vec.Vec.deref v
    let (term, self1) ← adder.Adder.expand self s
    let g1 ← adder.Adder.sum self1 g term
    ok (cont (iter1, self1, g1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::combine_node]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.combine_node_loop0
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) («at» : Std.Usize)
  (list : alloc.vec.Vec (Std.Usize × Bool)) (g : adder.Lin) :
  Result (adder.Adder × adder.Lin)
  := do
  loop
    (fun (iter1, self1, g1) => adder.Adder.combine_node_loop0.body values «at»
      list iter1 self1 g1)
    (iter, self, g)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::combine_node]: loop body 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.combine_node_loop1.body
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) («at» : Std.Usize)
  (list : alloc.vec.Vec (Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) (alloc.vec.Vec ((alloc.vec.Vec
    Std.U64) × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let (_, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Bool)) list j
    if b
    then
      let i ← «at» + j
      let p ← Slice.index_usize values i
      let p1 ← (BuiltinClone ((alloc.vec.Vec Std.U64) × Std.Usize)).clone p
      let v1 ← alloc.vec.Vec.push v p1
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::combine_node]: loop 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.combine_node_loop1
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) («at» : Std.Usize)
  (list : alloc.vec.Vec (Std.Usize × Bool))
  (v : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))
  := do
  loop
    (fun (iter1, v1) => adder.Adder.combine_node_loop1.body values «at» list
      iter1 v1)
    (iter, v)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::combine_node]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.combine_node
  (self : adder.Adder) (k : Std.Usize) (need : Slice Bool)
  (values : Slice ((alloc.vec.Vec Std.U64) × Std.Usize)) («at» : Std.Usize) :
  Result (Std.Usize × adder.Adder)
  := do
  let nd := alloc.vec.Vec.len self.plan.digits
  let list ← adder.Adder.openings_of self k need
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.nodes k
  let children ← alloc.vec.CloneVec.clone core.clone.CloneUsize v
  let i := alloc.vec.Vec.len children
  let last ← i - 1#usize
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      children last
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Lin)
      self.g i1
  let g ← adder.Lin.Insts.CoreCloneClone.clone l
  let (self1, g1) ←
    adder.Adder.combine_node_loop0 { start := 0#usize, «end» := last } self
      values «at» list g
  let i2 ← nd + k
  let b ← Slice.index_usize need i2
  if b
  then
    let i3 := alloc.vec.Vec.len list
    let v1 ←
      adder.Adder.combine_node_loop1 { start := 0#usize, «end» := i3 } values
        «at» list (alloc.vec.Vec.new ((alloc.vec.Vec Std.U64) × Std.Usize))
    let s := alloc.vec.Vec.deref v1
    let (p, self2) ← adder.Adder.expand self1 s
    let i4 ← nd + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice adder.Lin)
        self2.g i4
    let i5 ← nd + k
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice adder.Lin)
        self2.p i5
    let i6 := alloc.vec.Vec.len list
    let v2 := index_mut_back g1
    let v3 := index_mut_back1 p
    ok (i6, { self2 with g := v2, p := v3 })
  else
    let i3 ← nd + k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice adder.Lin)
        self1.g i3
    let i4 ← nd + k
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice adder.Lin)
        self1.p i4
    let i5 := alloc.vec.Vec.len list
    let v1 := index_mut_back g1
    let v2 :=
      index_mut_back1
        {
          wires := (alloc.vec.Vec.new Std.Usize),
          coefs := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)),
          constant := (alloc.vec.Vec.new Std.U64)
        }
    ok (i5, { self1 with g := v1, p := v2 })

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.hear_loop0.body
  (v : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))) (alloc.vec.Vec ((alloc.vec.Vec
    Std.U64) × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some j =>
    let (_, i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin ×
        Std.Usize × wiped.Words)) v j
    let v2 ← alloc.vec.Vec.push v1 (alloc.vec.Vec.new Std.U64, i)
    ok (cont (iter1, v2))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.hear_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))
  := do
  loop
    (fun (iter1, v2) => adder.Adder.hear_loop0.body v iter1 v2)
    (iter, v1)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.hear_loop1.body
  (e : Std.Usize) (v : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))
  (need : alloc.vec.Vec Bool) (ex : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    Std.Usize) adder.Adder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) ex
        k
    if i = e
    then
      let s := alloc.vec.Vec.deref need
      let s1 := alloc.vec.Vec.deref v
      let (i1, self1) ← adder.Adder.combine_node self k s s1 «at»
      let at1 ← «at» + i1
      ok (cont (iter1, self1, at1))
    else ok (cont (iter1, self, «at»))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.hear_loop1
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) (e : Std.Usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))
  (need : alloc.vec.Vec Bool) (ex : alloc.vec.Vec Std.Usize) («at» : Std.Usize)
  :
  Result adder.Adder
  := do
  loop
    (fun (iter1, self1, at1) => adder.Adder.hear_loop1.body e v need ex iter1
      self1 at1)
    (iter, self, «at»)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear]: loop body 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.hear_loop2.body
  (r : adder.Role) (i : Std.Usize)
  (v : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (other : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array adder.Rel 2#usize) 3#usize)
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    adder.Rel 2#usize) 3#usize) × (alloc.vec.Vec ((alloc.vec.Vec Std.U64) ×
    Std.Usize))) ((Array (Array adder.Rel 2#usize) 3#usize) × (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, v1))
  | some j =>
    let i1 ← j * i
    let i2 ← j + 1#usize
    let i3 ← i2 * i
    let theirs ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) other { start := i1, «end» := i3 }
    let (_, _, w) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin ×
        Std.Usize × wiped.Words)) v j
    let s := alloc.vec.Vec.deref w
    let value ← adder.xor s theirs
    let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq r adder.Role.First
    let h ← if b
            then ok 1#usize
            else ok 0#usize
    let linear ←
      if h = 0#usize
      then
        do
        let (l, _, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin
            × Std.Usize × wiped.Words)) v j
        let s1 := alloc.vec.Vec.deref l.constant
        adder.xor theirs s1
      else alloc.slice.Slice.to_vec core.clone.CloneU64 theirs
    let (l, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin ×
        Std.Usize × wiped.Words)) v j
    let coefs ←
      alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
        core.clone.CloneU64) l.coefs
    let i4 ← adder.FIRST + h
    let (a1, index_mut_back) ← Array.index_mut_usize a i4
    let (r1, index_mut_back1) ← Array.index_mut_usize a1 1#usize
    let r2 ← adder.Rel.push r1 coefs linear
    let (_, i5, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin ×
        Std.Usize × wiped.Words)) v j
    let v2 ← alloc.vec.Vec.push v1 (value, i5)
    let a2 := index_mut_back1 r2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3, v2))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear]: loop 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.hear_loop2
  (iter : core.ops.range.Range Std.Usize) (r : adder.Role) (i : Std.Usize)
  (v : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (a : Array (Array adder.Rel 2#usize) 3#usize) (other : Slice Std.U64)
  (v1 : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)) :
  Result ((Array (Array adder.Rel 2#usize) 3#usize) × (alloc.vec.Vec
    ((alloc.vec.Vec Std.U64) × Std.Usize)))
  := do
  loop
    (fun (iter1, a1, v2) => adder.Adder.hear_loop2.body r i v other iter1 a1
      v2)
    (iter, a, v1)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear]: loop body 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.hear_loop3.body
  (e : Std.Usize) (v : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))
  (need : alloc.vec.Vec Bool) (ex : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder ×
    Std.Usize) adder.Adder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) ex
        k
    if i = e
    then
      let s := alloc.vec.Vec.deref need
      let s1 := alloc.vec.Vec.deref v
      let (i1, self1) ← adder.Adder.combine_node self k s s1 «at»
      let at1 ← «at» + i1
      ok (cont (iter1, self1, at1))
    else ok (cont (iter1, self, «at»))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear]: loop 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.hear_loop3
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) (e : Std.Usize)
  (v : alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))
  (need : alloc.vec.Vec Bool) (ex : alloc.vec.Vec Std.Usize) («at» : Std.Usize)
  :
  Result adder.Adder
  := do
  loop
    (fun (iter1, self1, at1) => adder.Adder.hear_loop3.body e v need ex iter1
      self1 at1)
    (iter, self, «at»)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.hear
  (self : adder.Adder) (e : Std.Usize) (other : Slice Std.U64) :
  Result (Bool × adder.Adder)
  := do
  let count := alloc.vec.Vec.len self.pending
  let dealer ←
    adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.Dealer
  if dealer
  then
    let v :=
      alloc.vec.Vec.with_capacity ((alloc.vec.Vec Std.U64) × Std.Usize) count
    let v1 ←
      adder.Adder.hear_loop0 { start := 0#usize, «end» := count } self.pending
        v
    let v2 ←
      alloc.vec.CloneVec.clone (BuiltinClone ((alloc.vec.Vec Std.U64) ×
        Std.Usize)) v1
    let v3 ← alloc.vec.Vec.push self.opened v2
    let i ← adder.Plan.exchanges self.plan
    if e = i
    then ok (true, { self with opened := v3 })
    else
      let need ← adder.Plan.needs_p self.plan
      let ex ← adder.Plan.node_exchanges self.plan
      let i1 := alloc.vec.Vec.len self.plan.nodes
      let self1 ←
        adder.Adder.hear_loop1 { start := 0#usize, «end» := i1 }
          { self with opened := v3 } e v1 need ex 0#usize
      ok (true, self1)
  else
    let i := Slice.len other
    let i1 ← count * self.words
    if i != i1
    then ok (false, self)
    else
      let v :=
        alloc.vec.Vec.with_capacity ((alloc.vec.Vec Std.U64) × Std.Usize) count
      let (a, v1) ←
        adder.Adder.hear_loop2 { start := 0#usize, «end» := count } self.role
          self.words self.pending self.rel other v
      let v2 ←
        alloc.vec.CloneVec.clone (BuiltinClone ((alloc.vec.Vec Std.U64) ×
          Std.Usize)) v1
      let v3 ← alloc.vec.Vec.push self.opened v2
      let i2 ← adder.Plan.exchanges self.plan
      if e = i2
      then ok (true, { self with opened := v3, rel := a })
      else
        let need ← adder.Plan.needs_p self.plan
        let ex ← adder.Plan.node_exchanges self.plan
        let i3 := alloc.vec.Vec.len self.plan.nodes
        let self1 ←
          adder.Adder.hear_loop3 { start := 0#usize, «end» := i3 }
            { self with opened := v3, rel := a } e v1 need ex 0#usize
        ok (true, self1)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::top]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.top_loop.body
  (b : Std.Usize) (ones : alloc.vec.Vec Std.U64) (v : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) (dealer : Bool)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Adder × Bool ×
    (alloc.vec.Vec Std.U64)) (adder.Adder × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let (p, r, i1, a, a1, s, s1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
      v12, i2, v13, v14, v15, v16, w, i3, a2, b1, dealer1, iter2, v17, v18,
      v19) ←
      if i = 0#usize
      then
        do
        let coefs ←
          if dealer
          then ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
          else
            do
            let v20 ← alloc.vec.CloneVec.clone core.clone.CloneU64 ones
            let v21 ← alloc.vec.CloneVec.clone core.clone.CloneU64 ones
            let y ←
              lift (Std.Array.to_slice (Array.make 2#usize [ v20, v21 ] : Array
                (alloc.vec.Vec Std.U64) 2#usize))
            ok (alloc.slice.Slice.into_vec y)
        let constant ←
          if dealer
          then ok (alloc.vec.Vec.new Std.U64)
          else alloc.vec.CloneVec.clone core.clone.CloneU64 v
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            self.a b
        let y ←
          lift (Std.Array.to_slice (Array.make 2#usize [ i4, self.carry_mask ]
            : Array Std.Usize 2#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (self.plan, self.role, self.words, self.seed_a, self.seed_b,
          self.stream_a, self.stream_b, self.wires, self.index_a, self.index_b,
          self.r, self.a, self.mono, self.pre, self.g, self.p, self.products,
          self.pending, self.opened, self.carry_mask, self.top_products,
          self.eta, self.top_open, self.out, self.inbox, self.at, self.rel,
          self.malformed, dealer, iter1, ret, coefs, constant)
      else
        do
        let coefs ←
          if dealer
          then ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
          else
            do
            let v20 ← alloc.vec.CloneVec.clone core.clone.CloneU64 ones
            let v21 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v
            let v22 ← alloc.vec.CloneVec.clone core.clone.CloneU64 ones
            let y ←
              lift (Std.Array.to_slice (Array.make 3#usize [ v20, v21, v22 ] :
                Array (alloc.vec.Vec Std.U64) 3#usize))
            ok (alloc.slice.Slice.into_vec y)
        let (self1, constant) ←
          if dealer
          then ok (self, alloc.vec.Vec.new Std.U64)
          else
            do
            let constant1 ←
              alloc.vec.from_elem core.clone.CloneU64 0#u64 self.words
            ok (self, constant1)
        let i4 ← b + i
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            self1.a i4
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            self1.pre i
        let i7 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            self1.top_products i
        let y ←
          lift (Std.Array.to_slice (Array.make 3#usize [ i5, i6, i7 ] : Array
            Std.Usize 3#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (self1.plan, self1.role, self1.words, self1.seed_a, self1.seed_b,
          self1.stream_a, self1.stream_b, self1.wires, self1.index_a,
          self1.index_b, self1.r, self1.a, self1.mono, self1.pre, self1.g,
          self1.p, self1.products, self1.pending, self1.opened,
          self1.carry_mask, self1.top_products, self1.eta, self1.top_open,
          self1.out, self1.inbox, self1.at, self1.rel, self1.malformed, dealer,
          iter1, ret, coefs, constant)
    let (v20, self1) ←
      adder.Adder.say
        {
          plan := p,
          role := r,
          words := i1,
          seed_a := a,
          seed_b := a1,
          stream_a := s,
          stream_b := s1,
          wires := v1,
          index_a := v2,
          index_b := v3,
          r := v4,
          a := v5,
          mono := v6,
          pre := v7,
          g := v8,
          p := v9,
          products := v10,
          pending := v11,
          opened := v12,
          carry_mask := i2,
          top_products := v13,
          eta := v14,
          top_open := v15,
          out := v16,
          inbox := w,
          «at» := i3,
          rel := a2,
          malformed := b1
        } { wires := v17, coefs := v18, constant := v19 }
    let s2 := alloc.vec.Vec.deref v20
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s2
    ok (cont (iter2, self1, dealer1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::top]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.top_loop
  (iter : core.ops.range.Range Std.Usize) (self : adder.Adder) (b : Std.Usize)
  (ones : alloc.vec.Vec Std.U64) (dealer : Bool) (v : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (adder.Adder × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, self1, dealer1, out1) => adder.Adder.top_loop.body b ones v
      iter1 self1 dealer1 out1)
    (iter, self, dealer, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::top]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.top
  (self : adder.Adder) (view : Array Std.U8 64#usize) :
  Result ((alloc.vec.Vec Std.U64) × adder.Adder)
  := do
  let self1 ← adder.Adder.key self view
  let i ← lift (~~~ 0#u64)
  let ones ← alloc.vec.from_elem core.clone.CloneU64 i self1.words
  let dealer ←
    adder.Role.Insts.CoreCmpPartialEqRole.eq self1.role adder.Role.Dealer
  let i1 := alloc.vec.Vec.len self1.opened
  let last ← i1 - 1#usize
  let v ←
    if dealer
    then ok (alloc.vec.Vec.new Std.U64)
    else
      do
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))) self1.opened
          last
      let (v2, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ((alloc.vec.Vec Std.U64) × Std.Usize)) v1 0#usize
      alloc.vec.CloneVec.clone core.clone.CloneU64 v2
  let i2 ← adder.OPENED * self1.words
  let out := alloc.vec.Vec.with_capacity Std.U64 i2
  let (self2, out1) ←
    adder.Adder.top_loop { start := 0#usize, «end» := self1.plan.top }
      {
        self1
          with
          pending := (alloc.vec.Vec.new (adder.Lin × Std.Usize × wiped.Words))
      } self1.plan.low ones dealer v out
  let v1 ← adder.Adder.pending_masks self2
  ok (out1, { self2 with eta := v1 })

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear_top]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.hear_top_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (other : Slice Std.U64) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (a : Array (Array adder.Rel 2#usize) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)) × (Array (Array adder.Rel 2#usize) 3#usize))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (Array (Array adder.Rel 2#usize)
    3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, a))
  | some j =>
    let i1 ← j * i
    let i2 ← j + 1#usize
    let i3 ← i2 * i
    let theirs ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) other { start := i1, «end» := i3 }
    let (_, _, w) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin ×
        Std.Usize × wiped.Words)) v j
    let s := alloc.vec.Vec.deref w
    let v2 ← adder.xor s theirs
    let v3 ← alloc.vec.Vec.push v1 v2
    let linear ←
      if h = 0#usize
      then
        do
        let (l, _, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin
            × Std.Usize × wiped.Words)) v j
        let s1 := alloc.vec.Vec.deref l.constant
        adder.xor theirs s1
      else alloc.slice.Slice.to_vec core.clone.CloneU64 theirs
    let (l, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (adder.Lin ×
        Std.Usize × wiped.Words)) v j
    let coefs ←
      alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
        core.clone.CloneU64) l.coefs
    let i4 ← adder.FIRST + h
    let (a1, index_mut_back) ← Array.index_mut_usize a i4
    let (r, index_mut_back1) ← Array.index_mut_usize a1 1#usize
    let r1 ← adder.Rel.push r coefs linear
    let a2 := index_mut_back1 r1
    let a3 := index_mut_back a2
    ok (cont (iter1, v3, a3))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear_top]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.hear_top_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (a : Array (Array adder.Rel 2#usize) 3#usize) (other : Slice Std.U64)
  (h : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U64)) × (Array (Array adder.Rel
    2#usize) 3#usize))
  := do
  loop
    (fun (iter1, v2, a1) => adder.Adder.hear_top_loop.body i v other h iter1 v2
      a1)
    (iter, v1, a)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::hear_top]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.hear_top
  (self : adder.Adder) (other : Slice Std.U64) :
  Result (Bool × adder.Adder)
  := do
  let count := alloc.vec.Vec.len self.pending
  let i := Slice.len other
  let i1 ← count * self.words
  if i != i1
  then ok (false, self)
  else
    let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.First
    let h ← if b
            then ok 1#usize
            else ok 0#usize
    let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) count
    let (v1, a) ←
      adder.Adder.hear_top_loop { start := 0#usize, «end» := count } 
        self.words self.pending v self.rel other h
    ok (true, { self with top_open := v1, rel := a })

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::eta_halves]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.eta_halves_loop.body
  (v : alloc.vec.Vec adder.Wire) (v1 : alloc.vec.Vec Std.Usize) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire) v
        i1
    let v2 ← Array.index_usize w.half h
    let s := alloc.vec.Vec.deref v2
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::eta_halves]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.eta_halves_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec adder.Wire)
  (v1 : alloc.vec.Vec Std.Usize) (h : Std.Usize) (out : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.eta_halves_loop.body v v1 h iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::eta_halves]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.eta_halves
  (self : adder.Adder) : Result (alloc.vec.Vec Std.U64) := do
  let b ← adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.First
  let h ← if b
          then ok 0#usize
          else ok 1#usize
  let i ← adder.OPENED * self.words
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := alloc.vec.Vec.len self.eta
  adder.Adder.eta_halves_loop { start := 0#usize, «end» := i1 } self.wires
    self.eta h out

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::eta_of]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.eta_of_loop.body
  (v : alloc.vec.Vec adder.Wire) (v1 : alloc.vec.Vec Std.Usize) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire) v
        i1
    let v2 ← Array.index_usize w.half h
    let s := alloc.vec.Vec.deref v2
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::eta_of]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.eta_of_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec adder.Wire)
  (v1 : alloc.vec.Vec Std.Usize) (h : Std.Usize) (out : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.eta_of_loop.body v v1 h iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::eta_of]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.eta_of
  (self : adder.Adder) (h : Std.Usize) : Result (alloc.vec.Vec Std.U64) := do
  let i ← adder.OPENED * self.words
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := alloc.vec.Vec.len self.eta
  adder.Adder.eta_of_loop { start := 0#usize, «end» := i1 } self.wires 
    self.eta h out

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop body 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.output_loop0_loop0_loop0.body
  (i : Std.Usize) (w : Std.Usize) (bits : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i1 ← bits >>> c
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← i3 <<< i
    let i5 ← 64#usize * w
    let i6 ← i5 + c
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i6
    let i8 ← lift (i7 ||| i4)
    let out1 := index_mut_back i8
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop 2:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.output_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (w : Std.Usize) (bits : Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.output_loop0_loop0_loop0.body i w bits
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.output_loop0_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (other_eta : Slice Std.U64) (i1 : Std.Usize) (own : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 w
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) own w
    let i4 ← lift (i2 ^^^ i3)
    let i5 ← i1 * i
    let i6 ← i5 + w
    let i7 ← Slice.index_usize other_eta i6
    let bits ← lift (i4 ^^^ i7)
    let out1 ←
      adder.Adder.output_loop0_loop0_loop0
        { start := 0#usize, «end» := 64#usize } out i1 w bits
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.output_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (other_eta : Slice Std.U64)
  (out : alloc.vec.Vec Std.U32) (i1 : Std.Usize) (own : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.output_loop0_loop0.body i v other_eta i1
      own iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.output_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec adder.Wire) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (other_eta : Slice Std.U64)
  (h : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i1
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice adder.Wire) v
        i2
    let own ← Array.index_usize w.half h
    let out1 ←
      adder.Adder.output_loop0_loop0 { start := 0#usize, «end» := i } i v2
        other_eta out i1 own
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.output_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec adder.Wire) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (other_eta : Slice Std.U64)
  (h : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.output_loop0.body i v v1 v2 other_eta h
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop body 4:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.output_loop1_loop0.body
  (b : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (high : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some i =>
    let i1 ← b + i
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i1
    let i2 ← c / 64#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i2
    let i4 ← c % 64#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< i
    let high1 ← lift (high ||| i8)
    ok (cont (iter1, high1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop 4:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.output_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (c : Std.Usize) (high : Std.U32)
  :
  Result Std.U32
  := do
  loop
    (fun (iter1, high1) => adder.Adder.output_loop1_loop0.body b v c iter1
      high1)
    (iter, high)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop body 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.Adder.output_loop1.body
  (self : adder.Adder) (b : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (mask : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let high ←
      adder.Adder.output_loop1_loop0
        { start := 0#usize, «end» := self.plan.top } b v c 0#u32
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out c
    let i1 ← i + high
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out c
    let i2 ← lift (i1 &&& mask)
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]: loop 3:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.Adder.output_loop1
  (self : adder.Adder) (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (out : alloc.vec.Vec Std.U32)
  (mask : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => adder.Adder.output_loop1.body self b v mask iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::adder::{nunatak_stateless::adder::Adder}::output]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.Adder.output
  (self : adder.Adder) (other_eta : Slice Std.U64) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len other_eta
  let i1 ← self.plan.top * self.words
  if i != i1
  then ok none
  else
    let i2 := alloc.vec.Vec.len self.top_open
    if i2 != self.plan.top
    then ok none
    else
      let b ←
        adder.Role.Insts.CoreCmpPartialEqRole.eq self.role adder.Role.First
      let h ← if b
              then ok 0#usize
              else ok 1#usize
      let i3 ← 64#usize * self.words
      let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
      let out1 ←
        adder.Adder.output_loop0 { start := 0#usize, «end» := self.plan.top }
          self.words self.wires self.eta self.top_open other_eta h out
      let i4 ← 1#u32 <<< self.plan.top
      let mask ← i4 - 1#u32
      let i5 := alloc.vec.Vec.len out1
      let out2 ←
        adder.Adder.output_loop1 self { start := 0#usize, «end» := i5 }
          self.plan.low self.r out1 mask
      ok (some out2)

/-- [nunatak_stateless::adder::slice]: loop body 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.slice_loop0_loop0.body
  (values : Slice Std.U32) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (planes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some p =>
    let i ← Slice.index_usize values c
    let i1 ← i >>> p
    let i2 ← lift (i1 &&& 1#u32)
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← c % 64#usize
    let i5 ← i3 <<< i4
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) planes p
    let i6 ← c / 64#usize
    let (i7, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i6
    let i8 ← lift (i7 ||| i5)
    let v1 := index_mut_back1 i8
    let planes1 := index_mut_back v1
    ok (cont (iter1, planes1))

/-- [nunatak_stateless::adder::slice]: loop 1:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.slice_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (planes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, planes1) => adder.slice_loop0_loop0.body values c iter1
      planes1)
    (iter, planes)

/-- [nunatak_stateless::adder::slice]: loop body 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.adder.slice_loop0.body
  (values : Slice Std.U32) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (planes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let planes1 ←
      adder.slice_loop0_loop0 { start := 0#usize, «end» := width } values
        planes c
    ok (cont (iter1, planes1))

/-- [nunatak_stateless::adder::slice]: loop 0:
    Source: 'nunatak-stateless/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.adder.slice_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (width : Std.Usize) (planes : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, planes1) => adder.slice_loop0.body values width iter1 planes1)
    (iter, planes)

/-- [nunatak_stateless::adder::slice]:
    Source: 'nunatak-stateless/src/adder.rs' -/
def _root_.nunatak_stateless.adder.slice
  (values : Slice Std.U32) (width : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len values
  let words ← i / 64#usize
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 words
  let planes ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v
      width
  let i1 := Slice.len values
  adder.slice_loop0 { start := 0#usize, «end» := i1 } values width planes

end nunatak_stateless
