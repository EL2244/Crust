-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.CoreSrcSliceCmp
import Rust.GraupelKeygen.Funs.Early
import Rust.GraupelKeygen.Funs.Layout
import Rust.GraupelKeygen.Funs.Placement
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::place_of]: loop body 0:
    Source: 'graupel/keygen/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.place_of_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (key : Slice Std.U8)
  (place : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len keys
  if place < i
  then
    let v ← Slice.index_usize keys place
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s key
    if b
    then let place1 ← place + 1#usize
         ok (cont place1)
    else ok (done place)
  else ok (done place)

/-- [graupel_keygen::place_of]: loop 0:
    Source: 'graupel/keygen/src/lib.rs' -/
@[rust_loop]
def place_of_loop
  (keys : Slice (alloc.vec.Vec Std.U8)) (key : Slice Std.U8)
  (place : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun place1 => place_of_loop.body keys key place1)
    place

/-- [graupel_keygen::place_of]:
    Source: 'graupel/keygen/src/lib.rs' -/
@[reducible]
def place_of
  (keys : Slice (alloc.vec.Vec Std.U8)) (key : Slice Std.U8) :
  Result Std.Usize
  := do
  place_of_loop keys key 0#usize

/-- [graupel_keygen::valid]: loop body 0:
    Source: 'graupel/keygen/src/lib.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.valid_loop.body
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (valid1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done valid1)
  | some k =>
    if valid1
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) keys k
      let s := alloc.vec.Vec.deref v
      let b ← ext.valid_key s
      if b
      then
        let s1 := alloc.vec.Vec.deref keys
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) keys k
        let s2 := alloc.vec.Vec.deref v1
        let i ← place_of s1 s2
        ok (cont (iter1, i = k))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [graupel_keygen::valid]: loop 0:
    Source: 'graupel/keygen/src/lib.rs' -/
@[rust_loop]
def valid_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (valid1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, valid2) => valid_loop.body keys iter1 valid2)
    (iter, valid1)

/-- [graupel_keygen::valid]:
    Source: 'graupel/keygen/src/lib.rs' -/
def valid (committee : graupel_reshare.Committee) : Result Bool := do
  let t ← lift (UScalar.cast .Usize committee.threshold)
  let valid1 : Bool ←
    if 2#usize <= t
    then
      let i := alloc.vec.Vec.len committee.keys
      if t <= i
      then
        let i1 := alloc.vec.Vec.len committee.keys
        ok (i1 <= graupel.MAX_PARTIES)
      else ok false
    else ok false
  let i := alloc.vec.Vec.len committee.keys
  valid_loop { start := 0#usize, «end» := i } committee.keys valid1

/-- [graupel_keygen::reference_string]:
    Source: 'graupel/keygen/src/lib.rs' -/
def reference_string
  (committee : graupel_reshare.Committee) : Result moulin_mpc.crs.Crs := do
  let crs ← moulin_mpc.crs.Crs.new
  let t ← early.task_of committee
  let s := alloc.vec.Vec.deref t.signers
  let p ← layout.placement
  let l ← placement.Placement.impl.layout p
  moulin_mpc.crs.Crs.expand_for crs none s l

end graupel_keygen
