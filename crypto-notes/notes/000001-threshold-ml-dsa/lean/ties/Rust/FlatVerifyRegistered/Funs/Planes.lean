-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::planes::LOG_WORDS]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.planes.LOG_WORDS : Std.Usize := 10#usize

/-- [aggregate_flat_verify_registered::planes::RANGE_PLANES]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.planes.RANGE_PLANES : Std.Usize := 20#usize

/-- [aggregate_flat_verify_registered::planes::PLANES]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.planes.PLANES : Std.Usize := 256#usize

/-- [aggregate_flat_verify_registered::planes::Z_OFFSET]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.planes.Z_OFFSET : Std.U32 := 524091#u32

/-- [aggregate_flat_verify_registered::planes::U_OFFSET]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.planes.U_OFFSET : Std.U32 := 523777#u32

/-- [aggregate_flat_verify_registered::planes::range_weight::TOP]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.planes.range_weight.TOP : Result Std.Usize := planes.RANGE_PLANES - 1#usize

/-- [aggregate_flat_verify_registered::planes::range_weight]:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
def _root_.aggregate_flat_verify_registered.planes.range_weight
  (offset : Std.U32) (e1 : Std.Usize) : Result Std.U32 := do
  let i ← planes.range_weight.TOP
  if e1 < i
  then 1#u32 <<< e1
  else
    let i1 ← 2#u32 * offset
    let i2 ← i1 + 1#u32
    let i3 ← planes.range_weight.TOP
    let i4 ← 1#u32 <<< i3
    i2 - i4

/-- [aggregate_flat_verify_registered::planes::DIGITS]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.planes.DIGITS : Std.Usize := 16#usize

/-- [aggregate_flat_verify_registered::planes::DIGEST_PLACES]
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.planes.DIGEST_PLACES : Std.Usize := 108#usize

/-- [aggregate_flat_verify_registered::planes::low_weight]:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
def _root_.aggregate_flat_verify_registered.planes.low_weight (e1 : Std.Usize) : Result Std.U32 := do
  if e1 < 16#usize
  then 32#u32 <<< e1
  else
    if e1 < 20#usize
    then let i ← e1 - 16#usize
         2#u32 <<< i
    else
      if e1 = 20#usize
      then ok 1#u32
      else if e1 = 21#usize
           then ok 32#u32
           else 32#u32 <<< 16#i32

/-- [aggregate_flat_verify_registered::planes::whole_part]:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
def _root_.aggregate_flat_verify_registered.planes.whole_part
  (plane : Std.Usize) : Result (Option (Std.Usize × Std.U32)) := do
  if plane < 100#usize
  then
    let i ← plane / planes.RANGE_PLANES
    let i1 ← plane % planes.RANGE_PLANES
    let i2 ← planes.range_weight planes.Z_OFFSET i1
    ok (some (i, i2))
  else
    if plane < 244#usize
    then
      let i ← plane - 100#usize
      let e1 ← i % 24#usize
      if e1 = 22#usize
      then ok none
      else
        let i1 ← plane - 100#usize
        let i2 ← i1 / 24#usize
        let i3 ← 6#usize + i2
        let i4 ← planes.low_weight e1
        ok (some (i3, i4))
    else
      if plane < 250#usize
      then
        let i ← plane - 244#usize
        let i1 ← 6#usize + i
        let i2 ← 32#u32 * 130816#u32
        ok (some (i1, i2))
      else
        if plane = 250#usize
        then ok (some (5#usize, 1#u32))
        else
          if plane = 251#usize
          then let i ← fq.Q - 1#u32
               ok (some (5#usize, i))
          else ok none

/-- [aggregate_flat_verify_registered::planes::half_part]:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
def _root_.aggregate_flat_verify_registered.planes.half_part
  (plane : Std.Usize) : Result (Option (Std.Usize × Std.U32)) := do
  if plane < 220#usize
  then
    let offset ←
      if plane < 100#usize
      then ok planes.Z_OFFSET
      else ok planes.U_OFFSET
    let i ← plane / planes.RANGE_PLANES
    let i1 ← plane % planes.RANGE_PLANES
    let i2 ← planes.range_weight offset i1
    ok (some (i, i2))
  else ok none

/-- [aggregate_flat_verify_registered::planes::part]:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
def _root_.aggregate_flat_verify_registered.planes.part
  (form : pins.Form) (plane : Std.Usize) :
  Result (Option (Std.Usize × Std.U32))
  := do
  match form with
  | pins.Form.Whole => planes.whole_part plane
  | pins.Form.Half => planes.half_part plane

/-- [aggregate_flat_verify_registered::planes::over_f]: loop body 0:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.planes.over_f_loop.body
  (form : pins.Form) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec planes.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    planes.Part)) (alloc.vec.Vec planes.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some plane =>
    let o1 ← planes.part form plane
    match o1 with
    | none => ok (cont (iter1, parts))
    | some p =>
      let (segment, weight) := p
      let parts1 ←
        alloc.vec.Vec.push parts ({ plane, segment, weight } : planes.Part)
      ok (cont (iter1, parts1))

/-- [aggregate_flat_verify_registered::planes::over_f]: loop 0:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.planes.over_f_loop
  (iter : core.ops.range.Range Std.Usize) (form : pins.Form)
  (parts : alloc.vec.Vec planes.Part) :
  Result (alloc.vec.Vec planes.Part)
  := do
  loop
    (fun (iter1, parts1) => planes.over_f_loop.body form iter1 parts1)
    (iter, parts)

/-- [aggregate_flat_verify_registered::planes::over_f]:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.planes.over_f (form : pins.Form) : Result (alloc.vec.Vec planes.Part) := do
  planes.over_f_loop { start := 0#usize, «end» := planes.PLANES } form
    (alloc.vec.Vec.new planes.Part)

/-- [aggregate_flat_verify_registered::planes::registered_over_f]: loop body 0:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.planes.registered_over_f_loop.body
  (iter : core.ops.range.Range Std.Usize) (parts : alloc.vec.Vec planes.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    planes.Part)) (alloc.vec.Vec planes.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some d =>
    let i ← 252#usize + d
    let i1 ← 1#u32 <<< d
    let parts1 ←
      alloc.vec.Vec.push parts
        ({ plane := i, segment := 12#usize, weight := i1 } : planes.Part)
    ok (cont (iter1, parts1))

/-- [aggregate_flat_verify_registered::planes::registered_over_f]: loop 0:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.planes.registered_over_f_loop
  (iter : core.ops.range.Range Std.Usize) (parts : alloc.vec.Vec planes.Part) :
  Result (alloc.vec.Vec planes.Part)
  := do
  loop
    (fun (iter1, parts1) => planes.registered_over_f_loop.body iter1 parts1)
    (iter, parts)

/-- [aggregate_flat_verify_registered::planes::registered_over_f]:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
def _root_.aggregate_flat_verify_registered.planes.registered_over_f : Result (alloc.vec.Vec planes.Part) := do
  let parts ← planes.over_f pins.Form.Whole
  planes.registered_over_f_loop { start := 0#usize, «end» := 4#usize } parts

/-- [aggregate_flat_verify_registered::planes::plane_at]:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
def _root_.aggregate_flat_verify_registered.planes.plane_at (place : Std.Usize) : Result Std.Usize := do
  if place < 100#usize
  then ok place
  else
    if place < 106#usize
    then let i ← place - 100#usize
         let i1 ← 24#usize * i
         122#usize + i1
    else 144#usize + place

/-- [aggregate_flat_verify_registered::planes::digits]: loop body 0:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.planes.digits_loop.body
  (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec planes.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    planes.Part)) (alloc.vec.Vec planes.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some t =>
    let i ← planes.plane_at t
    let i1 ← t / bits
    let i2 ← t % bits
    let i3 ← 1#u32 <<< i2
    let parts1 ←
      alloc.vec.Vec.push parts ({ plane := i, segment := i1, weight := i3 } :
        planes.Part)
    ok (cont (iter1, parts1))

/-- [aggregate_flat_verify_registered::planes::digits]: loop 0:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.planes.digits_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize)
  (parts : alloc.vec.Vec planes.Part) :
  Result (alloc.vec.Vec planes.Part)
  := do
  loop
    (fun (iter1, parts1) => planes.digits_loop.body bits iter1 parts1)
    (iter, parts)

/-- [aggregate_flat_verify_registered::planes::digits]:
    Source: 'aggregate/flat-verify/src/planes.rs' -/
def _root_.aggregate_flat_verify_registered.planes.digits
  (form : pins.Form) (bits : Std.Usize) :
  Result (alloc.vec.Vec planes.Part)
  := do
  let places ←
    match form with
    | pins.Form.Whole => ok planes.DIGEST_PLACES
    | pins.Form.Half => ok 100#usize
  planes.digits_loop { start := 0#usize, «end» := places } bits
    (alloc.vec.Vec.new planes.Part)

end aggregate_flat_verify_registered
