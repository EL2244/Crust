-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelped.Types
import Rust.PingoHelped.Ext
import Rust.PingoHelped.Funs.Rows
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::key::{glaze_helped::key::Group}::slot]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Group.slot
  (self : key.Group) (b : Std.Usize) (place : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i ← rows.Plan.turns self.plan
  let turn ← b % i
  if place < self.d.row.t
  then pingo.names.slot self.d.row turn place
  else ok none

/-- [glaze_helped::key::rising]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.rising_loop.body
  (list : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.U64) (Bool
    × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fine, out))
  | some i =>
    let i1 ← Slice.index_usize list i
    let (iter2, b) ←
      if i1 < 64#usize
      then
        do
        let b1 : Bool ←
          if i = 0#usize
          then ok true
          else
            do
            let i2 ← i - 1#usize
            let i3 ← Slice.index_usize list i2
            let i4 ← Slice.index_usize list i
            ok (i3 < i4)
        ok (iter1, b1)
      else ok (iter1, false)
    let i2 ← Slice.index_usize list i
    let i3 ← i2 % 64#usize
    let i4 ← 1#u64 <<< i3
    let out1 ← lift (out ||| i4)
    ok (cont (iter2, fine && b, out1))

/-- [glaze_helped::key::rising]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.rising_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (fine : Bool) (out : Std.U64) :
  Result (Bool × Std.U64)
  := do
  loop
    (fun (iter1, fine1, out1) => key.rising_loop.body list iter1 fine1 out1)
    (iter, fine, out)

/-- [glaze_helped::key::rising]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.rising
  (list : Slice Std.Usize) :
  Result (core.result.Result Std.U64 pingo.Abort)
  := do
  let i := Slice.len list
  let (fine, out) ←
    key.rising_loop { start := 0#usize, «end» := i } list true 0#u64
  if fine
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::key::fits]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.fits (plan : rows.Plan) (named : Std.U64) : Result Bool := do
  let b ← rows.Plan.named plan
  if b
  then rows.Plan.can_be_active plan named
  else ok (named = 0#u64)

/-- [glaze_helped::key::{glaze_helped::key::Group}::places]: loop body 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.key.Group.places_loop.body
  (set : Slice Std.Usize) (named : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← Slice.index_usize set p
    let i1 ← named >>> i
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 0#u64
    then
      let i3 ← Slice.index_usize set p
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::key::{glaze_helped::key::Group}::places]: loop 0:
    Source: 'glaze/helped/src/key.rs' -/
@[rust_loop]
def _root_.glaze_helped.key.Group.places_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (named : Std.U64) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => key.Group.places_loop.body set named iter1 out1)
    (iter, out)

/-- [glaze_helped::key::{glaze_helped::key::Group}::places]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Group.places
  (self : key.Group) (set : Slice Std.Usize) (active : Slice Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) pingo.Abort)
  := do
  let row ← rows.Plan.impl.row self.plan
  let r ← key.rising set
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← key.rising active
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if row.dealt
      then ok (core.result.Result.Err pingo.Abort.Refused)
      else
        let fits ← key.fits self.plan val1
        let i := Slice.len set
        if i != row.base.t
        then ok (core.result.Result.Err pingo.Abort.Refused)
        else
          let i1 ← rows.Plan.all self.plan
          let i2 ← lift (~~~ i1)
          let i3 ← lift (val &&& i2)
          if i3 != 0#u64
          then ok (core.result.Result.Err pingo.Abort.Refused)
          else
            let i4 ← lift (~~~ val)
            let i5 ← lift (val1 &&& i4)
            if i5 != 0#u64
            then ok (core.result.Result.Err pingo.Abort.Refused)
            else
              if fits
              then
                let out ← alloc.slice.Slice.to_vec core.clone.CloneUsize active
                let i6 := Slice.len set
                let out1 ←
                  key.Group.places_loop { start := 0#usize, «end» := i6 } set
                    val1 out
                ok (core.result.Result.Ok out1)
              else ok (core.result.Result.Err pingo.Abort.Refused)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.Usize) (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.Usize) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::key::{glaze_helped::key::Group}::actives]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Group.actives
  (self : key.Group) (b : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← rows.Plan.turns self.plan
  let i1 ← b % i
  pingo.params.Row.actives self.d.row i1

/-- [glaze_helped::key::{glaze_helped::key::Turn}::kappa_half]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Turn.kappa_half
  (self : key.Turn) : Result (Array Std.I64 128#usize) := do
  let out := Array.repeat 128#usize 0#i64
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64)) self.shape.kappa
      { «end» := pingo.params.KAPPA }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI64 s s1
  ok (to_slice_mut_back s2)

/-- [glaze_helped::key::{glaze_helped::key::Key}::party]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Key.party (self : key.Key) : Result Std.Usize := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.order self.place

/-- [glaze_helped::key::{glaze_helped::key::Key}::pair]:
    Source: 'glaze/helped/src/key.rs' -/
def _root_.glaze_helped.key.Key.pair (self : key.Key) (place : Std.Usize) : Result Std.U64 := do
  let i ← key.Key.party self
  let i1 ← 1#u64 <<< i
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.order place
  let i3 ← 1#u64 <<< i2
  ok (i1 ||| i3)

end glaze_helped
