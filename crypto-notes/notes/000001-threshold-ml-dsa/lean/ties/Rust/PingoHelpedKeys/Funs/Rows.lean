-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedKeys.Types
import Rust.Pingo.Models
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : pingo.Keys]

/-- [glaze_helped::rows::{impl core::clone::Clone for glaze_helped::rows::Row}::clone]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.Insts.CoreCloneClone.clone
  (self : rows.Row) : Result rows.Row := do
  ok self

/-- [glaze_helped::rows::{impl core::clone::Clone for glaze_helped::rows::Plan}::clone]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.Insts.CoreCloneClone.clone
  (self : rows.Plan) : Result rows.Plan := do
  let r ← rows.Row.Insts.CoreCloneClone.clone self.row
  let i ← lift (core.clone.impls.CloneUsize.clone self.approvers)
  let b ← lift (core.clone.impls.CloneBool.clone self.closed)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.lists
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.receivers)
  let i2 ← lift (core.clone.impls.CloneU8.clone self.forms)
  ok
    {
      row := r,
      approvers := i,
      closed := b,
      lists := v,
      receivers := i1,
      forms := i2
    }

/-- [glaze_helped::rows::CELL_BITS]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.rows.CELL_BITS : Std.U32 := 10#u32

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::shaping]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.shaping (self : rows.Row) : Result pingo.params.Derived := do
  let out ← pingo.params.derive self.base
  if self.cell != rows.CELL_BITS
  then
    let i ← 1#i64 <<< 26#i32
    let i1 ← i + 11#i64
    let i2 ← i1 / 12#i64
    let i3 ← 2#u32 * self.cell
    let i4 ← 46#u32 - i3
    let i5 ← 1#i64 <<< i4
    let i6 ← i5 + 11#i64
    let i7 ← i6 / 12#i64
    let more ← i2 - i7
    let i8 ← self.base.dev2 * self.base.dev2
    let i9 ← lift (UScalar.hcast .I64 self.base.active)
    let i10 ← i8 / i9
    let second ← i10 + more
    let i11 ← self.base.active <<< 28#i32
    let i12 ← self.base.dev1 <<< 14#i32
    let i13 ← lift (UScalar.hcast .I64 i11)
    let i14 ← second * i13
    let i15 ← i14 - 1#i64
    let i16 ← core.num.I64.isqrt i15
    let i17 ← i16 + 1#i64
    ok
      {
        out
          with
          row := { out.row with active := i11, dev1 := i12, dev2 := i17 }
      }
  else ok out

/-- [glaze_helped::rows::LCM]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.rows.LCM : Array Std.I64 8#usize :=
  Array.make 8#usize [
    1#i64, 1#i64, 2#i64, 6#i64, 12#i64, 60#i64, 60#i64, 420#i64
    ]

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::lcm]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.lcm (self : rows.Row) : Result Std.I64 := do
  match self.kind with
  | rows.Kind.Ramp =>
    let i ← self.base.n + 1#usize
    let i1 ← lift (core.num.Usize.saturating_sub i self.base.active)
    let i2 ←
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 self.base.active
    let s ← lift (Array.to_slice rows.LCM)
    let i3 := Slice.len s
    let i4 ← i3 - 1#usize
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i4
    Array.index_usize rows.LCM i5
  | rows.Kind.Teams => ok 1#i64
  | rows.Kind.Triangle => ok 2#i64

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::scale]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.scale (self : rows.Row) : Result Std.I64 := do
  if self.stock
  then rows.Row.lcm self
  else let i ← rows.Row.lcm self
       i <<< pingo.ramp.GRID

/-- [glaze_helped::rows::tail]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.tail (set : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_sub set 1#u64)
  ok (set &&& i)

/-- [glaze_helped::rows::member]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.member_loop.body
  (iter : core.ops.range.Range Std.Usize) (left : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done left)
  | some _ => let left1 ← rows.tail left
              ok (cont (iter1, left1))

/-- [glaze_helped::rows::member]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.member_loop
  (iter : core.ops.range.Range Std.Usize) (left : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, left1) => rows.member_loop.body iter1 left1)
    (iter, left)

/-- [glaze_helped::rows::member]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.member (set : Std.U64) (rank : Std.Usize) : Result Std.Usize := do
  let left ← rows.member_loop { start := 0#usize, «end» := rank } set
  let i ← core.num.U64.trailing_zeros left
  ok (UScalar.cast .Usize i)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::widest]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.widest_loop.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let i1 ← rows.size i
    let out1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize out i1
    ok (cont (iter1, out1))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::widest]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.widest_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => rows.Plan.widest_loop.body v iter1 out1)
    (iter, out)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::widest]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.widest (self : rows.Plan) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.lists
  let out ←
    rows.Plan.widest_loop { start := 0#usize, «end» := i } self.lists 0#usize
  match self.row.kind with
  | rows.Kind.Ramp =>
    let i1 ← self.row.base.n - self.row.base.active
    i1 + 1#usize
  | rows.Kind.Teams => ok out
  | rows.Kind.Triangle => ok 2#usize

/-- [glaze_helped::rows::least]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.least (set : Std.U64) : Result Std.U64 := do
  let i ← rows.tail set
  ok (set ^^^ i)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::holders]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.holders
  (self : rows.Plan) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) pingo.Abort)
  := do
  let b ← rows.Kind.Insts.CoreCmpPartialEqKind.eq self.row.kind rows.Kind.Ramp
  if b
  then let i ← rows.Plan.widest self
       pingo.ramp.try_subsets self.row.base.n i
  else
    let sets ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.lists
    let b1 ←
      rows.Kind.Insts.CoreCmpPartialEqKind.eq self.row.kind rows.Kind.Triangle
    if b1
    then
      let i := alloc.vec.Vec.len sets
      let i1 ← i - 1#usize
      let three ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
          sets i1
      let i2 := alloc.vec.Vec.len sets
      let i3 ← i2 - 1#usize
      let sets1 ← alloc.vec.Vec.truncate Global sets i3
      let i4 ← rows.tail three
      let i5 ← rows.tail i4
      let i6 ← lift (three ^^^ i5)
      let sets2 ← alloc.vec.Vec.push sets1 i6
      let i7 ← rows.tail three
      let i8 ← rows.least i7
      let i9 ← lift (three ^^^ i8)
      let sets3 ← alloc.vec.Vec.push sets2 i9
      let i10 ← rows.tail three
      let sets4 ← alloc.vec.Vec.push sets3 i10
      ok (core.result.Result.Ok sets4)
    else ok (core.result.Result.Ok sets)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::pieces]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.pieces_loop.body
  (self : rows.Plan) (sets : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.U64 × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × Std.Usize))) (alloc.vec.Vec (Std.U64 × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let b ←
      rows.Kind.Insts.CoreCmpPartialEqKind.eq self.row.kind rows.Kind.Ramp
    let rank ← if b
               then do
                    let i ← rows.Plan.widest self
                    m % i
               else ok 0#usize
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) sets
        m
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) sets
        m
    let i2 ← rows.member i1 rank
    let out1 ← alloc.vec.Vec.push out (i, i2)
    ok (cont (iter1, out1))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::pieces]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.pieces_loop
  (iter : core.ops.range.Range Std.Usize) (self : rows.Plan)
  (sets : alloc.vec.Vec Std.U64) (out : alloc.vec.Vec (Std.U64 × Std.Usize)) :
  Result (alloc.vec.Vec (Std.U64 × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => rows.Plan.pieces_loop.body self sets iter1 out1)
    (iter, out)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::pieces]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.pieces
  (self : rows.Plan) :
  Result (core.result.Result (alloc.vec.Vec (Std.U64 × Std.Usize)) pingo.Abort)
  := do
  let r ← rows.Plan.holders self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let r1 ← pingo.memory.space (Std.U64 × Std.Usize) i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 := alloc.vec.Vec.len val
      let out ←
        rows.Plan.pieces_loop { start := 0#usize, «end» := i1 } self val val1
      ok (core.result.Result.Ok out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Std.U64 × Std.Usize)) (core.convert.FromSame
        pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (Std.U64 × Std.Usize)) (core.convert.FromSame pingo.Abort)
      residual

/-- [glaze_helped::rows::keyed]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.keyed
  (dealt1 : Bool) (t : Std.Usize) (f : Std.Usize) (a : Std.Usize) :
  Result Std.Usize
  := do
  if dealt1
  then a + 1#usize
  else t - f

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rooted]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.rooted_loop0.body
  (pieces1 : alloc.vec.Vec (Std.U64 × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.Usize)) pieces1 m
    let i1 ← rows.size i
    let out1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize out i1
    ok (cont (iter1, out1))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rooted]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.rooted_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize)
  (pieces1 : alloc.vec.Vec (Std.U64 × Std.Usize)) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => rows.Plan.rooted_loop0.body pieces1 iter1 out1)
    (iter, out)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rooted]: loop body 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.rooted_loop1.body
  (a : Array rows.Estimate 3#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let e ← Array.index_usize a s
    let out1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize out e.size
    ok (cont (iter1, out1))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rooted]: loop 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.rooted_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array rows.Estimate 3#usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => rows.Plan.rooted_loop1.body a iter1 out1)
    (iter, out)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rooted]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.rooted
  (self : rows.Plan) : Result (core.result.Result Std.Usize pingo.Abort) := do
  let signing ←
    rows.keyed self.row.dealt self.row.base.t self.row.base.f self.receivers
  let out ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize signing 2#usize
  let r ← rows.Plan.pieces self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let out1 ← rows.Plan.rooted_loop0 { start := 0#usize, «end» := i } out val
    let out2 ←
      rows.Plan.rooted_loop1 { start := 0#usize, «end» := 3#usize }
        self.row.estimates out1
    ok (core.result.Result.Ok out2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::covered]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.covered
  (self : rows.Plan) (held : Slice Std.U64) :
  Result (core.result.Result Bool pingo.Abort)
  := do
  let r ← rows.Plan.rooted self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← core.slice.Slice.is_empty held
    if b
    then ok (core.result.Result.Ok false)
    else
      let i ← Slice.index_usize held 0#usize
      let i1 ← rows.size i
      if val <= i1
      then
        let i2 ← Slice.index_usize held 0#usize
        let i3 ← rows.size i2
        let i4 ← i3 + self.row.base.f
        ok (core.result.Result.Ok (i4 <= self.row.base.n))
      else ok (core.result.Result.Ok false)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Bool (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::signing]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.signing (self : rows.Plan) : Result Std.Usize := do
  if self.row.dealt
  then self.receivers + 1#usize
  else self.row.base.t - self.row.base.f

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::level]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.level (self : rows.Plan) : Result Std.Usize := do
  let i ← rows.Plan.widest self
  let i1 ← rows.Plan.signing self
  core.cmp.Ord.max.trait_default core.cmp.OrdUsize i i1

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::held]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.held (self : rows.Plan) : Result Std.Usize := do
  let i ← self.row.base.n - 1#usize
  let i1 ← rows.Plan.level self
  let i2 ← i1 - 1#usize
  pingo.params.choose i i2

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::seeded]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.seeded
  (self : rows.Plan) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) pingo.Abort)
  := do
  let i ← rows.Plan.level self
  pingo.ramp.try_subsets self.row.base.n i

/-- [glaze_helped::rows::CLOSED]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.rows.CLOSED : Std.U8 := 128#u8

/-- [glaze_helped::rows::DEALT]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.rows.DEALT : Std.U8 := 2#u8

/-- [glaze_helped::rows::SEEDS]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.rows.SEEDS : Std.U8 := 1#u8

/-- [glaze_helped::rows::AHEAD]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.rows.AHEAD : Std.U8 := 5#u8

/-- [glaze_helped::rows::ONLINE]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.rows.ONLINE : Std.U8 := 4#u8

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::version]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.version (self : rows.Plan) : Result (Std.U8 × Std.U8) := do
  if self.forms != 0#u8
  then ok (rows.AHEAD, self.forms)
  else
    if self.row.dealt
    then ok (rows.ONLINE, rows.DEALT)
    else
      if self.closed
      then let i ← lift (rows.SEEDS ||| rows.CLOSED)
           ok (rows.ONLINE, i)
      else ok (rows.ONLINE, rows.SEEDS)

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::numbers]: loop body 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Row.numbers_loop0_loop0.body
  (a : Array Std.I64 7#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a1 =>
    let i ← Array.index_usize a a1
    let i1 ← lift (IScalar.hcast .U64 i)
    let a2 ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::numbers]: loop 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Row.numbers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (a : Array Std.I64 7#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => rows.Row.numbers_loop0_loop0.body a iter1 out1)
    (iter, out)

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::numbers]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Row.numbers_loop0.body
  (a : Array rows.Estimate 3#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let e ← Array.index_usize a s
    let i ← lift (UScalar.cast .U64 e.size)
    let a1 ← lift (core.num.U64.to_le_bytes i)
    let s1 ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    let i1 ← Array.index_usize e.noise 0#usize
    let a2 ← lift (core.num.U64.to_le_bytes i1)
    let s2 ← lift (Array.to_slice a2)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
    let i2 ← Array.index_usize e.noise 1#usize
    let a3 ← lift (core.num.U64.to_le_bytes i2)
    let s3 ← lift (Array.to_slice a3)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3
    let out4 ←
      rows.Row.numbers_loop0_loop0 { start := 0#usize, «end» := 7#usize } out3
        e.beta
    ok (cont (iter1, out4))

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::numbers]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Row.numbers_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array rows.Estimate 3#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => rows.Row.numbers_loop0.body a iter1 out1)
    (iter, out)

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::numbers]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.numbers
  (self : rows.Row) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← Array.index_usize self.piece 0#usize
  let a ← lift (core.num.U64.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i1 ← Array.index_usize self.piece 1#usize
  let a1 ← lift (core.num.U64.to_le_bytes i1)
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let a2 := Array.repeat 16#usize 0#u8
  let s2 ← lift (Array.to_slice a2)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  rows.Row.numbers_loop0 { start := 0#usize, «end» := 3#usize } self.estimates
    out3

/-- [glaze_helped::rows::FIXED]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.rows.FIXED : Result Std.Usize := do
  let i ← 10#usize + 72#usize
  let i1 ← 8#usize * 34#usize
  i + i1

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::bytes]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.bytes_loop.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let a ← lift (core.num.U64.to_le_bytes i)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::bytes]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.bytes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => rows.Plan.bytes_loop.body v iter1 out1)
    (iter, out)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::bytes]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.bytes (self : rows.Plan) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.lists
  let i1 ← 8#usize * i
  let i2 ← rows.FIXED
  let i3 ← i2 + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let (version, form) ← rows.Plan.version self
  let i4 := read_discriminant self.row.kind
  let i5 ← lift (IScalar.hcast .U8 i4)
  let i6 ← lift (UScalar.cast_fromBool .U8 self.row.stock)
  let s ← lift (Array.to_slice (Array.make 4#usize [ version, form, i5, i6 ]))
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i7 ← lift (UScalar.cast .U16 self.approvers)
  let a ← lift (core.num.U16.to_le_bytes i7)
  let s1 ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let i8 ← lift (UScalar.cast .U16 self.receivers)
  let a1 ← lift (core.num.U16.to_le_bytes i8)
  let s2 ← lift (Array.to_slice a1)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let i9 ← lift (UScalar.cast .U16 self.row.cell)
  let a2 ← lift (core.num.U16.to_le_bytes i9)
  let s3 ← lift (Array.to_slice a2)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3
  let a3 ← pingo.params.Row.bytes self.row.base
  let s4 ← lift (Array.to_slice a3)
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s4
  let out6 ← rows.Row.numbers self.row out5
  let i10 := alloc.vec.Vec.len self.lists
  rows.Plan.bytes_loop { start := 0#usize, «end» := i10 } self.lists out6

/-- [glaze_helped::rows::{glaze_helped::rows::Row}::lists]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.lists (self : rows.Row) : Result Std.Usize := do
  match self.kind with
  | rows.Kind.Ramp => ok 0#usize
  | rows.Kind.Teams => ok self.base.active
  | rows.Kind.Triangle => ok self.base.f

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::parted]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.parted_loop.body
  (r : rows.Row) (v : alloc.vec.Vec Std.U64) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (seen : Std.U64) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Bool)
    (rows.Row × Std.U64 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, seen, fine))
  | some m =>
    let list ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let b : Bool ←
      if list != 0#u64
      then do
           let i ← lift (list &&& seen)
           ok (i = 0#u64)
      else ok false
    let b1 ←
      core.cmp.PartialEq.ne.trait_default rows.Kind.Insts.CoreCmpPartialEqKind
        r.kind rows.Kind.Triangle
    let b2 : Bool ←
      if b1
      then ok true
      else
        do
        let i ← rows.size list
        let i1 ← m + 1#usize
        let i2 ← if i1 = count
                 then ok 3#usize
                 else ok 2#usize
        ok (i = i2)
    let seen1 ← lift (seen ||| list)
    ok (cont (iter1, seen1, (fine && b) && b2))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::parted]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.parted_loop
  (iter : core.ops.range.Range Std.Usize) (r : rows.Row)
  (v : alloc.vec.Vec Std.U64) (count : Std.Usize) (seen : Std.U64)
  (fine : Bool) :
  Result (rows.Row × Std.U64 × Bool)
  := do
  loop
    (fun (iter1, seen1, fine1) => rows.Plan.parted_loop.body r v count iter1
      seen1 fine1)
    (iter, seen, fine)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::parted]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.parted (self : rows.Plan) : Result Bool := do
  let count := alloc.vec.Vec.len self.lists
  let i ← rows.Row.lists self.row
  let (r, seen, fine) ←
    rows.Plan.parted_loop { start := 0#usize, «end» := count } self.row
      self.lists count 0#u64 (count = i)
  if fine
  then
    if count = 0#usize
    then ok true
    else let i1 ← rows.Plan.all { self with row := r }
         ok (seen = i1)
  else ok false

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::bare]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.bare
  (row : rows.Row) (approvers : Std.Usize) (lists : Slice Std.U64) :
  Result rows.Plan
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 lists
  ok
    {
      row,
      approvers,
      closed := false,
      lists := v,
      receivers := 0#usize,
      forms := 0#u8
    }

/-- [glaze_helped::rows::row]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.row
  (kind : rows.Kind) (stock : Bool) (x : Array Std.I64 9#usize)
  (piece : Array Std.U64 2#usize) (estimates : Array rows.Estimate 3#usize) :
  Result rows.Row
  := do
  let i ← Array.index_usize x 0#usize
  let i1 ← lift (IScalar.hcast .Usize i)
  let i2 ← Array.index_usize x 1#usize
  let i3 ← lift (IScalar.hcast .Usize i2)
  let i4 ← Array.index_usize x 2#usize
  let i5 ← lift (IScalar.hcast .Usize i4)
  let i6 ← Array.index_usize x 3#usize
  let i7 ← lift (IScalar.hcast .Usize i6)
  let i8 ← Array.index_usize x 4#usize
  let i9 ← Array.index_usize x 5#usize
  let i10 ← Array.index_usize x 6#usize
  let i11 ← Array.index_usize x 7#usize
  let i12 ← Array.index_usize x 8#usize
  let i13 ← lift (IScalar.hcast .Usize i12)
  ok
    {
      base :=
        {
          t := i1,
          n := i3,
          f := i5,
          active := i7,
          dev1 := i8,
          dev2 := i9,
          b := i10,
          level := i11,
          chain := i13
        },
      kind,
      stock,
      piece,
      estimates,
      cell := rows.CELL_BITS,
      dealt := false
    }

/-- [glaze_helped::rows::estimate]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.estimate
  (size : Std.Usize) (noise : Array Std.U64 2#usize)
  (beta : Array Std.I64 7#usize) :
  Result rows.Estimate
  := do
  ok { size, noise, beta }

/-- [glaze_helped::rows::NONE]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.rows.NONE : rows.Estimate :=
  let a := Array.repeat 2#usize 0#u64
  let a1 := Array.repeat 7#usize 0#i64
  { size := 0#usize, noise := a, beta := a1 }

/-- [glaze_helped::rows::{impl core::clone::Clone for glaze_helped::rows::Estimate}::clone]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Estimate.Insts.CoreCloneClone.clone
  (self : rows.Estimate) : Result rows.Estimate := do
  ok self

/-- Trait implementation: [glaze_helped::rows::{impl core::clone::Clone for glaze_helped::rows::Estimate}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Estimate.Insts.CoreCloneClone : core.clone.Clone rows.Estimate := {
  clone := rows.Estimate.Insts.CoreCloneClone.clone
}

/-- [glaze_helped::rows::LATER]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.rows.LATER : Result (Array rows.Row 5#usize) := do
  let e ←
    rows.estimate 2#usize (Array.make 2#usize [ 1739461755#u64, 73001862#u64 ])
      (Array.make 7#usize [
        75852#i64, 25292#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let e1 ←
    rows.estimate 4#usize (Array.make 2#usize [ 2242274919#u64, 94103962#u64 ])
      (Array.make 7#usize [
        42491#i64, 3363#i64, 3084#i64, 3735#i64, 0#i64, 0#i64, 0#i64
        ])
  let r ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        11#i64, 11#i64, 5#i64, 6#i64, 122500#i64, 21750#i64, 1024#i64, 238#i64,
        16#i64
        ]) (Array.make 2#usize [ 324735767#u64, 13628535#u64 ])
      (Array.make 3#usize [ e, e1, rows.NONE ])
  let e2 ←
    rows.estimate 3#usize
      (Array.make 2#usize [ 7892807713#u64, 331245945#u64 ])
      (Array.make 7#usize [
        17257#i64, 4530#i64, 3713#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let e3 ←
    rows.estimate 7#usize
      (Array.make 2#usize [ 5897862513#u64, 247521936#u64 ])
      (Array.make 7#usize [
        15443#i64, 970#i64, 337#i64, 254#i64, 802#i64, 0#i64, 0#i64
        ])
  let r1 ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        9#i64, 13#i64, 4#i64, 5#i64, 120000#i64, 21500#i64, 966#i64, 205#i64,
        15#i64
        ]) (Array.make 2#usize [ 608811615#u64, 25550652#u64 ])
      (Array.make 3#usize [ e2, e3, rows.NONE ])
  let e4 ←
    rows.estimate 2#usize
      (Array.make 2#usize [ 3418042349#u64, 143448658#u64 ])
      (Array.make 7#usize [
        42580#i64, 14738#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let e5 ←
    rows.estimate 3#usize
      (Array.make 2#usize [ 8023267345#u64, 336721085#u64 ])
      (Array.make 7#usize [
        14774#i64, 2805#i64, 2913#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let e6 ←
    rows.estimate 5#usize
      (Array.make 2#usize [ 3967059965#u64, 166489870#u64 ])
      (Array.make 7#usize [
        24121#i64, 1038#i64, 644#i64, 757#i64, 1256#i64, 0#i64, 0#i64
        ])
  let r2 ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        13#i64, 13#i64, 6#i64, 7#i64, 123500#i64, 22350#i64, 1120#i64, 281#i64,
        17#i64
        ]) (Array.make 2#usize [ 385290779#u64, 16169913#u64 ])
      (Array.make 3#usize [ e4, e5, e6 ])
  let a := Array.repeat 3#usize rows.NONE
  let r3 ←
    rows.row rows.Kind.Triangle false
      (Array.make 9#usize [
        17#i64, 17#i64, 8#i64, 9#i64, 122500#i64, 22250#i64, 973#i64, 278#i64,
        17#i64
        ]) (Array.make 2#usize [ 54358180#u64, 2281309#u64 ]) a
  let a1 := Array.repeat 2#usize 0#u64
  let a2 := Array.repeat 3#usize rows.NONE
  let r4 ←
    rows.row rows.Kind.Triangle true
      (Array.make 9#usize [
        17#i64, 17#i64, 8#i64, 9#i64, 115000#i64, 24250#i64, 1294#i64, 368#i64,
        19#i64
        ]) a1 a2
  ok (Array.make 5#usize [ r, r1, r2, r3, r4 ])

/-- [glaze_helped::rows::ROWS]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.rows.ROWS : Result (Array rows.Row 20#usize) := do
  let e ←
    rows.estimate 2#usize (Array.make 2#usize [ 224716716#u64, 9430928#u64 ])
      (Array.make 7#usize [
        356553#i64, 133444#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let r ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        5#i64, 5#i64, 2#i64, 3#i64, 115000#i64, 20250#i64, 658#i64, 107#i64,
        12#i64
        ]) (Array.make 2#usize [ 198298641#u64, 8322213#u64 ])
      (Array.make 3#usize [ e, rows.NONE, rows.NONE ])
  let a := Array.repeat 3#usize rows.NONE
  let r1 ←
    rows.row rows.Kind.Triangle false
      (Array.make 9#usize [
        5#i64, 5#i64, 2#i64, 3#i64, 115000#i64, 20000#i64, 597#i64, 97#i64,
        12#i64
        ]) (Array.make 2#usize [ 54358180#u64, 2281309#u64 ]) a
  let a1 := Array.repeat 2#usize 0#u64
  let a2 := Array.repeat 3#usize rows.NONE
  let r2 ←
    rows.row rows.Kind.Triangle true
      (Array.make 9#usize [
        5#i64, 5#i64, 2#i64, 3#i64, 100000#i64, 21250#i64, 822#i64, 134#i64,
        13#i64
        ]) a1 a2
  let e1 ←
    rows.estimate 2#usize (Array.make 2#usize [ 464599364#u64, 19498341#u64 ])
      (Array.make 7#usize [
        217641#i64, 64269#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let r3 ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        7#i64, 7#i64, 3#i64, 4#i64, 117500#i64, 20500#i64, 803#i64, 152#i64,
        13#i64
        ]) (Array.make 2#usize [ 182480410#u64, 7658352#u64 ])
      (Array.make 3#usize [ e1, rows.NONE, rows.NONE ])
  let a3 := Array.repeat 3#usize rows.NONE
  let r4 ←
    rows.row rows.Kind.Triangle false
      (Array.make 9#usize [
        7#i64, 7#i64, 3#i64, 4#i64, 115000#i64, 20500#i64, 682#i64, 129#i64,
        13#i64
        ]) (Array.make 2#usize [ 54358180#u64, 2281309#u64 ]) a3
  let a4 := Array.repeat 2#usize 0#u64
  let a5 := Array.repeat 3#usize rows.NONE
  let r5 ←
    rows.row rows.Kind.Triangle true
      (Array.make 9#usize [
        7#i64, 7#i64, 3#i64, 4#i64, 105000#i64, 21750#i64, 935#i64, 177#i64,
        14#i64
        ]) a4 a5
  let e2 ←
    rows.estimate 2#usize (Array.make 2#usize [ 1484521892#u64, 62302526#u64 ])
      (Array.make 7#usize [
        77583#i64, 28739#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let e3 ←
    rows.estimate 3#usize (Array.make 2#usize [ 1301878408#u64, 54637331#u64 ])
      (Array.make 7#usize [
        72595#i64, 11905#i64, 16898#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let r6 ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        9#i64, 9#i64, 4#i64, 5#i64, 120000#i64, 21500#i64, 908#i64, 192#i64,
        15#i64
        ]) (Array.make 2#usize [ 251569657#u64, 10557895#u64 ])
      (Array.make 3#usize [ e2, e3, rows.NONE ])
  let e4 ←
    rows.estimate 2#usize (Array.make 2#usize [ 66153905#u64, 2776353#u64 ])
      (Array.make 7#usize [
        297691#i64, 145132#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let r7 ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        9#i64, 9#i64, 4#i64, 7#i64, 115000#i64, 20500#i64, 564#i64, 141#i64,
        13#i64
        ]) (Array.make 2#usize [ 20906156#u64, 877392#u64 ])
      (Array.make 3#usize [ e4, rows.NONE, rows.NONE ])
  let a6 := Array.repeat 3#usize rows.NONE
  let r8 ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        9#i64, 9#i64, 4#i64, 9#i64, 115000#i64, 20500#i64, 425#i64, 120#i64,
        13#i64
        ]) (Array.make 2#usize [ 10871636#u64, 456262#u64 ]) a6
  let a7 := Array.repeat 3#usize rows.NONE
  let r9 ←
    rows.row rows.Kind.Triangle false
      (Array.make 9#usize [
        9#i64, 9#i64, 4#i64, 5#i64, 117500#i64, 20750#i64, 756#i64, 160#i64,
        14#i64
        ]) (Array.make 2#usize [ 54358180#u64, 2281309#u64 ]) a7
  let a8 := Array.repeat 2#usize 0#u64
  let a9 := Array.repeat 3#usize rows.NONE
  let r10 ←
    rows.row rows.Kind.Triangle true
      (Array.make 9#usize [
        9#i64, 9#i64, 4#i64, 5#i64, 107500#i64, 22250#i64, 1027#i64, 217#i64,
        15#i64
        ]) a8 a9
  let e5 ←
    rows.estimate 2#usize (Array.make 2#usize [ 42437432#u64, 1781018#u64 ])
      (Array.make 7#usize [
        298289#i64, 147796#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64
        ])
  let r11 ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        11#i64, 11#i64, 5#i64, 9#i64, 115000#i64, 20750#i64, 546#i64, 155#i64,
        14#i64
        ]) (Array.make 2#usize [ 11746803#u64, 492991#u64 ])
      (Array.make 3#usize [ e5, rows.NONE, rows.NONE ])
  let a10 := Array.repeat 3#usize rows.NONE
  let r12 ←
    rows.row rows.Kind.Triangle false
      (Array.make 9#usize [
        11#i64, 11#i64, 5#i64, 6#i64, 117500#i64, 21000#i64, 826#i64, 192#i64,
        15#i64
        ]) (Array.make 2#usize [ 54358180#u64, 2281309#u64 ]) a10
  let a11 := Array.repeat 3#usize rows.NONE
  let r13 ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        13#i64, 13#i64, 6#i64, 13#i64, 115000#i64, 20750#i64, 441#i64, 151#i64,
        13#i64
        ]) (Array.make 2#usize [ 7765455#u64, 325902#u64 ]) a11
  let a12 := Array.repeat 3#usize rows.NONE
  let r14 ←
    rows.row rows.Kind.Triangle false
      (Array.make 9#usize [
        13#i64, 13#i64, 6#i64, 7#i64, 120000#i64, 21750#i64, 868#i64, 218#i64,
        15#i64
        ]) (Array.make 2#usize [ 54358180#u64, 2281309#u64 ]) a12
  let a13 := Array.repeat 2#usize 0#u64
  let a14 := Array.repeat 3#usize rows.NONE
  let r15 ←
    rows.row rows.Kind.Triangle true
      (Array.make 9#usize [
        13#i64, 13#i64, 6#i64, 7#i64, 112500#i64, 23250#i64, 1177#i64, 295#i64,
        17#i64
        ]) a13 a14
  let a15 := Array.repeat 3#usize rows.NONE
  let r16 ←
    rows.row rows.Kind.Ramp false
      (Array.make 9#usize [
        17#i64, 17#i64, 8#i64, 17#i64, 114000#i64, 21250#i64, 451#i64, 177#i64,
        14#i64
        ]) (Array.make 2#usize [ 6039798#u64, 253479#u64 ]) a15
  let a16 := Array.repeat 3#usize rows.NONE
  let r17 ←
    rows.row rows.Kind.Teams false
      (Array.make 9#usize [
        9#i64, 25#i64, 4#i64, 6#i64, 115000#i64, 20350#i64, 539#i64, 125#i64,
        13#i64
        ]) (Array.make 2#usize [ 27179090#u64, 1140655#u64 ]) a16
  let a17 := Array.repeat 3#usize rows.NONE
  let r18 ←
    rows.row rows.Kind.Teams false
      (Array.make 9#usize [
        13#i64, 19#i64, 6#i64, 9#i64, 115000#i64, 20750#i64, 543#i64, 155#i64,
        14#i64
        ]) (Array.make 2#usize [ 18119394#u64, 760437#u64 ]) a17
  let a18 := Array.repeat 3#usize rows.NONE
  let r19 ←
    rows.row rows.Kind.Teams false
      (Array.make 9#usize [
        17#i64, 25#i64, 8#i64, 12#i64, 117500#i64, 21000#i64, 547#i64, 180#i64,
        14#i64
        ]) (Array.make 2#usize [ 13589545#u64, 570328#u64 ]) a18
  ok
    (Array.make 20#usize [
      r, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
      r17, r18, r19
      ])

/-- Trait implementation: [glaze_helped::rows::{impl core::clone::Clone for glaze_helped::rows::Row}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Row.Insts.CoreCloneClone : core.clone.Clone rows.Row := {
  clone := rows.Row.Insts.CoreCloneClone.clone
}

/-- [glaze_helped::rows::ahead]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.ahead_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec rows.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    rows.Row)) (alloc.vec.Vec rows.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← rows.ROWS
    let r ← Array.index_usize a i
    let a1 ← rows.ROWS
    let r1 ← Array.index_usize a1 i
    let i1 ← r1.base.f + 1#usize
    if r.base.active = i1
    then
      let a2 ← rows.ROWS
      let r2 ← Array.index_usize a2 i
      let out1 ← alloc.vec.Vec.push out r2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::rows::ahead]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.ahead_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec rows.Row) :
  Result (alloc.vec.Vec rows.Row)
  := do
  loop
    (fun (iter1, out1) => rows.ahead_loop.body iter1 out1)
    (iter, out)

/-- [glaze_helped::rows::ahead]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.ahead : Result (alloc.vec.Vec rows.Row) := do
  let a ← rows.LATER
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec rows.Row.Insts.CoreCloneClone s
  let a1 ← rows.ROWS
  let s1 ← lift (Array.to_slice a1)
  let i := Slice.len s1
  rows.ahead_loop { start := 0#usize, «end» := i } out

/-- [glaze_helped::rows::{impl core::cmp::PartialEq<glaze_helped::rows::Estimate> for glaze_helped::rows::Estimate}::eq]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Estimate.Insts.CoreCmpPartialEqEstimate.eq
  (self : rows.Estimate) (other : rows.Estimate) : Result Bool := do
  if self.size = other.size
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self.noise
        other.noise
    if b
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 self.beta
        other.beta
    else ok false
  else ok false

/-- Trait implementation: [glaze_helped::rows::{impl core::cmp::PartialEq<glaze_helped::rows::Estimate> for glaze_helped::rows::Estimate}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
impl_def rows.Estimate.Insts.CoreCmpPartialEqEstimate : core.cmp.PartialEq
  rows.Estimate rows.Estimate := {
  eq := rows.Estimate.Insts.CoreCmpPartialEqEstimate.eq
  ne := core.cmp.PartialEq.ne.trait_default
    rows.Estimate.Insts.CoreCmpPartialEqEstimate
}

/-- [glaze_helped::rows::{impl core::cmp::PartialEq<glaze_helped::rows::Row> for glaze_helped::rows::Row}::eq]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.Insts.CoreCmpPartialEqRow.eq
  (self : rows.Row) (other : rows.Row) : Result Bool := do
  if self.stock = other.stock
  then
    if self.cell = other.cell
    then
      if self.dealt = other.dealt
      then
        let b ←
          pingo.params.Row.Insts.CoreCmpPartialEqRow.eq self.base other.base
        if b
        then
          let b1 ← rows.Kind.Insts.CoreCmpPartialEqKind.eq self.kind other.kind
          if b1
          then
            let b2 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
                self.piece other.piece
            if b2
            then
              core.array.equality.PartialEqArray.eq
                rows.Estimate.Insts.CoreCmpPartialEqEstimate self.estimates
                other.estimates
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::ahead]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.ahead_loop.body
  (row : rows.Row) (all : alloc.vec.Vec rows.Row)
  (iter : core.ops.range.Range Std.Usize) (listed : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done listed)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice rows.Row) all
        i
    let b ← rows.Row.Insts.CoreCmpPartialEqRow.eq r row
    ok (cont (iter1, listed || b))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::ahead]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.ahead_loop
  (iter : core.ops.range.Range Std.Usize) (row : rows.Row)
  (all : alloc.vec.Vec rows.Row) (listed : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, listed1) => rows.Plan.ahead_loop.body row all iter1 listed1)
    (iter, listed)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::ahead]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.ahead
  (row : rows.Row) (forms : Std.U8) (lists : Slice Std.U64) :
  Result (core.result.Result rows.Plan pingo.Abort)
  := do
  let plan ← rows.Plan.bare row 0#usize lists
  let all ← rows.ahead
  let i := alloc.vec.Vec.len all
  let listed ←
    rows.Plan.ahead_loop { start := 0#usize, «end» := i } row all false
  if listed
  then
    if 1#u8 <= forms
    then
      if forms <= 3#u8
      then
        let b ← rows.Plan.parted { plan with forms }
        if b
        then ok (core.result.Result.Ok { plan with forms })
        else ok (core.result.Result.Err pingo.Abort.Refused)
      else ok (core.result.Result.Err pingo.Abort.Refused)
    else ok (core.result.Result.Err pingo.Abort.Refused)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::close]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.close
  (self : rows.Plan) : Result (core.result.Result rows.Plan pingo.Abort) := do
  if self.forms = 0#u8
  then
    if self.row.base.t < self.row.base.n
    then
      if self.approvers <= self.row.base.t
      then ok (core.result.Result.Ok { self with closed := true })
      else ok (core.result.Result.Err pingo.Abort.Refused)
    else ok (core.result.Result.Err pingo.Abort.Refused)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::rows::dealt]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.dealt
  (x : Array Std.I64 9#usize) (piece : Array Std.U64 2#usize) (cell : Std.U32)
  :
  Result rows.Row
  := do
  let a := Array.repeat 3#usize rows.NONE
  let out ← rows.row rows.Kind.Ramp false x piece a
  ok { out with cell, dealt := true }

/-- [glaze_helped::rows::ELEVEN]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.rows.ELEVEN : Result rows.Row :=
  rows.dealt
    (Array.make 9#usize [
      25#i64, 25#i64, 12#i64, 25#i64, 120000#i64, 21250#i64, 430#i64, 206#i64,
      15#i64
      ]) (Array.make 2#usize [ 4181399#u64, 175486#u64 ]) 11#u32

/-- [glaze_helped::rows::TEN]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.rows.TEN : Result rows.Row :=
  rows.dealt
    (Array.make 9#usize [
      25#i64, 25#i64, 12#i64, 25#i64, 115000#i64, 22250#i64, 463#i64, 222#i64,
      15#i64
      ]) (Array.make 2#usize [ 4181399#u64, 175486#u64 ]) 10#u32

/-- [glaze_helped::rows::DEALT_ROWS]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.rows.DEALT_ROWS : Result (Array rows.Row 2#usize) := do
  let r ← rows.TEN
  let r1 ← rows.ELEVEN
  ok (Array.make 2#usize [ r, r1 ])

/-- [glaze_helped::rows::find_dealt]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.find_dealt_loop.body
  (n : Std.Usize) (cell : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (found : Option rows.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option rows.Row))
    (Option rows.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let a ← rows.DEALT_ROWS
    let r ← Array.index_usize a i
    if r.base.n = n
    then
      let a1 ← rows.DEALT_ROWS
      let r1 ← Array.index_usize a1 i
      if r1.cell = cell
      then
        let a2 ← rows.DEALT_ROWS
        let r2 ← Array.index_usize a2 i
        ok (cont (iter1, some r2))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [glaze_helped::rows::find_dealt]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.find_dealt_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (cell : Std.U32)
  (found : Option rows.Row) :
  Result (Option rows.Row)
  := do
  loop
    (fun (iter1, found1) => rows.find_dealt_loop.body n cell iter1 found1)
    (iter, found)

/-- [glaze_helped::rows::find_dealt]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.find_dealt
  (n : Std.Usize) (cell : Std.U32) : Result (Option rows.Row) := do
  let a ← rows.DEALT_ROWS
  let s ← lift (Array.to_slice a)
  let i := Slice.len s
  rows.find_dealt_loop { start := 0#usize, «end» := i } n cell none

/-- Trait implementation: [glaze_helped::rows::{impl core::cmp::PartialEq<glaze_helped::rows::Row> for glaze_helped::rows::Row}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
impl_def rows.Row.Insts.CoreCmpPartialEqRow : core.cmp.PartialEq rows.Row
  rows.Row := {
  eq := rows.Row.Insts.CoreCmpPartialEqRow.eq
  ne := core.cmp.PartialEq.ne.trait_default rows.Row.Insts.CoreCmpPartialEqRow
}

/-- [glaze_helped::rows::MOST_RECEIVERS]
    Source: 'glaze/helped/src/rows.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.rows.MOST_RECEIVERS : Std.Usize := 6#usize

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::dealt]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.dealt
  (row : rows.Row) (approvers : Std.Usize) (receivers : Std.Usize) :
  Result (core.result.Result rows.Plan pingo.Abort)
  := do
  let o ← rows.find_dealt row.base.n row.cell
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      rows.Row.Insts.CoreCmpPartialEqRow o (some row)
  let listed : Bool ←
    if b
    then
      if row.base.f < approvers
      then ok (approvers <= row.base.n)
      else ok false
    else ok false
  if listed
  then
    if 1#usize <= receivers
    then
      if receivers <= row.base.f
      then
        if receivers <= rows.MOST_RECEIVERS
        then
          let s ← lift (Array.to_slice (Std.Array.empty Std.U64))
          let plan ← rows.Plan.bare row approvers s
          ok (core.result.Result.Ok { plan with receivers })
        else ok (core.result.Result.Err pingo.Abort.Refused)
      else ok (core.result.Result.Err pingo.Abort.Refused)
    else ok (core.result.Result.Err pingo.Abort.Refused)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::rows::find]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.find_loop.body
  (kind : rows.Kind) (stock : Bool) (n : Std.Usize) (active : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Option rows.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option rows.Row))
    (Option rows.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let a ← rows.ROWS
    let r ← Array.index_usize a i
    let b ← rows.Kind.Insts.CoreCmpPartialEqKind.eq r.kind kind
    if b
    then
      if r.stock = stock
      then
        if r.base.n = n
        then
          if r.base.active = active
          then ok (cont (iter1, some r))
          else ok (cont (iter1, found))
        else ok (cont (iter1, found))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [glaze_helped::rows::find]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.find_loop
  (iter : core.ops.range.Range Std.Usize) (kind : rows.Kind) (stock : Bool)
  (n : Std.Usize) (active : Std.Usize) (found : Option rows.Row) :
  Result (Option rows.Row)
  := do
  loop
    (fun (iter1, found1) => rows.find_loop.body kind stock n active iter1
      found1)
    (iter, found)

/-- [glaze_helped::rows::find]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.find
  (kind : rows.Kind) (stock : Bool) (n : Std.Usize) (active : Std.Usize) :
  Result (Option rows.Row)
  := do
  let a ← rows.ROWS
  let s ← lift (Array.to_slice a)
  let i := Slice.len s
  rows.find_loop { start := 0#usize, «end» := i } kind stock n active none

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::new]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.new
  (row : rows.Row) (approvers : Std.Usize) (lists : Slice Std.U64) :
  Result (core.result.Result rows.Plan pingo.Abort)
  := do
  let plan ← rows.Plan.bare row approvers lists
  let o ← rows.find row.kind row.stock row.base.n row.base.active
  let listed ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      rows.Row.Insts.CoreCmpPartialEqRow o (some row)
  if listed
  then
    if row.base.f < approvers
    then
      if approvers <= row.base.n
      then
        let b ← rows.Plan.parted plan
        if b
        then ok (core.result.Result.Ok plan)
        else ok (core.result.Result.Err pingo.Abort.Refused)
      else ok (core.result.Result.Err pingo.Abort.Refused)
    else ok (core.result.Result.Err pingo.Abort.Refused)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::rows::words]: loop body 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.words_loop0_loop0.body
  (sets : Slice Std.U8) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let i ← 8#usize * m
    let i1 ← i + b
    let i2 ← Slice.index_usize sets i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← 8#usize * b
    let i5 ← i3 <<< i4
    let x1 ← lift (x ||| i5)
    ok (cont (iter1, x1))

/-- [glaze_helped::rows::words]: loop 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.words_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sets : Slice Std.U8) (m : Std.Usize)
  (x : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, x1) => rows.words_loop0_loop0.body sets m iter1 x1)
    (iter, x)

/-- [glaze_helped::rows::words]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.words_loop0.body
  (sets : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lists)
  | some m =>
    let x ←
      rows.words_loop0_loop0 { start := 0#usize, «end» := 8#usize } sets m
        0#u64
    let lists1 ← alloc.vec.Vec.push lists x
    ok (cont (iter1, lists1))

/-- [glaze_helped::rows::words]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.words_loop0
  (iter : core.ops.range.Range Std.Usize) (sets : Slice Std.U8)
  (lists : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, lists1) => rows.words_loop0.body sets iter1 lists1)
    (iter, lists)

/-- [glaze_helped::rows::words]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.words
  (sets : Slice Std.U8) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let lists := alloc.vec.Vec.with_capacity Std.U64 count
  rows.words_loop0 { start := 0#usize, «end» := count } sets lists

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::read]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.read_loop0.body
  (head : Slice Std.U8) (approvers : Std.Usize) (forms : Std.U8)
  (closed : Bool) (all : alloc.vec.Vec rows.Row)
  (iter : core.ops.range.Range Std.Usize) (found : Option rows.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option rows.Row))
    (Option rows.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice rows.Row) all
        i
    let approvers1 ← if forms = 0#u8
                     then ok approvers
                     else ok 0#usize
    let s ← lift (Array.to_slice (Std.Array.empty Std.U64))
    let bare ← rows.Plan.bare r approvers1 s
    let v ← rows.Plan.bytes { bare with closed, forms }
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
        Std.U8) head ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
    if b
    then
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice rows.Row)
          all i
      ok (cont (iter1, some r1))
    else ok (cont (iter1, found))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::read]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.read_loop0
  (iter : core.ops.range.Range Std.Usize) (head : Slice Std.U8)
  (approvers : Std.Usize) (forms : Std.U8) (closed : Bool)
  (all : alloc.vec.Vec rows.Row) (found : Option rows.Row) :
  Result (Option rows.Row)
  := do
  loop
    (fun (iter1, found1) => rows.Plan.read_loop0.body head approvers forms
      closed all iter1 found1)
    (iter, found)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::read]: loop body 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.read_loop1.body
  (head : Slice Std.U8) (approvers : Std.Usize) (receivers : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Option rows.Row) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option rows.Row))
    (Option rows.Row))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i =>
    let _ ← rows.DEALT_ROWS
    let a ← rows.DEALT_ROWS
    let r ← Array.index_usize a i
    let s ← lift (Array.to_slice (Std.Array.empty Std.U64))
    let bare ← rows.Plan.bare r approvers s
    let v ← rows.Plan.bytes { bare with receivers }
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v
        ()
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
        Std.U8) head ()
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
    if b
    then
      let a1 ← rows.DEALT_ROWS
      let r1 ← Array.index_usize a1 i
      ok (cont (iter1, some r1))
    else ok (cont (iter1, found))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::read]: loop 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.read_loop1
  (iter : core.ops.range.Range Std.Usize) (head : Slice Std.U8)
  (approvers : Std.Usize) (found : Option rows.Row) (receivers : Std.Usize) :
  Result (Option rows.Row)
  := do
  loop
    (fun (iter1, found1) => rows.Plan.read_loop1.body head approvers receivers
      iter1 found1)
    (iter, found)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::read]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.read
  (r : pingo.wire.Reader) :
  Result ((core.result.Result rows.Plan pingo.Abort) × pingo.wire.Reader)
  := do
  let i ← rows.FIXED
  let (r1, r2) ← pingo.wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← Slice.index_usize val 4#usize
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← Slice.index_usize val 5#usize
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← i4 <<< 8#i32
    let approvers ← lift (i2 ||| i5)
    let i6 ← Slice.index_usize val 0#usize
    let forms ←
      if i6 = rows.AHEAD
      then Slice.index_usize val 1#usize
      else ok 0#u8
    let closed : Bool ←
      if forms = 0#u8
      then
        do
        let i7 ← Slice.index_usize val 1#usize
        let i8 ← lift (i7 &&& rows.CLOSED)
        ok (i8 != 0#u8)
      else ok false
    let all ←
      if forms = 0#u8
      then
        do
        let a ← rows.ROWS
        let s ← lift (Array.to_slice a)
        alloc.slice.Slice.to_vec rows.Row.Insts.CoreCloneClone s
      else rows.ahead
    let i7 := alloc.vec.Vec.len all
    let found ←
      rows.Plan.read_loop0 { start := 0#usize, «end» := i7 } val approvers
        forms closed all none
    let i8 ← Slice.index_usize val 6#usize
    let i9 ← lift (UScalar.cast .Usize i8)
    let i10 ← Slice.index_usize val 7#usize
    let i11 ← lift (UScalar.cast .Usize i10)
    let a ← rows.DEALT_ROWS
    let i12 ← i11 <<< 8#i32
    let receivers ← lift (i9 ||| i12)
    let s ← lift (Array.to_slice a)
    let i13 := Slice.len s
    let found1 ←
      rows.Plan.read_loop1 { start := 0#usize, «end» := i13 } val approvers
        found receivers
    let r3 ← core.option.Option.ok_or found1 pingo.Abort.Refused
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if val1.dealt
      then let r4 ← rows.Plan.dealt val1 approvers receivers
           ok (r4, r2)
      else
        let i14 ← rows.Row.lists val1
        let i15 ← 8#usize * i14
        let (r4, r5) ← pingo.wire.Reader.take r2 i15
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i16 ← rows.Row.lists val1
          let lists ← rows.words val2 i16
          if forms != 0#u8
          then
            let s1 := alloc.vec.Vec.deref lists
            let r6 ← rows.Plan.ahead val1 forms s1
            ok (r6, r5)
          else
            let s1 := alloc.vec.Vec.deref lists
            let r6 ← rows.Plan.new val1 approvers s1
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              if closed
              then let r7 ← rows.Plan.close val3
                   ok (r7, r5)
              else ok (core.result.Result.Ok val3, r5)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r7 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  rows.Plan (core.convert.FromSame pingo.Abort) residual
              ok (r7, r5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              rows.Plan (core.convert.FromSame pingo.Abort) residual
          ok (r6, r5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          rows.Plan (core.convert.FromSame pingo.Abort) residual
      ok (r4, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        rows.Plan (core.convert.FromSame pingo.Abort) residual
    ok (r3, r2)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rests]: loop body 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.rests_loop0.body
  (me : Std.U64) (all : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all m
    let i1 ← lift (i &&& me)
    if i1 != 0#u64
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) all
          m
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rests]: loop 0:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.rests_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.U64)
  (out : alloc.vec.Vec Std.U64) (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => rows.Plan.rests_loop0.body me all iter1 out1)
    (iter, out)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rests]: loop body 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.rows.Plan.rests_loop1.body
  (v : alloc.vec.Vec Std.U64) (me : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (set : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v m
    let i1 ← lift (i &&& me)
    let me1 ←
      if i1 != 0#u64
      then ok me
      else
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
            m
        rows.least i2
    let set1 ← lift (set ||| me1)
    ok (cont (iter1, set1))

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rests]: loop 1:
    Source: 'glaze/helped/src/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.rows.Plan.rests_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (me : Std.U64) (set : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, set1) => rows.Plan.rests_loop1.body v me iter1 set1)
    (iter, set)

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::rests]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.rests
  (self : rows.Plan) (party : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) pingo.Abort)
  := do
  if party >= self.row.base.n
  then ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U64))
  else
    let me ← 1#u64 <<< party
    let b ←
      rows.Kind.Insts.CoreCmpPartialEqKind.eq self.row.kind rows.Kind.Ramp
    if b
    then
      let r ← pingo.ramp.try_subsets self.row.base.n self.row.base.active
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i := alloc.vec.Vec.len val
        let r1 ← pingo.memory.space Std.U64 i
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i1 := alloc.vec.Vec.len val
          let out ←
            rows.Plan.rests_loop0 { start := 0#usize, «end» := i1 } me val1 val
          ok (core.result.Result.Ok out)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U64) (core.convert.FromSame pingo.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U64) (core.convert.FromSame pingo.Abort) residual
    else
      let count := alloc.vec.Vec.len self.lists
      let set ←
        rows.Plan.rests_loop1 { start := 0#usize, «end» := count } self.lists
          me 0#u64
      let b1 ←
        rows.Kind.Insts.CoreCmpPartialEqKind.eq self.row.kind rows.Kind.Teams
      if b1
      then
        let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) set
        ok (core.result.Result.Ok out)
      else
        let i ← count - 1#usize
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            self.lists i
        let i2 ← lift (~~~ set)
        let others ← lift (i1 &&& i2)
        let i3 ← rows.least others
        let i4 ← lift (set ||| i3)
        let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i4
        let i5 ← count - 1#usize
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            self.lists i5
        let i7 ← lift (i6 &&& me)
        if i7 != 0#u64
        then
          let i8 ← rows.tail others
          let i9 ← lift (set ||| i8)
          let out1 ← alloc.vec.Vec.push out i9
          ok (core.result.Result.Ok out1)
        else ok (core.result.Result.Ok out)

/-- [glaze_helped::rows::{impl core::clone::Clone for glaze_helped::rows::Kind}::clone]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Kind.Insts.CoreCloneClone.clone
  (self : rows.Kind) : Result rows.Kind := do
  ok self

/-- Trait implementation: [glaze_helped::rows::{impl core::clone::Clone for glaze_helped::rows::Kind}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Kind.Insts.CoreCloneClone : core.clone.Clone rows.Kind := {
  clone := rows.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::rows::{impl core::marker::Copy for glaze_helped::rows::Kind}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Kind.Insts.CoreMarkerCopy : core.marker.Copy rows.Kind := {
  cloneInst := rows.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_helped::rows::{impl core::marker::StructuralPartialEq for glaze_helped::rows::Kind}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq rows.Kind := {
}

/-- [glaze_helped::rows::{impl core::cmp::Eq for glaze_helped::rows::Kind}::assert_fields_are_eq]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : rows.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_helped::rows::{impl core::cmp::Eq for glaze_helped::rows::Kind}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Kind.Insts.CoreCmpEq : core.cmp.Eq rows.Kind := {
  partialEqInst := rows.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := rows.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [glaze_helped::rows::{impl core::marker::Copy for glaze_helped::rows::Estimate}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Estimate.Insts.CoreMarkerCopy : core.marker.Copy rows.Estimate := {
  cloneInst := rows.Estimate.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_helped::rows::{impl core::marker::StructuralPartialEq for glaze_helped::rows::Estimate}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Estimate.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq rows.Estimate := {
}

/-- [glaze_helped::rows::{impl core::cmp::Eq for glaze_helped::rows::Estimate}::assert_fields_are_eq]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Estimate.Insts.CoreCmpEq.assert_fields_are_eq
  (self : rows.Estimate) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_helped::rows::{impl core::cmp::Eq for glaze_helped::rows::Estimate}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Estimate.Insts.CoreCmpEq : core.cmp.Eq rows.Estimate := {
  partialEqInst := rows.Estimate.Insts.CoreCmpPartialEqEstimate
  assert_fields_are_eq := rows.Estimate.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [glaze_helped::rows::{impl core::marker::Copy for glaze_helped::rows::Row}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Row.Insts.CoreMarkerCopy : core.marker.Copy rows.Row := {
  cloneInst := rows.Row.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_helped::rows::{impl core::marker::StructuralPartialEq for glaze_helped::rows::Row}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Row.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq rows.Row := {
}

/-- [glaze_helped::rows::{impl core::cmp::Eq for glaze_helped::rows::Row}::assert_fields_are_eq]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Row.Insts.CoreCmpEq.assert_fields_are_eq
  (self : rows.Row) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_helped::rows::{impl core::cmp::Eq for glaze_helped::rows::Row}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Row.Insts.CoreCmpEq : core.cmp.Eq rows.Row := {
  partialEqInst := rows.Row.Insts.CoreCmpPartialEqRow
  assert_fields_are_eq := rows.Row.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [glaze_helped::rows::{impl core::clone::Clone for glaze_helped::rows::Plan}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Plan.Insts.CoreCloneClone : core.clone.Clone rows.Plan := {
  clone := rows.Plan.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::rows::{impl core::marker::StructuralPartialEq for glaze_helped::rows::Plan}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Plan.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq rows.Plan := {
}

/-- [glaze_helped::rows::{impl core::cmp::PartialEq<glaze_helped::rows::Plan> for glaze_helped::rows::Plan}::eq]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.Insts.CoreCmpPartialEqPlan.eq
  (self : rows.Plan) (other : rows.Plan) : Result Bool := do
  if self.closed = other.closed
  then
    if self.forms = other.forms
    then
      let b ← rows.Row.Insts.CoreCmpPartialEqRow.eq self.row other.row
      if b
      then
        if self.approvers = other.approvers
        then
          let b1 ←
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64
              self.lists other.lists
          if b1
          then ok (self.receivers = other.receivers)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [glaze_helped::rows::{impl core::cmp::PartialEq<glaze_helped::rows::Plan> for glaze_helped::rows::Plan}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
impl_def rows.Plan.Insts.CoreCmpPartialEqPlan : core.cmp.PartialEq rows.Plan
  rows.Plan := {
  eq := rows.Plan.Insts.CoreCmpPartialEqPlan.eq
  ne := core.cmp.PartialEq.ne.trait_default
    rows.Plan.Insts.CoreCmpPartialEqPlan
}

/-- [glaze_helped::rows::{impl core::cmp::Eq for glaze_helped::rows::Plan}::assert_fields_are_eq]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.Insts.CoreCmpEq.assert_fields_are_eq
  (self : rows.Plan) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_helped::rows::{impl core::cmp::Eq for glaze_helped::rows::Plan}]
    Source: 'glaze/helped/src/rows.rs' -/
@[reducible]
def _root_.glaze_helped.rows.Plan.Insts.CoreCmpEq : core.cmp.Eq rows.Plan := {
  partialEqInst := rows.Plan.Insts.CoreCmpPartialEqPlan
  assert_fields_are_eq := rows.Plan.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::receivers]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.impl.receivers (self : rows.Plan) : Result Std.Usize := do
  ok self.receivers

/-- [glaze_helped::rows::{glaze_helped::rows::Plan}::approvers]:
    Source: 'glaze/helped/src/rows.rs' -/
def _root_.glaze_helped.rows.Plan.impl.approvers (self : rows.Plan) : Result Std.Usize := do
  ok self.approvers

end glaze_helped
