-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Content
import Rust.Rime.Funs.Coordinator
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Steer
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::batch::sized]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.sized_loop.body
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (failed : Std.U16)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done failed)
  | some m =>
    if failed = 0#u16
    then
      let v ← Slice.index_usize values m
      let i := alloc.vec.Vec.len v
      if i != len
      then let failed1 ← Slice.index_usize signers m
           ok (cont (iter1, failed1))
      else ok (cont (iter1, failed))
    else ok (cont (iter1, failed))

/-- [rime::batch::sized]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.sized_loop
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (failed : Std.U16)
  :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => batch.sized_loop.body signers values len iter1
      failed1)
    (iter, failed)

/-- [rime::batch::sized]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.sized
  (signers : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len values
  let i1 := Slice.len signers
  if i != i1
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i2 := Slice.len values
    let failed ←
      batch.sized_loop { start := 0#usize, «end» := i2 } signers values len
        0#u16
    if failed = 0#u16
    then ok (core.result.Result.Ok ())
    else
      let a ← pack.excused (Abort.Party failed) values
      ok (core.result.Result.Err a)

/-- [rime::batch::requests]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.requests_loop.body
  (handles : Slice (alloc.vec.Vec Std.U8)) (body : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← Slice.index_usize handles m
    let s := alloc.vec.Vec.deref v
    let v1 ← pack.join s body
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [rime::batch::requests]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.requests_loop
  (iter : core.ops.range.Range Std.Usize)
  (handles : Slice (alloc.vec.Vec Std.U8)) (body : Slice Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => batch.requests_loop.body handles body iter1 out1)
    (iter, out)

/-- [rime::batch::requests]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.requests
  (handles : Slice (alloc.vec.Vec Std.U8)) (body : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len handles
  batch.requests_loop { start := 0#usize, «end» := i } handles body
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime::batch::{rime::batch::Batch}::begin]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.Batch.begin_loop.body
  (s : Std.U16) (handles : Slice (alloc.vec.Vec Std.U8))
  (salts : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← Slice.index_usize handles m
    let s1 := alloc.vec.Vec.deref v
    let a ← Slice.index_usize salts m
    let s2 ← lift (Array.to_slice a)
    let v1 ← pack.join s1 s2
    let s3 := alloc.vec.Vec.deref v1
    let a1 ← lift (core.num.U16.to_le_bytes s)
    let s4 ← lift (Array.to_slice a1)
    let v2 ← pack.join s3 s4
    let out1 ← alloc.vec.Vec.push out v2
    ok (cont (iter1, out1))

/-- [rime::batch::{rime::batch::Batch}::begin]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.Batch.begin_loop
  (iter : core.ops.range.Range Std.Usize) (s : Std.U16)
  (handles : Slice (alloc.vec.Vec Std.U8))
  (salts : Slice (Array Std.U8 32#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => batch.Batch.begin_loop.body s handles salts iter1
      out1)
    (iter, out)

/-- [rime::batch::{rime::batch::Batch}::begin]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.Batch.begin
  (g : group.Group) (s : Std.U16) (handles : Slice (alloc.vec.Vec Std.U8))
  (salts : Slice (Array Std.U8 32#usize)) :
  Result (core.result.Result (batch.Batch × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let signers ← sets.members s
  let i ← sets.size s
  let inside : Bool ←
    if i = g.row.t
    then
      do
      let i1 ← g.row.n + 1#u16
      let i2 ← sets.place s i1
      let i3 ← lift (core.convert.num.FromUsizeU16.from g.row.t)
      ok (i2 = i3)
    else ok false
  let b ← alloc.vec.Vec.is_empty Global g.row.bases
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    if inside
    then
      let i1 := Slice.len salts
      let i2 := alloc.vec.Vec.len signers
      if i1 != i2
      then ok (core.result.Result.Err Abort.Refused)
      else
        let s1 := alloc.vec.Vec.deref signers
        let r ← batch.sized s1 handles 64#usize
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i3 := alloc.vec.Vec.len signers
          let out ←
            batch.Batch.begin_loop { start := 0#usize, «end» := i3 } s handles
              salts (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          let v ←
            alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec
              core.clone.CloneU8) handles
          ok (core.result.Result.Ok
            ({ gid := g.gid, s, signers, handles := v }, out))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (batch.Batch × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Refused)

/-- [rime::batch::{rime::batch::Batch}::committed]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.Batch.committed_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (listed : alloc.vec.Vec Std.U8)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (next : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (listed, all, next))
  | some m =>
    let v ← Slice.index_usize values m
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 64#usize }
    let listed1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 listed s
    let v1 ← Slice.index_usize values m
    let i ← 64#usize + len
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := 64#usize, «end» := i }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let all1 ← alloc.vec.Vec.push all v2
    let v3 ← Slice.index_usize values m
    let i1 ← 64#usize + len
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v3 { start := i1 }
    let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    let next1 ← alloc.vec.Vec.push next v4
    ok (cont (iter1, listed1, all1, next1))

/-- [rime::batch::{rime::batch::Batch}::committed]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.Batch.committed_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (listed : alloc.vec.Vec Std.U8) (all : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (next : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, listed1, all1, next1) => batch.Batch.committed_loop.body
      values len iter1 listed1 all1 next1)
    (iter, listed, all, next)

/-- [rime::batch::{rime::batch::Batch}::committed]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.Batch.committed
  (self : batch.Batch) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (batch.Listed × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.gid g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let len ← content.total_len g.row
    let s := alloc.vec.Vec.deref self.signers
    let i ← 128#usize + len
    let r ← batch.sized s values i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := Slice.len values
      let (listed, all, next) ←
        batch.Batch.committed_loop { start := 0#usize, «end» := i1 } values len
          (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
      let s1 := alloc.vec.Vec.deref all
      let v ← content.total g.row s1
      let s2 := alloc.vec.Vec.deref v
      let listed1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 listed s2
      ok (core.result.Result.Ok ({ b := self, listed := listed1 }, next))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (batch.Listed × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame Abort) residual

/-- [rime::batch::{rime::batch::Listed}::bind]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.Listed.bind
  (self : batch.Listed) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) := do
  let s := alloc.vec.Vec.deref self.b.handles
  let s1 := alloc.vec.Vec.deref self.listed
  batch.requests s s1

/-- [rime::batch::{rime::batch::Listed}::bound]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.Listed.bound_loop.body
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (sds : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sds)
  | some m =>
    let v ← Slice.index_usize values m
    let s := alloc.vec.Vec.deref v
    let sds1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sds s
    ok (cont (iter1, sds1))

/-- [rime::batch::{rime::batch::Listed}::bound]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.Listed.bound_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (sds : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sds1) => batch.Listed.bound_loop.body values iter1 sds1)
    (iter, sds)

/-- [rime::batch::{rime::batch::Listed}::bound]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.Listed.bound
  (self : batch.Listed) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result batch.Ready Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.b.gid g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let f ← params.Row.form g.row
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        params.Form.Insts.CoreCmpPartialEqForm f params.Form.Stamped
    if b1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let s := alloc.vec.Vec.deref self.b.signers
      let r ← batch.sized s values 48#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i := Slice.len values
        let sds ←
          batch.Listed.bound_loop { start := 0#usize, «end» := i } values
            (alloc.vec.Vec.new Std.U8)
        let s1 := alloc.vec.Vec.deref self.listed
        let s2 := alloc.vec.Vec.deref sds
        let (dg, failed) ← content.opened_batch g self.b.s s1 s2
        if failed = 0#u16
        then ok (core.result.Result.Ok { l := self, sds, dg })
        else ok (core.result.Result.Err (Abort.Party failed))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          batch.Ready (core.convert.FromSame Abort) residual

/-- [rime::batch::signing]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.signing
  (l : batch.Listed) (c : content.Content) (head : alloc.vec.Vec Std.U8)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (batch.Signing × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len ctx
  let i1 ← lift (UScalar.cast .U8 i)
  let head1 ← alloc.vec.Vec.push head i1
  let head2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head1 ctx
  let head3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head2 msg
  let s := alloc.vec.Vec.deref l.b.handles
  let s1 := alloc.vec.Vec.deref head3
  let out ← batch.requests s s1
  let s2 := alloc.vec.Vec.deref c.stamp
  let v ← pack.join s2 ctx
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 msg
  ok ({ l, c, ctx := v, msg := v1 }, out)

/-- [rime::batch::counted_up]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.counted_up
  (salt : Array Std.U8 32#usize) (count : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let last := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut last)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) salt
      { start := 24#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) salt
      { «end» := 24#usize }
  let last1 := to_slice_mut_back s2
  let i ← lift (core.num.U64.from_le_bytes last1)
  let i1 ← lift (core.num.U64.wrapping_add i count)
  let a ← lift (core.num.U64.to_le_bytes i1)
  let s4 ← lift (Array.to_slice a)
  pack.join s3 s4

/-- [rime::batch::search_salt]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.search_salt_loop.body
  (g : group.Group) (dg : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize)
  (mu : Array Std.U8 64#usize) (c : content.Content) (count : Std.U64) :
  Result (ControlFlow (content.Content × Std.U64) ((Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize) ×
    (Array Std.U8 64#usize) × (alloc.vec.Vec (Array Std.I16 256#usize)) ×
    Bool))
  := do
  if c.passes
  then ok (done (c.dg, c.key, c.stamp, c.mu, c.ssid, c.digits, true))
  else
    let i ← 1#u64 <<< 26#i32
    if count < i
    then
      let v ← batch.counted_up salt count
      let s := alloc.vec.Vec.deref v
      let c1 ← content.plain g dg s mu
      let count1 ← count + 1#u64
      ok (cont (c1, count1))
    else ok (done (c.dg, c.key, c.stamp, c.mu, c.ssid, c.digits, false))

/-- [rime::batch::search_salt]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.search_salt_loop
  (g : group.Group) (dg : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize)
  (mu : Array Std.U8 64#usize) (c : content.Content) (count : Std.U64) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 64#usize) × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec (Array Std.I16 256#usize)) × Bool)
  := do
  loop
    (fun (c1, count1) => batch.search_salt_loop.body g dg salt mu c1 count1)
    (c, count)

/-- [rime::batch::search_salt]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.search_salt
  (g : group.Group) (dg : Array Std.U8 64#usize) (salt : Array Std.U8 32#usize)
  (mu : Array Std.U8 64#usize) :
  Result content.Content
  := do
  let s ← lift (Array.to_slice salt)
  let c ← content.plain g dg s mu
  let (a, v, v1, a1, a2, v2, b) ← batch.search_salt_loop g dg salt mu c 1#u64
  ok
    {
      dg := a,
      key := v,
      stamp := v1,
      mu := a1,
      ssid := a2,
      digits := v2,
      passes := b
    }

/-- [rime::batch::{rime::batch::Listed}::sign_plain]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.Listed.sign_plain
  (self : batch.Listed) (g : group.Group) (salt : Array Std.U8 32#usize)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (batch.Signing × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.b.gid g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let f ← params.Row.form g.row
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        params.Form.Insts.CoreCmpPartialEqForm f params.Form.Plain
    if b1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i := Slice.len ctx
      if i > 255#usize
      then ok (core.result.Result.Err Abort.Refused)
      else
        let mu ← group.Group.mu g ctx msg
        let s := alloc.vec.Vec.deref self.listed
        let s1 ← lift (Array.to_slice mu)
        let a ← content.batch_digest g self.b.s s s1
        let c ← batch.search_salt g a salt mu
        if c.passes
        then
          let s2 := alloc.vec.Vec.deref self.listed
          let s3 := alloc.vec.Vec.deref c.key
          let head ← pack.join s2 s3
          let p ← batch.signing self c head ctx msg
          ok (core.result.Result.Ok p)
        else ok (core.result.Result.Err Abort.Nobody)

/-- [rime::batch::search]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.search_loop.body
  (g : group.Group) (dg : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (c : content.Content) (ctr : Std.U16) :
  Result (ControlFlow (content.Content × Std.U16) ((Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize) ×
    (Array Std.U8 64#usize) × (alloc.vec.Vec (Array Std.I16 256#usize)) ×
    Bool))
  := do
  if c.passes
  then ok (done (c.dg, c.key, c.stamp, c.mu, c.ssid, c.digits, true))
  else
    if ctr < core.num.U16.MAX
    then
      let ctr1 ← ctr + 1#u16
      let c1 ← content.stamped g dg ctr1 ctx msg
      ok (cont (c1, ctr1))
    else ok (done (c.dg, c.key, c.stamp, c.mu, c.ssid, c.digits, false))

/-- [rime::batch::search]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.search_loop
  (g : group.Group) (dg : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (c : content.Content) (ctr : Std.U16) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 64#usize) × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec (Array Std.I16 256#usize)) × Bool)
  := do
  loop
    (fun (c1, ctr1) => batch.search_loop.body g dg ctx msg c1 ctr1)
    (c, ctr)

/-- [rime::batch::search]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.search
  (g : group.Group) (dg : Array Std.U8 64#usize) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result content.Content
  := do
  let c ← content.stamped g dg 0#u16 ctx msg
  let (a, v, v1, a1, a2, v2, b) ← batch.search_loop g dg ctx msg c 0#u16
  ok
    {
      dg := a,
      key := v,
      stamp := v1,
      mu := a1,
      ssid := a2,
      digits := v2,
      passes := b
    }

/-- [rime::batch::{rime::batch::Ready}::sign]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.Ready.sign
  (self : batch.Ready) (g : group.Group) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result (core.result.Result (batch.Signing × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) batch.Unsigned)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.l.b.gid
      g.gid
  if b
  then ok (core.result.Result.Err { ready := self, abort := Abort.Refused })
  else
    let i := Slice.len ctx
    let i1 ← content.CONTEXT
    if i > i1
    then ok (core.result.Result.Err { ready := self, abort := Abort.Refused })
    else
      let c ← batch.search g self.dg ctx msg
      if c.passes
      then
        let s := alloc.vec.Vec.deref self.sds
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) c.stamp { start := 64#usize }
        let head ← pack.join s s1
        let p ← batch.signing self.l c head ctx msg
        ok (core.result.Result.Ok p)
      else ok (core.result.Result.Err { ready := self, abort := Abort.Nobody })

/-- [rime::batch::counted]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.counted_loop.body
  (bits : Slice Std.U8) (picks : Slice (Option steer.Pick))
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Bool)
    (Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (count, fine))
  | some k =>
    let i ← Slice.index_usize bits k
    let i1 ← lift (core.convert.num.FromUsizeU8.from i)
    let count1 ← count + i1
    let i2 ← Slice.index_usize bits k
    let b : Bool ←
      if i2 = 0#u8
      then ok true
      else
        do
        let o1 ← Slice.index_usize picks k
        ok (core.option.Option.is_some o1)
    ok (cont (iter1, count1, fine && b))

/-- [rime::batch::counted]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.counted_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U8)
  (picks : Slice (Option steer.Pick)) (count : Std.Usize) (fine : Bool) :
  Result (Std.Usize × Bool)
  := do
  loop
    (fun (iter1, count1, fine1) => batch.counted_loop.body bits picks iter1
      count1 fine1)
    (iter, count, fine)

/-- [rime::batch::counted]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.counted
  (bits : Slice Std.U8) (picks : Slice (Option steer.Pick)) :
  Result (Std.Usize × Bool)
  := do
  let i := Slice.len bits
  batch.counted_loop { start := 0#usize, «end» := i } bits picks 0#usize true

/-- [rime::batch::add_responses]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.add_responses_loop.body
  (l : Std.Usize) (bits : Slice Std.U8) (z : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (every : Slice Std.U8) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    (Array Std.I32 256#usize))) × (Slice Std.U8) × Std.Usize) ((Slice
    (alloc.vec.Vec (Array Std.I32 256#usize))) × (Slice Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, every))
  | some k =>
    let i ← Slice.index_usize bits k
    let (sums1, at1) ←
      if i = 1#u8
      then
        do
        let i1 ← «at» + l
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.I32
            256#usize)) z { start := «at», «end» := i1 }
        let (v, index_mut_back) ← Slice.index_mut_usize sums k
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
        let s2 ← arith.add_mod 1#i32 s s1
        let at2 ← «at» + l
        let v1 := deref_mut_back s2
        let s3 := index_mut_back v1
        ok (s3, at2)
      else ok (sums, «at»)
    let i1 ← Slice.index_usize bits k
    let i2 ← Slice.index_usize every k
    let i3 ← lift (i2 &&& i1)
    let s ← Slice.update every k i3
    ok (cont (iter1, sums1, s, at1))

/-- [rime::batch::add_responses]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.add_responses_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize) (bits : Slice Std.U8)
  (z : Slice (Array Std.I32 256#usize))
  (sums : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (every : Slice Std.U8) («at» : Std.Usize) :
  Result ((Slice (alloc.vec.Vec (Array Std.I32 256#usize))) × (Slice Std.U8))
  := do
  loop
    (fun (iter1, sums1, every1, at1) => batch.add_responses_loop.body l bits z
      iter1 sums1 every1 at1)
    (iter, sums, every, «at»)

/-- [rime::batch::add_responses]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.add_responses
  (l : Std.Usize) (bits : Slice Std.U8) (z : Slice (Array Std.I32 256#usize))
  (sums : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (every : Slice Std.U8) :
  Result ((Slice (alloc.vec.Vec (Array Std.I32 256#usize))) × (Slice Std.U8))
  := do
  let i := Slice.len bits
  batch.add_responses_loop { start := 0#usize, «end» := i } l bits z sums every
    0#usize

/-- [rime::batch::take]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.take
  (g : group.Group) (j : Std.U16) (b : Slice Std.U8)
  (picks : Slice (Option steer.Pick))
  (sums : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (every : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × (Slice (alloc.vec.Vec (Array
    Std.I32 256#usize))) × (Slice Std.U8))
  := do
  let r ← pack.Reader.new (Abort.Party j)
  let i := Slice.len picks
  let (r1, r2) ← pack.Reader.codes r b 1#usize i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let (count, fine) ← batch.counted s picks
    let i1 ← g.row.level.l * count
    let (r3, r4) ← pack.Reader.mod_q r2 b i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r5 ← pack.Reader.done r4 b
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        if fine
        then
          let s1 := alloc.vec.Vec.deref val
          let s2 := alloc.vec.Vec.deref val1
          let (sums1, every1) ←
            batch.add_responses g.row.level.l s1 s2 sums every
          ok (core.result.Result.Ok (), sums1, every1)
        else ok (core.result.Result.Err (Abort.Party j), sums, every)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r6, sums, every)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r5, sums, every)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, sums, every)

/-- [rime::batch::combined]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.combined
  (g : group.Group) (pick : Option steer.Pick)
  (z : Slice (Array Std.I32 256#usize)) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) :
  Result ((Option (alloc.vec.Vec Std.U8)) × (Slice (Array Std.I32 256#usize)))
  := do
  match pick with
  | none => ok (none, z)
  | some p =>
    let v ← steer.offset g.row.level p.shift
    let s := alloc.vec.Vec.deref v
    let z1 ← arith.add_mod 1#i32 s z
    let o ← coordinator.signature g p z1 ctx msg
    ok (o, z1)

/-- [rime::batch::{rime::batch::Signing}::combine]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.Signing.combine_loop.body
  (self : batch.Signing) (g : group.Group) (picks : Slice (Option steer.Pick))
  (every : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (found : Option (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    (Array Std.I32 256#usize))) × (Option (alloc.vec.Vec Std.U8))) ((Option
    (alloc.vec.Vec Std.U8)) × (Slice (alloc.vec.Vec (Array Std.I32
    256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, sums))
  | some k =>
    let b := core.option.Option.is_none found
    if b
    then
      let i ← Slice.index_usize every k
      if i = 1#u8
      then
        let o1 ← Slice.index_usize picks k
        let (v, index_mut_back) ← Slice.index_mut_usize sums k
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
        let s1 := alloc.vec.Vec.deref self.ctx
        let s2 := alloc.vec.Vec.deref self.msg
        let (found1, s3) ← batch.combined g o1 s s1 s2
        let v1 := deref_mut_back s3
        let s4 := index_mut_back v1
        ok (cont (iter1, s4, found1))
      else ok (cont (iter1, sums, found))
    else ok (cont (iter1, sums, found))

/-- [rime::batch::{rime::batch::Signing}::combine]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.Signing.combine_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Signing)
  (g : group.Group) (picks : Slice (Option steer.Pick))
  (sums : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (every : Slice Std.U8) (found : Option (alloc.vec.Vec Std.U8)) :
  Result ((Option (alloc.vec.Vec Std.U8)) × (Slice (alloc.vec.Vec (Array
    Std.I32 256#usize))))
  := do
  loop
    (fun (iter1, sums1, found1) => batch.Signing.combine_loop.body self g picks
      every iter1 sums1 found1)
    (iter, sums, found)

/-- [rime::batch::{rime::batch::Signing}::combine]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.Signing.combine
  (self : batch.Signing) (g : group.Group) (picks : Slice (Option steer.Pick))
  (sums : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (every : Slice Std.U8) :
  Result ((Option (alloc.vec.Vec Std.U8)) × (Slice (alloc.vec.Vec (Array
    Std.I32 256#usize))))
  := do
  let i := Slice.len picks
  batch.Signing.combine_loop { start := 0#usize, «end» := i } self g picks sums
    every none

/-- [rime::batch::{rime::batch::Signing}::signed]: loop body 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.Signing.signed_loop0.body
  (c : content.Content) (s : params.Suite) (b : Bool) (b1 : Bool)
  (l : params.Level) (i : Std.U16) (i1 : Std.U16) (a : Array Std.U64 2#usize)
  (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64)
  (i7 : Std.U64) (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I32 256#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let v2 ←
      content.fresh
        {
          suite := s,
          bound := b,
          wanted := b1,
          level := l,
          t := i,
          n := i1,
          piece := a,
          attempts := i2,
          hidden := i3,
          tilt := i4,
          off := i5,
          filter := i6,
          d := i7,
          places := v,
          estimate := a1,
          wide := a2,
          bases := v1,
          modes := a3,
          shape := a4
        } c k
    let sums1 ← alloc.vec.Vec.push sums v2
    ok (cont (iter1, sums1))

/-- [rime::batch::{rime::batch::Signing}::signed]: loop 0:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.Signing.signed_loop0
  (iter : core.ops.range.Range Std.Usize) (c : content.Content)
  (s : params.Suite) (b : Bool) (b1 : Bool) (l : params.Level) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, sums1) => batch.Signing.signed_loop0.body c s b b1 l i i1 a i2
      i3 i4 i5 i6 i7 v a1 a2 v1 a3 a4 iter1 sums1)
    (iter, sums)

/-- [rime::batch::{rime::batch::Signing}::signed]: loop body 1:
    Source: 'rime/src/batch.rs' -/
@[rust_loop_body]
def _root_.rime.batch.Signing.signed_loop1.body
  (signers : alloc.vec.Vec Std.U16) (r : params.Row)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v2 : alloc.vec.Vec Std.U8) (s : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a3 : Array Std.U8 64#usize)
  (t : steer.Table) (s1 : gauss.Shape) (v3 : alloc.vec.Vec gauss.Shape)
  (v4 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v5 : alloc.vec.Vec gauss.Shape) (v6 : alloc.vec.Vec gauss.Shape)
  (values : Slice (alloc.vec.Vec Std.U8))
  (picks : alloc.vec.Vec (Option steer.Pick))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (every : alloc.vec.Vec Std.U8) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I32 256#usize))) × (alloc.vec.Vec Std.U8) ×
    Std.U16) ((alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    (alloc.vec.Vec Std.U8) × Std.U16))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (sums, every, failed))
  | some m1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        signers m1
    let v7 ← Slice.index_usize values m1
    let s2 := alloc.vec.Vec.deref v7
    let s3 := alloc.vec.Vec.deref picks
    let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut every)
    let (read, s6, s7) ←
      batch.take
        {
          row := r,
          pid := a,
          gid := a1,
          sid := a2,
          ids := v,
          a := m,
          images := v1,
          pk := v2,
          set := s,
          «public» := o,
          tr := a3,
          steer := t,
          piece := s1,
          nonce := v3,
          trials := v4,
          blur := v5,
          wide := v6
        } i s2 s3 s4 s5
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        signers m1
    let (sums1, every1, b) ←
      match read with
      | core.result.Result.Ok _ =>
        let every2 := deref_mut_back1 s7
        let sums2 := deref_mut_back s6
        ok (sums2, every2, true)
      | core.result.Result.Err _ =>
        let every2 := deref_mut_back1 s7
        let sums2 := deref_mut_back s6
        ok (sums2, every2, false)
    let failed1 ← sets.first failed i1 b
    ok (cont (iter1, sums1, every1, failed1))

/-- [rime::batch::{rime::batch::Signing}::signed]: loop 1:
    Source: 'rime/src/batch.rs' -/
@[rust_loop]
def _root_.rime.batch.Signing.signed_loop1
  (iter : core.ops.range.Range Std.Usize) (signers : alloc.vec.Vec Std.U16)
  (r : params.Row) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (m : mldsa.ring.Matrix)
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (v2 : alloc.vec.Vec Std.U8) (s : mldsa.params.Set)
  (o : Option mldsa.verify.PublicKey) (a3 : Array Std.U8 64#usize)
  (t : steer.Table) (s1 : gauss.Shape) (v3 : alloc.vec.Vec gauss.Shape)
  (v4 : alloc.vec.Vec (Array Std.U64 64#usize))
  (v5 : alloc.vec.Vec gauss.Shape) (v6 : alloc.vec.Vec gauss.Shape)
  (values : Slice (alloc.vec.Vec Std.U8))
  (picks : alloc.vec.Vec (Option steer.Pick))
  (sums : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (every : alloc.vec.Vec Std.U8) (failed : Std.U16) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    (alloc.vec.Vec Std.U8) × Std.U16)
  := do
  loop
    (fun (iter1, sums1, every1, failed1) => batch.Signing.signed_loop1.body
      signers r a a1 a2 v m v1 v2 s o a3 t s1 v3 v4 v5 v6 values picks iter1
      sums1 every1 failed1)
    (iter, sums, every, failed)

/-- [rime::batch::{rime::batch::Signing}::signed]:
    Source: 'rime/src/batch.rs' -/
def _root_.rime.batch.Signing.signed
  (self : batch.Signing) (g : group.Group)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.l.b.gid
      g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let i := Slice.len values
    let i1 := alloc.vec.Vec.len self.l.b.signers
    if i != i1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i2 := alloc.vec.Vec.len self.l.b.signers
      let i3 ← 64#usize * i2
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) self.l.listed { start := i3 }
      let picks ← content.picks g s self.c
      let every ← alloc.vec.from_elem core.clone.CloneU8 1#u8 g.row.attempts
      let sums ←
        batch.Signing.signed_loop0
          { start := 0#usize, «end» := g.row.attempts } self.c g.row.suite
          g.row.bound g.row.wanted g.row.level g.row.t g.row.n g.row.piece
          g.row.attempts g.row.hidden g.row.tilt g.row.off g.row.filter 
          g.row.d g.row.places g.row.estimate g.row.wide g.row.bases
          g.row.modes g.row.shape (alloc.vec.Vec.new (alloc.vec.Vec (Array
          Std.I32 256#usize)))
      let i4 := Slice.len values
      let (sums1, every1, failed) ←
        batch.Signing.signed_loop1 { start := 0#usize, «end» := i4 }
          self.l.b.signers g.row g.pid g.gid g.sid g.ids g.a g.images 
          g.pk g.set g.public g.tr g.steer g.piece g.nonce g.trials g.blur
          g.wide values picks sums every 0#u16
      if failed != 0#u16
      then
        let a ← pack.excused (Abort.Party failed) values
        ok (core.result.Result.Err a)
      else
        let s1 := alloc.vec.Vec.deref picks
        let (s2, _) ← lift (alloc.vec.Vec.deref_mut sums1)
        let s3 := alloc.vec.Vec.deref every1
        let (o, _) ← batch.Signing.combine self g s1 s2 s3
        match o with
        | none => ok (core.result.Result.Ok none)
        | some sig =>
          let s4 := alloc.vec.Vec.deref self.c.stamp
          let s5 := alloc.vec.Vec.deref sig
          let v ← pack.join s4 s5
          ok (core.result.Result.Ok (some v))

end rime
