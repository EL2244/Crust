-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Arith
import Rust.Graupel.Funs.Commit
import Rust.Graupel.Funs.Fips
import Rust.Graupel.Funs.Gate
import Rust.Graupel.Funs.Lock
import Rust.Graupel.Funs.Pads
import Rust.Graupel.Funs.Pick
import Rust.Graupel.Funs.Session
import Rust.Graupel.Funs.Wire
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::coordinator::replies_of]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.replies_of_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (length : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fit)
  | some i =>
    if fit
    then
      let v ← Slice.index_usize replies i
      let i1 := alloc.vec.Vec.len v
      ok (cont (iter1, i1 = length))
    else ok (cont (iter1, false))

/-- [graupel::coordinator::replies_of]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.replies_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (length : Std.Usize) (fit : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fit1) => coordinator.replies_of_loop.body replies length iter1
      fit1)
    (iter, fit)

/-- [graupel::coordinator::replies_of]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.replies_of
  (replies : Slice (alloc.vec.Vec Std.U8)) (signers : Std.Usize)
  (length : Std.Usize) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len replies
  if i != signers
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len replies
    let fit ←
      coordinator.replies_of_loop { start := 0#usize, «end» := i1 } replies
        length true
    if fit
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Malformed)

/-- [graupel::coordinator::joined]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.joined_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize replies i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [graupel::coordinator::joined]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.joined_loop.body replies iter1 out1)
    (iter, out)

/-- [graupel::coordinator::joined]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.joined
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  coordinator.joined_loop { start := 0#usize, «end» := i } replies
    (alloc.vec.Vec.new Std.U8)

/-- [graupel::coordinator::sum]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.sum_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) (modulus : Std.U64) (length : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (total : alloc.vec.Vec Std.U64)
  (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) ((alloc.vec.Vec Std.U64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (total, read))
  | some i =>
    let v ← Slice.index_usize replies i
    let i1 ← «at» + length
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i1 }
    let values ← wire.read s count modulus
    let read1 ← if read
                then core.result.Result.is_ok values
                else ok false
    match values with
    | core.result.Result.Ok values1 =>
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut total)
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) values1
      let s2 := alloc.vec.Vec.deref v1
      let s3 ← arith.add_all s1 s2 modulus
      let total1 := deref_mut_back s3
      ok (cont (iter1, total1, read1))
    | core.result.Result.Err _ => ok (cont (iter1, total, read1))

/-- [graupel::coordinator::sum]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.sum_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) (modulus : Std.U64) (length : Std.Usize)
  (total : alloc.vec.Vec Std.U64) (read : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, total1, read1) => coordinator.sum_loop.body replies «at» count
      modulus length iter1 total1 read1)
    (iter, total, read)

/-- [graupel::coordinator::sum]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.sum
  (replies : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) (modulus : Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) Abort)
  := do
  let length ← wire.length count modulus
  let total ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let i := Slice.len replies
  let (total1, read) ←
    coordinator.sum_loop { start := 0#usize, «end» := i } replies «at» count
      modulus length total true
  if read
  then ok (core.result.Result.Ok total1)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [graupel::coordinator::start]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.start
  (group : key.GroupKey) (blocks : Std.U8) (signers : Slice Std.U8) :
  Result (core.result.Result (coordinator.Started × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let bytes ← session.Task.encode group blocks signers
  let s := alloc.vec.Vec.deref bytes
  let r ← session.Task.decode group s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let pk ← fips.PublicKey.decode group.public_key
    ok (core.result.Result.Ok ({ task := val, key := pk }, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Started × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [graupel::coordinator::{graupel::coordinator::Started}::list_commitments]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Started.list_commitments
  (self : coordinator.Started) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.CommitmentsListed × (alloc.vec.Vec
    Std.U8)) Abort)
  := do
  let i := alloc.vec.Vec.len self.task.signers
  let r ← coordinator.replies_of replies i commit.COMMITMENT
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let commitments ← coordinator.joined replies
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 commitments
    ok (core.result.Result.Ok ({ started := self, commitments := v },
      commitments))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.CommitmentsListed × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [graupel::coordinator::{graupel::coordinator::CommitmentsListed}::list_openers]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.CommitmentsListed.list_openers
  (self : coordinator.CommitmentsListed)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.OpenersListed × (alloc.vec.Vec
    Std.U8)) Abort)
  := do
  let i := alloc.vec.Vec.len self.started.task.signers
  let r ← coordinator.replies_of replies i commit.OPENER
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let openers ← coordinator.joined replies
    let s := alloc.vec.Vec.deref self.commitments
    let s1 := alloc.vec.Vec.deref openers
    let r1 ← session.Task.coin self.started.task s s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok ({ started := self.started }, openers))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.OpenersListed × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.OpenersListed × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame Abort) residual

/-- [graupel::coordinator::{graupel::coordinator::OpenersListed}::collect]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.OpenersListed.collect_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (attempts : Std.Usize)
  (id : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (reply : alloc.vec.Vec Std.U8) (agree : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (reply, agree))
  | some i =>
    let agree1 : Bool ←
      if agree
      then
        do
        let v ← Slice.index_usize replies i
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U8) v { «end» := 64#usize }
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) id ()
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
      else ok false
    let v ← Slice.index_usize replies i
    let i1 ← commit.COMMITMENT * attempts
    let i2 ← 64#usize + i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := 64#usize, «end» := i2 }
    let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
    ok (cont (iter1, reply1, agree1))

/-- [graupel::coordinator::{graupel::coordinator::OpenersListed}::collect]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.OpenersListed.collect_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (attempts : Std.Usize)
  (id : Array Std.U8 64#usize) (reply : alloc.vec.Vec Std.U8) (agree : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, reply1, agree1) =>
      coordinator.OpenersListed.collect_loop0.body replies attempts id iter1
      reply1 agree1)
    (iter, reply, agree)

/-- [graupel::coordinator::{graupel::coordinator::OpenersListed}::collect]: loop body 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.OpenersListed.collect_loop1.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (attempts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (reply : alloc.vec.Vec Std.U8)
  (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (reply, read))
  | some i =>
    let i1 ← commit.COMMITMENT * attempts
    let i2 ← 64#usize + i1
    let i3 ← session.W_BYTES
    let i4 ← i3 * i
    let i5 ← i2 + i4
    let i6 ← fips.LEN_K
    let i7 ← pick.ROUNDED
    let total ← coordinator.sum replies i5 i6 i7
    let read1 ← if read
                then core.result.Result.is_ok total
                else ok false
    match total with
    | core.result.Result.Ok total1 =>
      let s := alloc.vec.Vec.deref total1
      let i8 ← pick.ROUNDED
      let reply1 ← wire.write reply s i8
      ok (cont (iter1, reply1, read1))
    | core.result.Result.Err _ => ok (cont (iter1, reply, read1))

/-- [graupel::coordinator::{graupel::coordinator::OpenersListed}::collect]: loop 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.OpenersListed.collect_loop1
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (attempts : Std.Usize)
  (reply : alloc.vec.Vec Std.U8) (read : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, reply1, read1) => coordinator.OpenersListed.collect_loop1.body
      replies attempts iter1 reply1 read1)
    (iter, reply, read)

/-- [graupel::coordinator::{graupel::coordinator::OpenersListed}::collect]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.OpenersListed.collect
  (self : coordinator.OpenersListed) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Batch × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let attempts ← session.Task.attempts self.started.task
  let i := alloc.vec.Vec.len self.started.task.signers
  let i1 ← session.W_BYTES
  let i2 ← commit.COMMITMENT + i1
  let i3 ← attempts * i2
  let i4 ← 64#usize + i3
  let r ← coordinator.replies_of replies i i4
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let id := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut id)
    let v ← Slice.index_usize replies 0#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 64#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let i5 := Slice.len replies
    let id1 := to_slice_mut_back s2
    let (reply, agree) ←
      coordinator.OpenersListed.collect_loop0 { start := 0#usize, «end» := i5 }
        replies attempts id1 (alloc.vec.Vec.new Std.U8) true
    if agree
    then
      let (reply1, read) ←
        coordinator.OpenersListed.collect_loop1
          { start := 0#usize, «end» := attempts } replies attempts reply true
      if read
      then
        let offsets ← pick.Offsets.new self.started.key
        let unused ← alloc.vec.from_elem core.clone.CloneBool true attempts
        let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 reply1
        ok (core.result.Result.Ok
          ({
             task := self.started.task,
             id := id1,
             key := self.started.key,
             offsets,
             reply := v1,
             unused
           }, reply1))
      else ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Err Abort.Disagreement)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [graupel::coordinator::{graupel::coordinator::Batch}::request_formatted]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Batch.request_formatted_loop0.body
  (v : alloc.vec.Vec Bool) (attempts : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (unused : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done unused)
  | some k =>
    if unused
    then
      let i ← Slice.index_usize attempts k
      let i1 ← lift (UScalar.cast .Usize i)
      let unused1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i1
      ok (cont (iter1, unused1))
    else ok (cont (iter1, false))

/-- [graupel::coordinator::{graupel::coordinator::Batch}::request_formatted]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Batch.request_formatted_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (attempts : Slice Std.U8) (unused : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, unused1) => coordinator.Batch.request_formatted_loop0.body v
      attempts iter1 unused1)
    (iter, unused)

/-- [graupel::coordinator::{graupel::coordinator::Batch}::request_formatted]: loop body 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Batch.request_formatted_loop1.body
  (attempts : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let i ← Slice.index_usize attempts k
    let i1 ← lift (UScalar.cast .Usize i)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i1
    let v1 := index_mut_back false
    ok (cont (iter1, v1))

/-- [graupel::coordinator::{graupel::coordinator::Batch}::request_formatted]: loop 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Batch.request_formatted_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (attempts : Slice Std.U8) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, v1) => coordinator.Batch.request_formatted_loop1.body attempts
      iter1 v1)
    (iter, v)

/-- [graupel::coordinator::{graupel::coordinator::Batch}::request_formatted]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Batch.request_formatted
  (self : coordinator.Batch) (attempts : Slice Std.U8)
  (formatted : Slice Std.U8) :
  Result (core.result.Result (coordinator.Requested × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let i := alloc.vec.Vec.len self.unused
  let b ← session.valid_request attempts i
  if b
  then
    let i1 := Slice.len attempts
    let unused ←
      coordinator.Batch.request_formatted_loop0
        { start := 0#usize, «end» := i1 } self.unused attempts true
    if unused
    then
      let i2 := Slice.len attempts
      let v ←
        coordinator.Batch.request_formatted_loop1
          { start := 0#usize, «end» := i2 } self.unused attempts
      let mu ← fips.PublicKey.mu self.key formatted
      let s ← lift (Array.to_slice self.id)
      let request ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let request1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request attempts
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 attempts
      ok (core.result.Result.Ok
        ({ batch := { self with unused := v }, mu, attempts := v1 }, request1))
    else ok (core.result.Result.Err Abort.AttemptUsed)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [graupel::coordinator::{graupel::coordinator::Batch}::request]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Batch.request
  (self : coordinator.Batch) (attempts : Slice Std.U8) (context : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (core.result.Result (coordinator.Requested × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← session.formatted context message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    coordinator.Batch.request_formatted self attempts s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Requested × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [graupel::coordinator::{graupel::coordinator::Batch}::request_key_file]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Batch.request_key_file
  (self : coordinator.Batch) (attempts : Slice Std.U8) (report : Slice Std.U8)
  :
  Result (core.result.Result (coordinator.Requested × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let v ← session.key_file_form report
  let s := alloc.vec.Vec.deref v
  coordinator.Batch.request_formatted self attempts s

/-- [graupel::coordinator::{graupel::coordinator::Batch}::refusal]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Batch.refusal_loop.body
  (v : alloc.vec.Vec Bool) (attempts : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (unused : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done unused)
  | some k =>
    if unused
    then
      let i ← Slice.index_usize attempts k
      let i1 ← lift (UScalar.cast .Usize i)
      let unused1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i1
      ok (cont (iter1, unused1))
    else ok (cont (iter1, false))

/-- [graupel::coordinator::{graupel::coordinator::Batch}::refusal]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Batch.refusal_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (attempts : Slice Std.U8) (unused : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, unused1) => coordinator.Batch.refusal_loop.body v attempts
      iter1 unused1)
    (iter, unused)

/-- [graupel::coordinator::{graupel::coordinator::Batch}::refusal]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Batch.refusal
  (self : coordinator.Batch) (attempts : Slice Std.U8) (context : Slice Std.U8)
  :
  Result (Option Abort)
  := do
  let i := Slice.len context
  if i > 255#usize
  then ok (some Abort.Malformed)
  else
    let i1 := alloc.vec.Vec.len self.unused
    let b ← session.valid_request attempts i1
    if b
    then
      let i2 := Slice.len attempts
      let unused ←
        coordinator.Batch.refusal_loop { start := 0#usize, «end» := i2 }
          self.unused attempts true
      if unused
      then ok none
      else ok (some Abort.AttemptUsed)
    else ok (some Abort.Malformed)

/-- [graupel::coordinator::{graupel::coordinator::Batch}::unused]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Batch.impl.unused_loop.body
  (v : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v a
    if b
    then
      let i ← lift (UScalar.cast .U8 a)
      let out1 ← alloc.vec.Vec.push out i
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [graupel::coordinator::{graupel::coordinator::Batch}::unused]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Batch.impl.unused_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.Batch.impl.unused_loop.body v iter1 out1)
    (iter, out)

/-- [graupel::coordinator::{graupel::coordinator::Batch}::unused]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Batch.impl.unused
  (self : coordinator.Batch) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.unused
  coordinator.Batch.impl.unused_loop { start := 0#usize, «end» := i }
    self.unused (alloc.vec.Vec.new Std.U8)

/-- [graupel::coordinator::{graupel::coordinator::Requested}::abandon]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Requested.abandon
  (self : coordinator.Requested) : Result coordinator.Batch := do
  ok self.batch

/-- [graupel::coordinator::gate_key]: loop body 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.gate_key_loop0_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (key1 : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key1)
  | some b =>
    let v ← Slice.index_usize replies i
    let i1 ← «at» + b
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let i3 ← Array.index_usize key1 b
    let i4 ← lift (i3 ^^^ i2)
    let a ← Array.update key1 b i4
    ok (cont (iter1, a))

/-- [graupel::coordinator::gate_key]: loop 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.gate_key_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (key1 : Array Std.U8 32#usize)
  (i : Std.Usize) («at» : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, key2) => coordinator.gate_key_loop0_loop0.body replies i «at»
      iter1 key2)
    (iter, key1)

/-- [graupel::coordinator::gate_key]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.gate_key_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (hidden : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (key1 : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key1)
  | some i =>
    if i != place
    then
      let slot ← if place < i
                 then ok place
                 else place - 1#usize
      let i1 ← pads.GATE * slot
      let «at» ← hidden + i1
      let key2 ←
        coordinator.gate_key_loop0_loop0
          { start := 0#usize, «end» := pads.GATE } replies key1 i «at»
      ok (cont (iter1, key2))
    else ok (cont (iter1, key1))

/-- [graupel::coordinator::gate_key]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.gate_key_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (hidden : Std.Usize) (key1 : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, key2) => coordinator.gate_key_loop0.body replies place hidden
      iter1 key2)
    (iter, key1)

/-- [graupel::coordinator::gate_key]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.gate_key
  (replies : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (hidden : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let key1 := Array.repeat 32#usize 0#u8
  let i := Slice.len replies
  coordinator.gate_key_loop0 { start := 0#usize, «end» := i } replies place
    hidden key1

/-- [graupel::coordinator::open_one]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.open_one
  (task : session.Task) (reply : Slice Std.U8) (number : Std.Usize)
  (id : Array Std.U8 64#usize) (openers : Slice Std.U8) (count : Std.Usize)
  («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) Abort)
  := do
  let r ← session.Prepared.read task reply number
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    session.Prepared.open_w val task id openers count «at»
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U16) (core.convert.FromSame Abort) residual

/-- [graupel::coordinator::{graupel::coordinator::Requested}::list_openers]: loop body 2:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Requested.list_openers_loop0_loop0_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  («at» : Std.Usize) (mask : Array Std.U8 48#usize)
  (iter : core.ops.range.Range Std.Usize) (openers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done openers)
  | some b =>
    let v ← Slice.index_usize replies place
    let i ← commit.OPENER * «at»
    let i1 ← i + b
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let i3 ← Array.index_usize mask b
    let i4 ← lift (i2 ^^^ i3)
    let openers1 ← alloc.vec.Vec.push openers i4
    ok (cont (iter1, openers1))

/-- [graupel::coordinator::{graupel::coordinator::Requested}::list_openers]: loop 2:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Requested.list_openers_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (openers : alloc.vec.Vec Std.U8)
  (place : Std.Usize) («at» : Std.Usize) (mask : Array Std.U8 48#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, openers1) =>
      coordinator.Requested.list_openers_loop0_loop0_loop0.body replies place
      «at» mask iter1 openers1)
    (iter, openers)

/-- [graupel::coordinator::{graupel::coordinator::Requested}::list_openers]: loop body 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Requested.list_openers_loop0_loop0.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (view : Array Std.U8 64#usize)
  (place : Std.Usize) (key1 : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (openers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done openers)
  | some «at» =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        place
    let s ← lift (Array.to_slice key1)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        «at»
    let i2 ← lift (UScalar.cast .Usize i1)
    let mask ← hash.view_mask view i s i2
    let openers1 ←
      coordinator.Requested.list_openers_loop0_loop0_loop0
        { start := 0#usize, «end» := commit.OPENER } replies openers place «at»
        mask
    ok (cont (iter1, openers1))

/-- [graupel::coordinator::{graupel::coordinator::Requested}::list_openers]: loop 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Requested.list_openers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (view : Array Std.U8 64#usize) (openers : alloc.vec.Vec Std.U8)
  (place : Std.Usize) (key1 : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, openers1) =>
      coordinator.Requested.list_openers_loop0_loop0.body v v1 replies view
      place key1 iter1 openers1)
    (iter, openers)

/-- [graupel::coordinator::{graupel::coordinator::Requested}::list_openers]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Requested.list_openers_loop0.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (hidden : Std.Usize) (view : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (openers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done openers)
  | some place =>
    let key1 ← coordinator.gate_key replies place hidden
    let openers1 ←
      coordinator.Requested.list_openers_loop0_loop0
        { start := 0#usize, «end» := count } v v1 replies view openers place
        key1
    ok (cont (iter1, openers1))

/-- [graupel::coordinator::{graupel::coordinator::Requested}::list_openers]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Requested.list_openers_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) (hidden : Std.Usize) (view : Array Std.U8 64#usize)
  (openers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, openers1) => coordinator.Requested.list_openers_loop0.body v
      v1 replies count hidden view iter1 openers1)
    (iter, openers)

/-- [graupel::coordinator::{graupel::coordinator::Requested}::list_openers]: loop body 3:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Requested.list_openers_loop1.body
  (a : Array Std.U8 64#usize) (i : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (id : Array Std.U8 64#usize) (o : pick.Offsets) (v1 : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8) (count : Std.Usize)
  (openers : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (live : alloc.vec.Vec coordinator.Live) (opened : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Live) × Bool) ((alloc.vec.Vec coordinator.Live) × Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (live, opened))
  | some «at» =>
    let s := alloc.vec.Vec.deref v1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2
        «at»
    let i2 ← lift (UScalar.cast .Usize i1)
    let s1 := alloc.vec.Vec.deref openers
    let w ←
      coordinator.open_one { id := a, blocks := i, signers := v } s i2 id s1
        count «at»
    let opened1 ← if opened
                  then core.result.Result.is_ok w
                  else ok false
    let picked ←
      match w with
      | core.result.Result.Ok w1 =>
        let s2 := alloc.vec.Vec.deref w1
        pick.pick o a1 s2
      | core.result.Result.Err _ => ok none
    match picked with
    | none => ok (cont (iter1, live, opened1))
    | some pick1 =>
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2
          «at»
      let i4 ← lift (UScalar.cast .Usize i3)
      let live1 ←
        alloc.vec.Vec.push live ({ number := i4, pick := pick1 } :
          coordinator.Live)
      ok (cont (iter1, live1, opened1))

/-- [graupel::coordinator::{graupel::coordinator::Requested}::list_openers]: loop 3:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Requested.list_openers_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U8) (id : Array Std.U8 64#usize)
  (o : pick.Offsets) (v1 : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (count : Std.Usize)
  (openers : alloc.vec.Vec Std.U8) (live : alloc.vec.Vec coordinator.Live)
  (opened : Bool) :
  Result ((alloc.vec.Vec coordinator.Live) × Bool)
  := do
  loop
    (fun (iter1, live1, opened1) =>
      coordinator.Requested.list_openers_loop1.body a i v id o v1 a1 v2 count
      openers iter1 live1 opened1)
    (iter, live, opened)

/-- [graupel::coordinator::{graupel::coordinator::Requested}::list_openers]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Requested.list_openers
  (self : coordinator.Requested) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Picked × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let count := alloc.vec.Vec.len self.attempts
  let signers := alloc.vec.Vec.len self.batch.task.signers
  let hidden ← commit.OPENER * count
  let i ← signers - 1#usize
  let i1 ← pads.GATE * i
  let i2 ← hidden + i1
  let r ← coordinator.replies_of replies signers i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref self.batch.task.signers
    let s1 := alloc.vec.Vec.deref self.batch.reply
    let start ← hash.view_bodies self.batch.id s s1
    let s2 := alloc.vec.Vec.deref self.attempts
    let view ← hash.opening_view start s2 self.mu
    let i3 ← hidden * signers
    let openers := alloc.vec.Vec.with_capacity Std.U8 i3
    let openers1 ←
      coordinator.Requested.list_openers_loop0
        { start := 0#usize, «end» := signers } self.batch.task.signers
        self.attempts replies count hidden view openers
    let (live, opened) ←
      coordinator.Requested.list_openers_loop1
        { start := 0#usize, «end» := count } self.batch.task.id
        self.batch.task.blocks self.batch.task.signers self.batch.id
        self.batch.offsets self.batch.reply self.mu self.attempts count
        openers1 (alloc.vec.Vec.new coordinator.Live) true
    if opened
    then
      ok (core.result.Result.Ok
        ({ batch := self.batch, id := self.batch.id, mu := self.mu, live },
        openers1))
    else ok (core.result.Result.Err Abort.BadOpening)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Picked × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [graupel::coordinator::{graupel::coordinator::Picked}::abandon]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Picked.abandon
  (self : coordinator.Picked) : Result coordinator.Batch := do
  ok self.batch

/-- [graupel::coordinator::{graupel::coordinator::Picked}::return_v]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Picked.return_v_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U64)
  (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) ((alloc.vec.Vec Std.U64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, read))
  | some k =>
    let i ← session.V_SHARE_BYTES
    let i1 ← i * k
    let i2 ← session.V_SHARE
    let total ← coordinator.sum replies i1 1#usize i2
    let read1 ← if read
                then core.result.Result.is_ok total
                else ok false
    match total with
    | core.result.Result.Ok total1 =>
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
          total1 0#usize
      let i4 ← session.GUARD - 1#u32
      let i5 ← 1#u64 <<< i4
      let i6 ← i3 + i5
      let i7 ← i6 >>> session.GUARD
      let i8 ← gate.P4
      let i9 ← i7 % i8
      let values1 ← alloc.vec.Vec.push values i9
      ok (cont (iter1, values1, read1))
    | core.result.Result.Err _ => ok (cont (iter1, values, read1))

/-- [graupel::coordinator::{graupel::coordinator::Picked}::return_v]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Picked.return_v_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (values : alloc.vec.Vec Std.U64)
  (read : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, values1, read1) => coordinator.Picked.return_v_loop0.body
      replies iter1 values1 read1)
    (iter, values, read)

/-- [graupel::coordinator::{graupel::coordinator::Picked}::return_v]: loop body 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Picked.return_v_loop1.body
  (values : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (reply : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done reply)
  | some k =>
    let i ← k + 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        values { start := k, «end» := i }
    let i1 ← gate.P4
    let reply1 ← wire.write reply s i1
    ok (cont (iter1, reply1))

/-- [graupel::coordinator::{graupel::coordinator::Picked}::return_v]: loop 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Picked.return_v_loop1
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U64)
  (reply : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, reply1) => coordinator.Picked.return_v_loop1.body values iter1
      reply1)
    (iter, reply)

/-- [graupel::coordinator::{graupel::coordinator::Picked}::return_v]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Picked.return_v
  (self : coordinator.Picked) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Returned × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let i := alloc.vec.Vec.len self.batch.task.signers
  let i1 := alloc.vec.Vec.len self.live
  let i2 ← session.V_SHARE_BYTES
  let i3 ← i2 * i1
  let r ← coordinator.replies_of replies i i3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i4 := alloc.vec.Vec.len self.live
    let values := alloc.vec.Vec.with_capacity Std.U64 i4
    let i5 := alloc.vec.Vec.len self.live
    let (values1, read) ←
      coordinator.Picked.return_v_loop0 { start := 0#usize, «end» := i5 }
        replies values true
    if read
    then
      let i6 := alloc.vec.Vec.len self.live
      let i7 ← session.V_BYTES
      let i8 ← i7 * i6
      let reply := alloc.vec.Vec.with_capacity Std.U8 i8
      let i9 := alloc.vec.Vec.len values1
      let reply1 ←
        coordinator.Picked.return_v_loop1 { start := 0#usize, «end» := i9 }
          values1 reply
      ok (core.result.Result.Ok ({ picked := self }, reply1))
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Returned × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [graupel::coordinator::{graupel::coordinator::Returned}::abandon]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Returned.abandon
  (self : coordinator.Returned) : Result coordinator.Batch := do
  ok self.picked.batch

/-- [graupel::coordinator::centred]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.centred_loop.body
  (z : Slice Std.U64) (offset : Slice Std.I64) (q : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize z i
    let i2 ← session.GUARD - 1#u32
    let i3 ← 1#u64 <<< i2
    let i4 ← i1 + i3
    let i5 ← i4 >>> session.GUARD
    let rounded ← lift (UScalar.hcast .I64 i5)
    let i6 ← Slice.index_usize offset i
    let i7 ← rounded + i6
    let i8 ← q / 2#i64
    let i9 ← i7 + i8
    let i10 ← core.num.I64.rem_euclid i9 q
    let i11 ← q / 2#i64
    let i12 ← i10 - i11
    let out1 ← alloc.vec.Vec.push out i12
    ok (cont (iter1, out1))

/-- [graupel::coordinator::centred]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.centred_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.U64)
  (offset : Slice Std.I64) (q : Std.I64) (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => coordinator.centred_loop.body z offset q iter1 out1)
    (iter, out)

/-- [graupel::coordinator::centred]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.centred
  (z : Slice Std.U64) (offset : Slice Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  let i ← fips.Q
  let q ← lift (UScalar.hcast .I64 i)
  let i1 ← fips.LEN_L
  let out := alloc.vec.Vec.with_capacity Std.I64 i1
  let i2 ← fips.LEN_L
  coordinator.centred_loop { start := 0#usize, «end» := i2 } z offset q out

/-- [graupel::coordinator::{graupel::coordinator::Returned}::response]: loop body 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Returned.response_loop0_loop0.body
  (mask : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) z i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) mask
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i3 ← session.Z_SHARE
    let i4 ← arith.sub_mod i1 i2 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) z
        i
    let z1 := index_mut_back i4
    ok (cont (iter1, z1))

/-- [graupel::coordinator::{graupel::coordinator::Returned}::response]: loop 1:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Returned.response_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.U64)
  (mask : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, z1) => coordinator.Returned.response_loop0_loop0.body mask
      iter1 z1)
    (iter, z)

/-- [graupel::coordinator::{graupel::coordinator::Returned}::response]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Returned.response_loop0.body
  (a : Array Std.U8 64#usize) (live : coordinator.Live)
  (signers : alloc.vec.Vec Std.U8) (i : Std.U32) (i1 : Std.Usize)
  (i2 : Std.Usize) (lock1 : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (coordinator.Live × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (live, z))
  | some place =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        signers place
    let s := alloc.vec.Vec.deref lock1
    let v ← lock.Layout.read_key { bits := i, own := i1, count := i2 } place s
    let s1 := alloc.vec.Vec.deref v
    let mask ← session.z_mask a live.number i3 s1
    let i4 ← fips.LEN_L
    let z1 ←
      coordinator.Returned.response_loop0_loop0
        { start := 0#usize, «end» := i4 } z mask
    ok (cont (iter1, z1))

/-- [graupel::coordinator::{graupel::coordinator::Returned}::response]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Returned.response_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (live : coordinator.Live) (signers : alloc.vec.Vec Std.U8) (i : Std.U32)
  (i1 : Std.Usize) (i2 : Std.Usize) (lock1 : alloc.vec.Vec Std.U64)
  (z : alloc.vec.Vec Std.U64) :
  Result (coordinator.Live × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, z1) => coordinator.Returned.response_loop0.body a live signers
      i i1 i2 lock1 iter1 z1)
    (iter, z)

/-- [graupel::coordinator::{graupel::coordinator::Returned}::response]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Returned.response
  (self : coordinator.Returned) (replies : Slice (alloc.vec.Vec Std.U8))
  (k : Std.Usize) (each : Std.Usize) (lock_length : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.I64) Abort)
  := do
  let live ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.Live) self.picked.live k
  let i := alloc.vec.Vec.len self.picked.batch.task.signers
  let layout ← lock.Layout.of i
  let i1 ← each * k
  let i2 ← lock.MODULUS
  let r ← coordinator.sum replies i1 layout.count i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i3 ← each * k
    let i4 ← i3 + lock_length
    let i5 ← fips.LEN_L
    let i6 ← session.Z_SHARE
    let r1 ← coordinator.sum replies i4 i5 i6
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i7 := alloc.vec.Vec.len self.picked.batch.task.signers
      let (live1, z) ←
        coordinator.Returned.response_loop0 { start := 0#usize, «end» := i7 }
          self.picked.id live self.picked.batch.task.signers layout.bits
          layout.own layout.count val val1
      let s := alloc.vec.Vec.deref z
      let v ← pick.Pick.shift live1.pick
      let s1 := alloc.vec.Vec.deref v
      let v1 ← coordinator.centred s s1
      ok (core.result.Result.Ok v1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.I64) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.I64) (core.convert.FromSame Abort) residual

/-- [graupel::coordinator::{graupel::coordinator::Returned}::responses]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Returned.responses_loop.body
  (a : Array Std.U8 64#usize) (i : Std.Usize) (signers : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (pk : fips.PublicKey) (o : pick.Offsets)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Bool)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec coordinator.Live)
  (replies : Slice (alloc.vec.Vec Std.U8)) (lock_length : Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.I64)) (read : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.I64)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.I64)) ×
    Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (out, read))
  | some k =>
    let z ←
      coordinator.Returned.response
        {
          picked :=
            {
              batch :=
                {
                  task := { id := a, blocks := i, signers },
                  id := a1,
                  key := pk,
                  offsets := o,
                  reply := v,
                  unused := v1
                },
              id := a2,
              mu := a3,
              live := v2
            }
        } replies k each lock_length
    let read1 ← if read
                then core.result.Result.is_ok z
                else ok false
    match z with
    | core.result.Result.Ok z1 =>
      let out1 ← alloc.vec.Vec.push out z1
      ok (cont (iter1, out1, read1))
    | core.result.Result.Err _ => ok (cont (iter1, out, read1))

/-- [graupel::coordinator::{graupel::coordinator::Returned}::responses]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Returned.responses_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (signers : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize)
  (pk : fips.PublicKey) (o : pick.Offsets) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Bool) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec coordinator.Live)
  (replies : Slice (alloc.vec.Vec Std.U8)) (lock_length : Std.Usize)
  (each : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (read : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.I64)) × Bool)
  := do
  loop
    (fun (iter1, out1, read1) => coordinator.Returned.responses_loop.body a i
      signers a1 pk o v v1 a2 a3 v2 replies lock_length each iter1 out1 read1)
    (iter, out, read)

/-- [graupel::coordinator::{graupel::coordinator::Returned}::responses]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Returned.responses
  (self : coordinator.Returned) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.I64)) Abort)
  := do
  let i := alloc.vec.Vec.len self.picked.batch.task.signers
  let lock_length ← session.lock_bytes i
  let i1 ← session.Z_BYTES
  let each ← lock_length + i1
  let i2 := alloc.vec.Vec.len self.picked.batch.task.signers
  let i3 := alloc.vec.Vec.len self.picked.live
  let i4 ← each * i3
  let r ← coordinator.replies_of replies i2 i4
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i5 := alloc.vec.Vec.len self.picked.live
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.I64) i5
    let i6 := alloc.vec.Vec.len self.picked.live
    let (out1, read) ←
      coordinator.Returned.responses_loop { start := 0#usize, «end» := i6 }
        self.picked.batch.task.id self.picked.batch.task.blocks
        self.picked.batch.task.signers self.picked.batch.id
        self.picked.batch.key self.picked.batch.offsets self.picked.batch.reply
        self.picked.batch.unused self.picked.id self.picked.mu self.picked.live
        replies lock_length each out true
    if read
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.I64)) (core.convert.FromSame Abort)
      residual

/-- [graupel::coordinator::{graupel::coordinator::Returned}::finish]: loop body 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.graupel.coordinator.Returned.finish_loop.body
  (responses : alloc.vec.Vec (alloc.vec.Vec Std.I64)) (b : coordinator.Batch)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec coordinator.Live)
  (iter : core.ops.range.Range Std.Usize)
  (signatures : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (coordinator.Batch × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (b, signatures))
  | some k =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Live) v k
    let a1 ← fips.PublicKey.impl.bytes b.key
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I64)) responses k
    let s := alloc.vec.Vec.deref v1
    let s1 := alloc.vec.Vec.deref l.pick.w1
    let o1 ← ext.signature a1 a l.pick.c_tilde s s1
    match o1 with
    | none => ok (cont (iter1, signatures))
    | some signature =>
      let signatures1 ← alloc.vec.Vec.push signatures signature
      ok (cont (iter1, signatures1))

/-- [graupel::coordinator::{graupel::coordinator::Returned}::finish]: loop 0:
    Source: 'graupel/core/src/coordinator.rs' -/
@[rust_loop]
def _root_.graupel.coordinator.Returned.finish_loop
  (iter : core.ops.range.Range Std.Usize)
  (responses : alloc.vec.Vec (alloc.vec.Vec Std.I64)) (b : coordinator.Batch)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec coordinator.Live)
  (signatures : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Batch × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, signatures1) => coordinator.Returned.finish_loop.body
      responses b a v iter1 signatures1)
    (iter, signatures)

/-- [graupel::coordinator::{graupel::coordinator::Returned}::finish]:
    Source: 'graupel/core/src/coordinator.rs' -/
def _root_.graupel.coordinator.Returned.finish
  (self : coordinator.Returned) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (coordinator.Batch × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let r ← coordinator.Returned.responses self replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len self.picked.live
    let (b, signatures) ←
      coordinator.Returned.finish_loop { start := 0#usize, «end» := i } val
        self.picked.batch self.picked.mu self.picked.live (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok (b, signatures))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Batch × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame Abort) residual

end graupel
