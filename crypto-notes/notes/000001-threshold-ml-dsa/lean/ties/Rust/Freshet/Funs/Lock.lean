-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.CoreSrcSliceCmp
import Rust.Freshet.Funs.Label
import Rust.Freshet.Funs.Setting
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::lock::{freshet::lock::Tally}::new]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.new_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (ballots : alloc.vec.Vec (Option lock.Ballot)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option lock.Ballot))) (alloc.vec.Vec (Option lock.Ballot)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ballots)
  | some _ =>
    let ballots1 ← alloc.vec.Vec.push ballots none
    ok (cont (iter1, ballots1))

/-- [freshet::lock::{freshet::lock::Tally}::new]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (ballots : alloc.vec.Vec (Option lock.Ballot)) :
  Result (alloc.vec.Vec (Option lock.Ballot))
  := do
  loop
    (fun (iter1, ballots1) => lock.Tally.new_loop.body iter1 ballots1)
    (iter, ballots)

/-- [freshet::lock::{freshet::lock::Tally}::new]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.new
  (setting1 : setting.Setting) (lock1 : Std.U8) (dig : Array Std.U8 64#usize) :
  Result lock.Tally
  := do
  let ballots ←
    lock.Tally.new_loop { start := 0#usize, «end» := setting1.n }
      (alloc.vec.Vec.new (Option lock.Ballot))
  let a := Array.repeat 200#usize false
  let a1 := Array.repeat 200#usize false
  let a2 := Array.repeat 200#usize false
  let a3 := Array.repeat 200#usize false
  ok
    {
      lock := lock1,
      dig,
      ballots,
      present := a,
      rejects := (alloc.vec.Vec.new (Array Bool 200#usize)),
      compared := a1,
      opened := (alloc.vec.Vec.new (Array Std.U32 9#usize)),
      fits := a2,
      judged := a3,
      tests := 0#usize
    }

/-- [freshet::lock::{freshet::lock::Tally}::serves]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.serves
  (self : lock.Tally) (setting1 : setting.Setting) : Result Bool := do
  let i := alloc.vec.Vec.len self.ballots
  ok (setting1.n = i)

/-- [freshet::lock::{freshet::lock::Ballot}::read]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Ballot.read
  (setting1 : setting.Setting) (lock1 : Std.U8) (vote : Slice Std.U8) :
  Result (core.result.Result lock.Ballot Abort)
  := do
  let a ← if lock1 = 0#u8
          then ok 32#usize
          else ok 24#usize
  let b ← a + setting.SPICE_LEN
  let i ← setting.Setting.row_len setting1
  let c ← b + i
  let i1 ← setting1.f + 1#usize
  let o ← quorum_lock.field.decode vote b i1
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some row =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) vote
        { «end» := a }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) vote { start := a, «end» := b }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let i2 ← setting.TAG_LEN * setting1.n
    let i3 ← c + i2
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) vote { start := c, «end» := i3 }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    ok (core.result.Result.Ok { check := v, spice := v1, row, tags := v2 })

/-- [freshet::lock::{freshet::lock::Tally}::add]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.add
  (self : lock.Tally) (setting1 : setting.Setting) (i : Std.Usize)
  (vote : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × lock.Tally)
  := do
  let b ← lock.Tally.serves self setting1
  if b
  then
    if i = 0#usize
    then ok (core.result.Result.Err Abort.Malformed, self)
    else
      if i > setting1.n
      then ok (core.result.Result.Err Abort.Malformed, self)
      else
        let i1 ← i - 1#usize
        let b1 ← Array.index_usize self.present i1
        if b1
        then ok (core.result.Result.Err Abort.Voted, self)
        else
          let r ← lock.Ballot.read setting1 self.lock vote
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let i2 ← i - 1#usize
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option lock.Ballot)) self.ballots i2
            let i3 ← i - 1#usize
            let a ← Array.update self.present i3 true
            let v := index_mut_back (some val)
            ok (core.result.Result.Ok (),
              { self with ballots := v, present := a })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r1, self)
  else ok (core.result.Result.Err Abort.Malformed, self)

/-- [freshet::lock::value_at]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.value_at
  (poly : Slice (Array Std.U32 9#usize)) (i : Std.Usize) :
  Result (Array Std.U32 9#usize)
  := do
  let i1 := Slice.len poly
  let i2 ← lift (UScalar.cast .U32 i)
  quorum_lock.field.eval poly 0#usize 1#usize i1 i2

/-- [freshet::lock::{freshet::lock::Tally}::passes]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.passes
  (self : lock.Tally) (i : Std.Usize) (poly : Slice (Array Std.U32 9#usize)) :
  Result Bool
  := do
  let i1 ← i - 1#usize
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      lock.Ballot)) self.ballots i1
  match o with
  | none => ok false
  | some ballot =>
    let i2 ← lift (UScalar.cast .U8 i)
    let a ← lock.value_at poly i
    let v ← label.check self.dig self.lock i2 a
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 ballot.check v

/-- [freshet::lock::{freshet::lock::Tally}::fits]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.impl.fits
  (self : lock.Tally) (i : Std.Usize) : Result (Bool × lock.Tally) := do
  let i1 ← i - 1#usize
  let b ← Array.index_usize self.present i1
  if b
  then
    let i2 ← i - 1#usize
    let b1 ← Array.index_usize self.judged i2
    if b1
    then
      let i3 ← i - 1#usize
      let b2 ← Array.index_usize self.fits i3
      ok (b2, self)
    else
      let b2 ← alloc.vec.Vec.is_empty Global self.opened
      if b2
      then
        let i3 ← i - 1#usize
        let b3 ← Array.index_usize self.fits i3
        ok (b3, self)
      else
        let s := alloc.vec.Vec.deref self.opened
        let b3 ← lock.Tally.passes self i s
        let i3 ← i - 1#usize
        let a ← Array.update self.fits i3 b3
        let i4 ← i - 1#usize
        let a1 ← Array.update self.judged i4 true
        let i5 ← i - 1#usize
        let b4 ← Array.index_usize a i5
        ok (b4, { self with fits := a, judged := a1 })
  else
    let i2 ← i - 1#usize
    let b1 ← Array.index_usize self.fits i2
    ok (b1, self)

/-- [freshet::lock::members]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.members_loop.body
  (set : Array Bool 200#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let b ← Array.index_usize set x
    if b
    then
      let i ← lift (UScalar.cast .U32 x)
      let i1 ← i + 1#u32
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [freshet::lock::members]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.members_loop
  (iter : core.ops.range.Range Std.Usize) (set : Array Bool 200#usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => lock.members_loop.body set iter1 out1)
    (iter, out)

/-- [freshet::lock::members]:
    Source: 'freshet/src/lock.rs' -/
@[reducible]
def _root_.freshet.lock.members
  (set : Array Bool 200#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  lock.members_loop { start := 0#usize, «end» := n } set (alloc.vec.Vec.new
    Std.U32)

/-- [freshet::lock::{freshet::lock::Tally}::refuses]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.refuses
  (self : lock.Tally) (i : Std.Usize) (j : Std.Usize) : Result Bool := do
  let i1 ← i - 1#usize
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      lock.Ballot)) self.ballots i1
  let i2 ← j - 1#usize
  let o1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      lock.Ballot)) self.ballots i2
  match o with
  | none => ok false
  | some voter =>
    match o1 with
    | none => ok false
    | some other =>
      let s := alloc.vec.Vec.deref voter.spice
      let i3 ← lift (UScalar.cast .U8 i)
      let i4 ← lift (UScalar.cast .U8 j)
      let s1 := alloc.vec.Vec.deref other.row
      let a ← lock.value_at s1 i
      let tag ← label.tag self.dig self.lock s i3 i4 a
      let i5 ← j - 1#usize
      let i6 ← setting.TAG_LEN * i5
      let i7 ← setting.TAG_LEN * j
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          voter.tags { start := i6, «end» := i7 }
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) tag ()
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s2 s3

/-- [freshet::lock::{freshet::lock::Tally}::note]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.note
  (self : lock.Tally) (i : Std.Usize) (j : Std.Usize) : Result lock.Tally := do
  let verdict ← lock.Tally.refuses self i j
  let i1 ← i - 1#usize
  let (a, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array Bool
      200#usize)) self.rejects i1
  let i2 ← j - 1#usize
  let a1 ← Array.update a i2 verdict
  let v := index_mut_back a1
  ok { self with rejects := v }

/-- [freshet::lock::{freshet::lock::Tally}::compare]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.compare_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : lock.Tally) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lock.Tally)
    lock.Tally)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let i1 ← j - 1#usize
    let b ← Array.index_usize self.compared i1
    if b
    then
      let self1 ← lock.Tally.note self i j
      let self2 ← lock.Tally.note self1 j i
      ok (cont (iter1, self2))
    else ok (cont (iter1, self))

/-- [freshet::lock::{freshet::lock::Tally}::compare]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.compare_loop
  (iter : core.ops.range.Range Std.Usize) (self : lock.Tally) (i : Std.Usize) :
  Result lock.Tally
  := do
  loop
    (fun (iter1, self1) => lock.Tally.compare_loop.body i iter1 self1)
    (iter, self)

/-- [freshet::lock::{freshet::lock::Tally}::compare]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.compare
  (self : lock.Tally) (i : Std.Usize) : Result lock.Tally := do
  let i1 ← i - 1#usize
  let a ← Array.update self.compared i1 true
  let i2 := alloc.vec.Vec.len self.ballots
  let i3 ← i2 + 1#usize
  lock.Tally.compare_loop { start := 1#usize, «end» := i3 }
    { self with compared := a } i

/-- [freshet::lock::{freshet::lock::Tally}::compare_all]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.compare_all_loop0.body
  (n : Std.Usize) (self : lock.Tally) :
  Result (ControlFlow lock.Tally (Std.U8 × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec (Option lock.Ballot)) × (Array Bool 200#usize) ×
    (alloc.vec.Vec (Array Bool 200#usize)) × (Array Bool 200#usize) ×
    (alloc.vec.Vec (Array Std.U32 9#usize)) × (Array Bool 200#usize) × (Array
    Bool 200#usize) × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.rejects
  if i < n
  then
    let a := Array.repeat 200#usize false
    let v ← alloc.vec.Vec.push self.rejects a
    ok (cont { self with rejects := v })
  else
    ok (done (self.lock, self.dig, self.ballots, self.present, self.rejects,
      self.compared, self.opened, self.fits, self.judged, self.tests))

/-- [freshet::lock::{freshet::lock::Tally}::compare_all]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.compare_all_loop0
  (self : lock.Tally) (n : Std.Usize) :
  Result (Std.U8 × (Array Std.U8 64#usize) × (alloc.vec.Vec (Option
    lock.Ballot)) × (Array Bool 200#usize) × (alloc.vec.Vec (Array Bool
    200#usize)) × (Array Bool 200#usize) × (alloc.vec.Vec (Array Std.U32
    9#usize)) × (Array Bool 200#usize) × (Array Bool 200#usize) × Std.Usize)
  := do
  loop
    (fun self1 => lock.Tally.compare_all_loop0.body n self1)
    self

/-- [freshet::lock::{freshet::lock::Tally}::compare_all]: loop body 1:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.compare_all_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : lock.Tally) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lock.Tally)
    lock.Tally)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← i - 1#usize
    let b ← Array.index_usize self.present i1
    if b
    then
      let i2 ← i - 1#usize
      let b1 ← Array.index_usize self.compared i2
      if b1
      then ok (cont (iter1, self))
      else let self1 ← lock.Tally.compare self i
           ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [freshet::lock::{freshet::lock::Tally}::compare_all]: loop 1:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.compare_all_loop1
  (iter : core.ops.range.Range Std.Usize) (self : lock.Tally) :
  Result lock.Tally
  := do
  loop
    (fun (iter1, self1) => lock.Tally.compare_all_loop1.body iter1 self1)
    (iter, self)

/-- [freshet::lock::{freshet::lock::Tally}::compare_all]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.compare_all
  (self : lock.Tally) (n : Std.Usize) : Result lock.Tally := do
  let (i, a, v, a1, v1, a2, v2, a3, a4, i1) ←
    lock.Tally.compare_all_loop0 self n
  let i2 ← n + 1#usize
  lock.Tally.compare_all_loop1 { start := 1#usize, «end» := i2 }
    {
      lock := i,
      dig := a,
      ballots := v,
      present := a1,
      rejects := v1,
      compared := a2,
      opened := v2,
      fits := a3,
      judged := a4,
      tests := i1
    }

/-- [freshet::lock::{freshet::lock::Tally}::add_row]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.add_row_loop.body
  (weight : Std.U32) (ballot : lock.Ballot)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice (Array Std.U32 9#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    9#usize))) (Slice (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some e =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        9#usize)) ballot.row e
    let a1 ← Slice.index_usize sum e
    let a2 ← quorum_lock.field.scale_add a weight a1
    let s ← Slice.update sum e a2
    ok (cont (iter1, s))

/-- [freshet::lock::{freshet::lock::Tally}::add_row]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice (Array Std.U32 9#usize))
  (weight : Std.U32) (ballot : lock.Ballot) :
  Result (Slice (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, sum1) => lock.Tally.add_row_loop.body weight ballot iter1
      sum1)
    (iter, sum)

/-- [freshet::lock::{freshet::lock::Tally}::add_row]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.add_row
  (self : lock.Tally) (sum : Slice (Array Std.U32 9#usize)) (j : Std.U32)
  (weight : Std.U32) :
  Result (Slice (Array Std.U32 9#usize))
  := do
  let i ← lift (UScalar.cast .Usize j)
  let i1 ← i - 1#usize
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      lock.Ballot)) self.ballots i1
  match o with
  | none => ok sum
  | some ballot =>
    let i2 := Slice.len sum
    lock.Tally.add_row_loop { start := 0#usize, «end» := i2 } sum weight ballot

/-- [freshet::lock::{freshet::lock::Tally}::test]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.test_loop0.body
  (self : lock.Tally) (points : Slice Std.U32)
  (weights : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (poly : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done poly)
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut poly)
    let i ← Slice.index_usize points j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        weights j
    let s1 ← lock.Tally.add_row self s i i1
    let poly1 := deref_mut_back s1
    ok (cont (iter1, poly1))

/-- [freshet::lock::{freshet::lock::Tally}::test]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.test_loop0
  (iter : core.ops.range.Range Std.Usize) (self : lock.Tally)
  (points : Slice Std.U32) (weights : alloc.vec.Vec Std.U32)
  (poly : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, poly1) => lock.Tally.test_loop0.body self points weights iter1
      poly1)
    (iter, poly)

/-- [freshet::lock::{freshet::lock::Tally}::test]: loop body 1:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.test_loop1.body
  (self : lock.Tally) (poly : alloc.vec.Vec (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize) (passed : Array Bool 200#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    200#usize)) (Array Bool 200#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done passed)
  | some i =>
    let s := alloc.vec.Vec.deref poly
    let b ← lock.Tally.passes self i s
    let i1 ← i - 1#usize
    let a ← Array.update passed i1 b
    ok (cont (iter1, a))

/-- [freshet::lock::{freshet::lock::Tally}::test]: loop 1:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.test_loop1
  (iter : core.ops.range.Range Std.Usize) (self : lock.Tally)
  (poly : alloc.vec.Vec (Array Std.U32 9#usize))
  (passed : Array Bool 200#usize) :
  Result (Array Bool 200#usize)
  := do
  loop
    (fun (iter1, passed1) => lock.Tally.test_loop1.body self poly iter1
      passed1)
    (iter, passed)

/-- [freshet::lock::{freshet::lock::Tally}::test]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.test
  (self : lock.Tally) (setting1 : setting.Setting) (points : Slice Std.U32) :
  Result lock.Tally
  := do
  let weights ← setting.Setting.weights setting1 points 0#u32
  let i ← setting1.f + 1#usize
  let poly ←
    alloc.vec.from_elem (core.clone.CloneArray 9#usize core.clone.CloneU32)
      quorum_lock.field.ZERO i
  let i1 := Slice.len points
  let poly1 ←
    lock.Tally.test_loop0 { start := 0#usize, «end» := i1 } self points weights
      poly
  let passed := Array.repeat 200#usize false
  let i2 ← setting1.n + 1#usize
  let passed1 ←
    lock.Tally.test_loop1 { start := 1#usize, «end» := i2 } self poly1 passed
  let i3 ← self.tests + 1#usize
  let i4 ← quorum_lock.search.size passed1 setting1.n
  if i4 >= setting1.t
  then
    ok
      {
        self
          with
          opened := poly1, fits := passed1, judged := self.present, tests := i3
      }
  else ok { self with tests := i3 }

/-- [freshet::lock::{freshet::lock::Tally}::search]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.search_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32) (i7 : Std.Usize)
  (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (sets : alloc.vec.Vec (Array Bool 200#usize)) (self : lock.Tally)
  (k : Std.Usize) :
  Result (ControlFlow (lock.Tally × Std.Usize) lock.Tally)
  := do
  let i8 := alloc.vec.Vec.len sets
  if k < i8
  then
    let b ← alloc.vec.Vec.is_empty Global self.opened
    if b
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Bool
          200#usize)) sets k
      let v1 ← lock.members a1 i
      let s := alloc.vec.Vec.deref v1
      let self1 ←
        lock.Tally.test self
          {
            n := i,
            f := i1,
            t := i2,
            slots := i3,
            degree := i4,
            groups := i5,
            bits := i6,
            span := i7,
            nonce_second := a,
            inverses := v
          } s
      let k1 ← k + 1#usize
      ok (cont (self1, k1))
    else ok (done self)
  else ok (done self)

/-- [freshet::lock::{freshet::lock::Tally}::search]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.search_loop
  (self : lock.Tally) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.U32)
  (i7 : Std.Usize) (a : Array Std.I32 6#usize) (v : alloc.vec.Vec Std.U32)
  (sets : alloc.vec.Vec (Array Bool 200#usize)) (k : Std.Usize) :
  Result lock.Tally
  := do
  loop
    (fun (self1, k1) => lock.Tally.search_loop.body i i1 i2 i3 i4 i5 i6 i7 a v
      sets self1 k1)
    (self, k)

/-- [freshet::lock::{freshet::lock::Tally}::search]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.search
  (self : lock.Tally) (setting1 : setting.Setting) : Result lock.Tally := do
  let self1 ← lock.Tally.compare_all self setting1.n
  let s := alloc.vec.Vec.deref self1.rejects
  let i ← setting1.f / 2#usize
  let i1 ← i + 1#usize
  let sets ← quorum_lock.search.plan s self1.present setting1.t i1
  lock.Tally.search_loop self1 setting1.n setting1.f setting1.t setting1.slots
    setting1.degree setting1.groups setting1.bits setting1.span
    setting1.nonce_second setting1.inverses sets 0#usize

/-- [freshet::lock::{freshet::lock::Tally}::has]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.has (self : lock.Tally) (i : Std.Usize) : Result Bool := do
  if i >= 1#usize
  then
    let i1 := alloc.vec.Vec.len self.ballots
    if i <= i1
    then let i2 ← i - 1#usize
         Array.index_usize self.present i2
    else ok false
  else ok false

/-- [freshet::lock::{freshet::lock::Tally}::leading]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.leading_loop.body
  (self : lock.Tally) (setting1 : setting.Setting) (order : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (seen : Array Bool 200#usize)
  (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    200#usize) × (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some k =>
    let i := alloc.vec.Vec.len points
    if i < setting1.t
    then
      let i1 ← Slice.index_usize order k
      let b ← lock.Tally.has self i1
      if b
      then
        let i2 ← Slice.index_usize order k
        let i3 ← i2 - 1#usize
        let b1 ← Array.index_usize seen i3
        if b1
        then ok (cont (iter1, seen, points))
        else
          let i4 ← Slice.index_usize order k
          let i5 ← i4 - 1#usize
          let a ← Array.update seen i5 true
          let i6 ← Slice.index_usize order k
          let i7 ← lift (UScalar.cast .U32 i6)
          let points1 ← alloc.vec.Vec.push points i7
          ok (cont (iter1, a, points1))
      else ok (cont (iter1, seen, points))
    else ok (cont (iter1, seen, points))

/-- [freshet::lock::{freshet::lock::Tally}::leading]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.leading_loop
  (iter : core.ops.range.Range Std.Usize) (self : lock.Tally)
  (setting1 : setting.Setting) (order : Slice Std.Usize)
  (seen : Array Bool 200#usize) (points : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, seen1, points1) => lock.Tally.leading_loop.body self setting1
      order iter1 seen1 points1)
    (iter, seen, points)

/-- [freshet::lock::{freshet::lock::Tally}::leading]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.leading
  (self : lock.Tally) (setting1 : setting.Setting) (order : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let seen := Array.repeat 200#usize false
  let i := Slice.len order
  lock.Tally.leading_loop { start := 0#usize, «end» := i } self setting1 order
    seen (alloc.vec.Vec.new Std.U32)

/-- [freshet::lock::{freshet::lock::Tally}::open]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.open
  (self : lock.Tally) (setting1 : setting.Setting) (order : Slice Std.Usize) :
  Result ((Option (Slice (Array Std.U32 9#usize))) × lock.Tally)
  := do
  let b ← lock.Tally.serves self setting1
  if b
  then
    let b1 ← alloc.vec.Vec.is_empty Global self.opened
    let self1 ←
      if b1
      then
        do
        let i ← quorum_lock.search.size self.present setting1.n
        if i >= setting1.t
        then
          let points ← lock.Tally.leading self setting1 order
          let i1 := alloc.vec.Vec.len points
          let self2 ←
            if i1 = setting1.t
            then
              do
              let b2 ← alloc.vec.Vec.is_empty Global self.rejects
              if b2
              then
                let s := alloc.vec.Vec.deref points
                lock.Tally.test self setting1 s
              else ok self
            else ok self
          let b2 ← alloc.vec.Vec.is_empty Global self2.opened
          if b2
          then lock.Tally.search self2 setting1
          else ok self2
        else ok self
      else ok self
    let b2 ← alloc.vec.Vec.is_empty Global self1.opened
    if b2
    then ok (none, self1)
    else let s := alloc.vec.Vec.deref self1.opened
         ok (some s, self1)
  else ok (none, self)

/-- [freshet::lock::{impl core::clone::Clone for freshet::lock::Ballot}::clone]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Ballot.Insts.CoreCloneClone.clone
  (self : lock.Ballot) : Result lock.Ballot := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.check
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.spice
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize
      core.clone.CloneU32) self.row
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.tags
  ok { check := v, spice := v1, row := v2, tags := v3 }

/-- Trait implementation: [freshet::lock::{impl core::clone::Clone for freshet::lock::Ballot}]
    Source: 'freshet/src/lock.rs' -/
@[reducible]
def _root_.freshet.lock.Ballot.Insts.CoreCloneClone : core.clone.Clone lock.Ballot := {
  clone := lock.Ballot.Insts.CoreCloneClone.clone
}

/-- [freshet::lock::{freshet::lock::Tally}::rejecters]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.rejecters_loop.body
  (v : alloc.vec.Vec (Array Bool 200#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Bool
        200#usize)) v i
    let i1 ← j - 1#usize
    let b ← Array.index_usize a i1
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [freshet::lock::{freshet::lock::Tally}::rejecters]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.rejecters_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Bool 200#usize)) (j : Std.Usize)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => lock.Tally.rejecters_loop.body v j iter1 count1)
    (iter, count)

/-- [freshet::lock::{freshet::lock::Tally}::rejecters]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.rejecters
  (self : lock.Tally) (j : Std.Usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.rejects
  lock.Tally.rejecters_loop { start := 0#usize, «end» := i } self.rejects j
    0#usize

/-- [freshet::lock::{freshet::lock::Tally}::false_rows]: loop body 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop_body]
def _root_.freshet.lock.Tally.false_rows_loop.body
  (self : lock.Tally) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← lock.Tally.rejecters self j
    if i1 > i
    then let out1 ← alloc.vec.Vec.push out j
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [freshet::lock::{freshet::lock::Tally}::false_rows]: loop 0:
    Source: 'freshet/src/lock.rs' -/
@[rust_loop]
def _root_.freshet.lock.Tally.false_rows_loop
  (iter : core.ops.range.Range Std.Usize) (self : lock.Tally) (i : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => lock.Tally.false_rows_loop.body self i iter1 out1)
    (iter, out)

/-- [freshet::lock::{freshet::lock::Tally}::false_rows]:
    Source: 'freshet/src/lock.rs' -/
def _root_.freshet.lock.Tally.false_rows
  (self : lock.Tally) (setting1 : setting.Setting) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let b ← lock.Tally.serves self setting1
  if b
  then
    let i ← setting1.n + 1#usize
    lock.Tally.false_rows_loop { start := 1#usize, «end» := i } self 
      setting1.f (alloc.vec.Vec.new Std.Usize)
  else ok (alloc.vec.Vec.new Std.Usize)

end freshet
