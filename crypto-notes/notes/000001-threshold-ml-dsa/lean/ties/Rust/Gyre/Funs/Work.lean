-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Check
import Rust.Gyre.Funs.Circuit
import Rust.Gyre.Funs.Field
import Rust.Gyre.Funs.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::work::{gyre::work::Work}::fresh_key]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.Work.fresh_key (self : work.Work) : Result (Option field.Shares) := do
  match self.keygen with
  | none => ok none
  | some run =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.live 0#usize
    if b
    then
      let key ← circuit.Keygen.ready run
      let v := key.s1
      let i := alloc.vec.Vec.len v
      let i1 ← 16#usize + i
      let v1 := key.s2
      let i2 := alloc.vec.Vec.len v1
      let i3 ← i1 + i2
      let out ← field.Shares.with_room i3
      let v2 := key.rho
      let s := alloc.vec.Vec.deref v2
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
      let s1 := alloc.vec.Vec.deref v
      let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v3 s1
      let s2 := alloc.vec.Vec.deref v1
      let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v4 s2
      ok (some v5)
    else ok none

/-- [gyre::work::{gyre::work::Work}::ready]: loop body 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop_body]
def _root_.gyre.work.Work.ready_loop.body
  (v : alloc.vec.Vec circuit.Attempt) (v1 : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec circuit.Ready) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    circuit.Ready)) (alloc.vec.Vec circuit.Ready))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v1 a
    if b
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          circuit.Attempt) v a
      let r ← circuit.Attempt.impl.ready a1
      let out1 ← alloc.vec.Vec.push out r
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [gyre::work::{gyre::work::Work}::ready]: loop 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop]
def _root_.gyre.work.Work.ready_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Attempt)
  (v1 : alloc.vec.Vec Bool) (out : alloc.vec.Vec circuit.Ready) :
  Result (alloc.vec.Vec circuit.Ready)
  := do
  loop
    (fun (iter1, out1) => work.Work.ready_loop.body v v1 iter1 out1)
    (iter, out)

/-- [gyre::work::{gyre::work::Work}::ready]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.Work.ready
  (self : work.Work) : Result (alloc.vec.Vec circuit.Ready) := do
  let i := alloc.vec.Vec.len self.attempts
  work.Work.ready_loop { start := 0#usize, «end» := i } self.attempts 
    self.live (alloc.vec.Vec.new circuit.Ready)

/-- [gyre::work::{gyre::work::Work}::take_one]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.Work.take_one
  (self : work.Work) (task1 : task.Task) (a : Std.Usize)
  (opened : Slice Std.U32) :
  Result (Bool × work.Work)
  := do
  match self.keygen with
  | none =>
    match task1.sharing with
    | none => ok (false, self)
    | some sharing =>
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          circuit.Attempt) self.attempts a
      let (b, a2) ← circuit.Attempt.take a1 sharing.key.stock.a opened
      let v := index_mut_back a2
      ok (b, { self with attempts := v })
  | some run =>
    let (b, run1) ← circuit.Keygen.take run opened
    ok (b, { self with keygen := (some run1) })

/-- [gyre::work::{gyre::work::Work}::take]: loop body 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop_body]
def _root_.gyre.work.Work.take_loop.body
  (task1 : task.Task) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec circuit.Attempt) (v1 : alloc.vec.Vec Bool)
  (o : Option circuit.Keygen) (v2 : alloc.vec.Vec circuit.Round)
  (c : check.Claims) («at» : Std.Usize) (k : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec circuit.Attempt) × (alloc.vec.Vec Bool) × (Option
    circuit.Keygen) × (alloc.vec.Vec circuit.Round) × check.Claims × Std.Usize
    × Std.Usize) (Std.Usize × (alloc.vec.Vec circuit.Attempt) × (alloc.vec.Vec
    Bool) × (Option circuit.Keygen) × check.Claims))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (i, v, v1, o, c))
  | some a =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v1 a
    if b
    then
      let r ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          circuit.Round) v2 k
      let size ← circuit.Round.opens r
      let r1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          circuit.Round) v2 k
      let c1 ← check.Claims.add c r1 opened «at»
      let i1 ← «at» + size
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) opened
          { start := «at», «end» := i1 }
      let (b1, self) ←
        work.Work.take_one
          {
            taken := i,
            attempts := v,
            live := v1,
            keygen := o,
            asked := v2,
            claims := c1
          } task1 a s
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.live a
      let at1 ← «at» + size
      let k1 ← k + 1#usize
      let v3 := index_mut_back b1
      ok (cont (iter1, self.taken, self.attempts, v3, self.keygen, self.asked,
        self.claims, at1, k1))
    else ok (cont (iter1, i, v, v1, o, v2, c, «at», k))

/-- [gyre::work::{gyre::work::Work}::take]: loop 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop]
def _root_.gyre.work.Work.take_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec circuit.Attempt) (v1 : alloc.vec.Vec Bool)
  (o : Option circuit.Keygen) (v2 : alloc.vec.Vec circuit.Round)
  (c : check.Claims) (task1 : task.Task) (opened : Slice Std.U32)
  («at» : Std.Usize) (k : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec circuit.Attempt) × (alloc.vec.Vec Bool) ×
    (Option circuit.Keygen) × check.Claims)
  := do
  loop
    (fun (iter1, i1, v3, v4, o1, v5, c1, at1, k1) => work.Work.take_loop.body
      task1 opened iter1 i1 v3 v4 o1 v5 c1 at1 k1)
    (iter, i, v, v1, o, v2, c, «at», k)

/-- [gyre::work::{gyre::work::Work}::take]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.Work.take
  (self : work.Work) (task1 : task.Task) (opened : Slice Std.U32) :
  Result work.Work
  := do
  let i := alloc.vec.Vec.len self.live
  let (i1, v, v1, o, c) ←
    work.Work.take_loop { start := 0#usize, «end» := i } self.taken
      self.attempts self.live self.keygen self.asked self.claims task1 opened
      0#usize 0#usize
  let i2 ← i1 + 1#usize
  ok
    {
      taken := i2,
      attempts := v,
      live := v1,
      keygen := o,
      asked := (alloc.vec.Vec.new circuit.Round),
      claims := c
    }

/-- [gyre::work::{gyre::work::Work}::ask]: loop body 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop_body]
def _root_.gyre.work.Work.ask_loop0.body
  (v : alloc.vec.Vec circuit.Attempt) (v1 : alloc.vec.Vec Bool)
  (o : Option circuit.Keygen) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec circuit.Round) (size : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    circuit.Round) × Std.Usize) ((alloc.vec.Vec circuit.Round) × Std.Usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (v2, size))
  | some a =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v1 a
    if b
    then
      let round ←
        match o with
        | none =>
          do
          let a1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              circuit.Attempt) v a
          circuit.Attempt.ask a1
        | some run => circuit.Keygen.ask run
      let i ← circuit.Round.opens round
      let size1 ← size + i
      let v3 ← alloc.vec.Vec.push v2 round
      ok (cont (iter1, v3, size1))
    else ok (cont (iter1, v2, size))

/-- [gyre::work::{gyre::work::Work}::ask]: loop 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop]
def _root_.gyre.work.Work.ask_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Attempt)
  (v1 : alloc.vec.Vec Bool) (o : Option circuit.Keygen)
  (v2 : alloc.vec.Vec circuit.Round) (size : Std.Usize) :
  Result ((alloc.vec.Vec circuit.Round) × Std.Usize)
  := do
  loop
    (fun (iter1, v3, size1) => work.Work.ask_loop0.body v v1 o iter1 v3 size1)
    (iter, v2, size)

/-- [gyre::work::{gyre::work::Work}::ask]: loop body 2:
    Source: 'gyre/src/work.rs' -/
@[rust_loop_body]
def _root_.gyre.work.Work.ask_loop1_loop0.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  («local» : field.Shares) (s : field.Shares) (s1 : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares × field.Shares) field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «local»)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s i
    let i3 ← mldsa.ring.mul i1 i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s1 i
    let i5 ← mldsa.ring.sub i3 i4
    let v1 ← alloc.vec.Vec.push «local» i5
    ok (cont (iter1, v1, s, s1))

/-- [gyre::work::{gyre::work::Work}::ask]: loop 2:
    Source: 'gyre/src/work.rs' -/
@[rust_loop]
def _root_.gyre.work.Work.ask_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) («local» : field.Shares)
  (v : alloc.vec.Vec Std.U32) (s : field.Shares) (s1 : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, local1, s2, s3) => work.Work.ask_loop1_loop0.body v iter1
      local1 s2 s3)
    (iter, «local», s, s1)

/-- [gyre::work::{gyre::work::Work}::ask]: loop body 1:
    Source: 'gyre/src/work.rs' -/
@[rust_loop_body]
def _root_.gyre.work.Work.ask_loop1.body
  (v : alloc.vec.Vec circuit.Round) (iter : core.ops.range.Range Std.Usize)
  («local» : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «local»)
  | some k =>
    let round ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Round)
        v k
    let v1 := round.x
    let i := alloc.vec.Vec.len v1
    let local1 ←
      work.Work.ask_loop1_loop0 { start := 0#usize, «end» := i } «local» v1
        round.y round.l
    let s := alloc.vec.Vec.deref round.plain
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 local1 s
    ok (cont (iter1, v2))

/-- [gyre::work::{gyre::work::Work}::ask]: loop 1:
    Source: 'gyre/src/work.rs' -/
@[rust_loop]
def _root_.gyre.work.Work.ask_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec circuit.Round)
  («local» : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, local1) => work.Work.ask_loop1.body v iter1 local1)
    (iter, «local»)

/-- [gyre::work::{gyre::work::Work}::ask]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.Work.ask (self : work.Work) : Result (field.Shares × work.Work) := do
  let i := alloc.vec.Vec.len self.live
  let (v, size) ←
    work.Work.ask_loop0 { start := 0#usize, «end» := i } self.attempts
      self.live self.keygen (alloc.vec.Vec.new circuit.Round) 0#usize
  let «local» ← field.Shares.with_room size
  let i1 := alloc.vec.Vec.len v
  let local1 ← work.Work.ask_loop1 { start := 0#usize, «end» := i1 } v «local»
  ok (local1, { self with asked := v })

/-- [gyre::work::{gyre::work::Work}::live]: loop body 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop_body]
def _root_.gyre.work.Work.impl.live_loop.body
  (v : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some a =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v a
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [gyre::work::{gyre::work::Work}::live]: loop 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop]
def _root_.gyre.work.Work.impl.live_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => work.Work.impl.live_loop.body v iter1 count1)
    (iter, count)

/-- [gyre::work::{gyre::work::Work}::live]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.Work.impl.live (self : work.Work) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.live
  work.Work.impl.live_loop { start := 0#usize, «end» := i } self.live 0#usize

/-- [gyre::work::{gyre::work::Work}::taken]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.Work.impl.taken (self : work.Work) : Result Std.Usize := do
  ok self.taken

/-- [gyre::work::rounds]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.rounds (kind : task.Kind) : Result Std.Usize := do
  match kind with
  | task.Kind.Keygen => ok circuit.KEY_ROUNDS
  | task.Kind.Sign => ok circuit.ATTEMPT_ROUNDS
  | task.Kind.Reshare => ok 0#usize

/-- [gyre::work::{gyre::work::Work}::new]: loop body 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop_body]
def _root_.gyre.work.Work.new_loop.body
  (f : circuit.Form) (fresh : Slice Std.U32) («at» : Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (list : alloc.vec.Vec circuit.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    circuit.Attempt)) (alloc.vec.Vec circuit.Attempt))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some a =>
    let i ← a * size
    let «from» ← «at» + i
    let i1 ← «from» + size
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) fresh { start := «from», «end» := i1 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let a1 ← circuit.Attempt.new f v
    let list1 ← alloc.vec.Vec.push list a1
    ok (cont (iter1, list1))

/-- [gyre::work::{gyre::work::Work}::new]: loop 0:
    Source: 'gyre/src/work.rs' -/
@[rust_loop]
def _root_.gyre.work.Work.new_loop
  (iter : core.ops.range.Range Std.Usize) (f : circuit.Form)
  (fresh : Slice Std.U32) («at» : Std.Usize) (size : Std.Usize)
  (list : alloc.vec.Vec circuit.Attempt) :
  Result (alloc.vec.Vec circuit.Attempt)
  := do
  loop
    (fun (iter1, list1) => work.Work.new_loop.body f fresh «at» size iter1
      list1)
    (iter, list)

/-- [gyre::work::{gyre::work::Work}::new]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.Work.new
  (task1 : task.Task) (attempts : Std.Usize) (fresh : Slice Std.U32)
  («at» : Std.Usize) :
  Result work.Work
  := do
  let size ← circuit.attempt_values task1.form
  let list := alloc.vec.Vec.with_capacity circuit.Attempt attempts
  let list1 ←
    work.Work.new_loop { start := 0#usize, «end» := attempts } task1.form fresh
      «at» size list
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq task1.kind task.Kind.Keygen
  let keygen ←
    if b
    then
      do
      let i ← task.Task.work_values task1
      let i1 ← «at» + i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) fresh
          { start := «at», «end» := i1 }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      let k ← circuit.Keygen.new v
      ok (some k)
    else ok none
  let b1 ← task.Kind.Insts.CoreCmpPartialEqKind.eq task1.kind task.Kind.Keygen
  let circuits ← if b1
                 then ok 1#usize
                 else ok attempts
  let i ← size + circuit.N2
  let i1 ← circuits * i
  let claims ← check.Claims.with_room i1
  let v ← alloc.vec.from_elem core.clone.CloneBool true circuits
  ok
    {
      taken := 0#usize,
      attempts := list1,
      live := v,
      keygen,
      asked := (alloc.vec.Vec.new circuit.Round),
      claims
    }

/-- [gyre::work::opens]:
    Source: 'gyre/src/work.rs' -/
def _root_.gyre.work.opens (task1 : task.Task) (taken : Std.Usize) : Result Std.Usize := do
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq task1.kind task.Kind.Keygen
  if b
  then circuit.Keygen.opens taken
  else circuit.Attempt.opens task1.form taken

end gyre
