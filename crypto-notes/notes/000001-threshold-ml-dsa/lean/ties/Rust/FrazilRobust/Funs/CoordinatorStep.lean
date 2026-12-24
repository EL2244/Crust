-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.Coordinator
import Rust.FrazilRobust.Funs.CoordinatorRun
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.Story
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::coordinator::after::rank]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.rank
  (set : Std.U32) (j : Std.Usize) : Result Std.Usize := do
  let i ← 1#u32 <<< j
  let i1 ← i - 1#u32
  let i2 ← lift (set &&& i1)
  let i3 ← core.num.U32.count_ones i2
  ok (UScalar.cast .Usize i3)

/-- [frazil_robust::coordinator::after::put_first]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.put_first
  (owed : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))) (kind : Std.U8)
  (body : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (kind, body) ] : Array
      (Std.U8 × (alloc.vec.Vec Std.U8)) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (ret1, _) ← alloc.vec.Vec.append Global ret owed
  ok ret1

/-- [frazil_robust::coordinator::after::call]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.call
  (run : coordinator.run.Run) (q : story.Quarrel) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if q.height > 0#usize
  then
    let i ← lift (UScalar.cast .U8 q.height)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let s1 ← lift (Array.to_slice q.dl)
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) run.signers j
    let i1 ← q.height - 1#usize
    let (_, a) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec seed_engine.k.K) × (Array Std.U8 64#usize))) 
        s2.terms i1
    let s3 ← lift (Array.to_slice a)
    coordinator.body run.coin s s1 s3
  else
    let s ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
    let s1 ← lift (Array.to_slice q.dl)
    let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    coordinator.body run.coin s s1 s2

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::dispute]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.dispute_loop0.body
  (s : story.Story) (a : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v2 : alloc.vec.Vec frazil.view.Picked)
  (v3 : alloc.vec.Vec coordinator.run.Signer) (i : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i1 : Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (bunches : alloc.vec.Vec story.Bunch)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done all)
  | some j =>
    let s1 := alloc.vec.Vec.deref bunches
    let o2 ←
      coordinator.run.Run.open
        {
          story := s,
          mu := a,
          coin := n,
          positions := v,
          digests := v1,
          picks := v2,
          signers := v3,
          missed := i,
          shown := o,
          cut := i1,
          e := v4
        } s1 j
    let all1 ← story.Open.put o2 all
    ok (cont (iter1, all1))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::dispute]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.dispute_loop0
  (iter : core.ops.range.Range Std.Usize) (s : story.Story)
  (a : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v2 : alloc.vec.Vec frazil.view.Picked)
  (v3 : alloc.vec.Vec coordinator.run.Signer) (i : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i1 : Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec Std.U8)
  (bunches : alloc.vec.Vec story.Bunch) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => coordinator.after.Coordinator.dispute_loop0.body s a
      n v v1 v2 v3 i o i1 v4 bunches iter1 all1)
    (iter, all)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::dispute]: loop body 1:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.dispute_loop1.body
  (s : story.Story) (a : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v2 : alloc.vec.Vec frazil.view.Picked)
  (v3 : alloc.vec.Vec coordinator.run.Signer) (i : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i1 : Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (height : Std.Usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (bodies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done bodies)
  | some j =>
    let v5 ←
      coordinator.after.call
        {
          story := s,
          mu := a,
          coin := n,
          positions := v,
          digests := v1,
          picks := v2,
          signers := v3,
          missed := i,
          shown := o,
          cut := i1,
          e := v4
        } { d := a1, height, dl := a2 } j
    let bodies1 ← alloc.vec.Vec.push bodies v5
    ok (cont (iter1, bodies1))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::dispute]: loop 1:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.dispute_loop1
  (iter : core.ops.range.Range Std.Usize) (s : story.Story)
  (a : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v2 : alloc.vec.Vec frazil.view.Picked)
  (v3 : alloc.vec.Vec coordinator.run.Signer) (i : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i1 : Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (height : Std.Usize)
  (bodies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, bodies1) => coordinator.after.Coordinator.dispute_loop1.body s
      a n v v1 v2 v3 i o i1 v4 height a1 a2 iter1 bodies1)
    (iter, bodies)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::dispute]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.dispute
  (self : coordinator.Coordinator) (run : coordinator.run.Run) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let height ← coordinator.run.Run.opened run
  let bunches ← story.Story.bunches run.story self.group height
  let i := alloc.vec.Vec.len run.signers
  let all ←
    coordinator.after.Coordinator.dispute_loop0
      { start := 0#usize, «end» := i } run.story run.mu run.coin run.positions
      run.digests run.picks run.signers run.missed run.shown run.cut 
      run.e (alloc.vec.Vec.new Std.U8) bunches
  let a ← story.Story.d run.story
  let s := alloc.vec.Vec.deref all
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let a1 ← seed_engine.hash.digest (Rust.toStr "frazil-robust/open") s1
  let i1 := alloc.vec.Vec.len run.signers
  let bodies ←
    coordinator.after.Coordinator.dispute_loop1
      { start := 0#usize, «end» := i1 } run.story run.mu run.coin run.positions
      run.digests run.picks run.signers run.missed run.shown run.cut 
      run.e height (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) a a1
  let i2 := alloc.vec.Vec.len run.positions
  let self1 ← coordinator.run.Coordinator.end self run i2
  let i3 ← self1.counts.disputes + 1#u64
  let s2 := alloc.vec.Vec.deref bodies
  coordinator.Coordinator.send
    { self1 with counts := { self1.counts with disputes := i3 } }
    (coordinator.Job.After run (coordinator.after.Stage.Dispute
    { d := a, height, dl := a1 })) run.story.signers letter.DISPUTE s2

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::go_on]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.go_on
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (masks : Std.Usize) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let all := alloc.vec.Vec.len run.positions
  let named := alloc.vec.Vec.len run.picks
  let sums ← coordinator.run.Run.numbers run masks
  let s := alloc.vec.Vec.deref sums
  let reply ← coordinator.run.Run.reply run s
  let i ← coordinator.run.Run.opened run
  if i = all
  then
    let self1 ← coordinator.run.Coordinator.end self run all
    let b ← coordinator.Blame.Insts.CoreDefaultDefault.default
    coordinator.run.Coordinator.dismiss self1 run b
  else
    let b ← alloc.vec.Vec.is_empty Global run.story.steps
    let shown ←
      if b
      then alloc.vec.CloneVec.clone core.clone.CloneU8 reply
      else alloc.vec.CloneVec.clone core.clone.CloneU8 run.story.shown
    let i1 ←
      if masks > 0#usize
      then ok self.schedule.ahead
      else ok self.schedule.width
    let i2 ← all - named
    let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let s1 := alloc.vec.Vec.deref shown
    let (picks, challenges) ←
      coordinator.run.Coordinator.picks self run s1 count
    let i3 := alloc.vec.Vec.len picks
    if i3 != count
    then coordinator.after.Coordinator.dispute self run
    else
      let a ← story.Story.d run.story
      let s2 := alloc.vec.Vec.deref challenges
      let s3 := alloc.vec.Vec.deref reply
      let d ← frazil.view.step a count s2 s3
      let s4 := alloc.vec.Vec.deref sums
      let run1 ←
        coordinator.run.Run.note run { d, masked := count, released := masks }
          picks s4 shown
      let i4 ← lift (UScalar.cast .U8 count)
      let s5 ← lift (Array.to_slice (Array.make 1#usize [ i4 ]))
      let s6 := alloc.vec.Vec.deref reply
      let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let next ← coordinator.body run1.coin s5 s6 s7
      let s8 ← lift (Array.to_slice (Array.make 1#usize [ next ]))
      coordinator.Coordinator.send self (coordinator.Job.List run1)
        run1.story.signers letter.NEXT s8

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::showings]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.showings_loop.body
  (run : coordinator.run.Run) (rest : Slice Std.U8)
  (all : alloc.vec.Vec Std.Usize) («at» : Array Std.U8 1#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← lift (Array.to_slice «at»)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let i2 ← coordinator.after.rank run.story.signers i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) run.signers i2
    let s2 := alloc.vec.Vec.deref s1.accept
    let v ← coordinator.body run.coin s s2 rest
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::showings]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.showings_loop
  (iter : core.ops.range.Range Std.Usize) (run : coordinator.run.Run)
  (rest : Slice Std.U8) (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Array Std.U8 1#usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.after.Coordinator.showings_loop.body run
      rest all «at» iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::showings]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.showings
  (run : coordinator.run.Run) («to» : Std.U32) (rest : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let all ← seed_engine.program.members «to»
  let i ← coordinator.run.Run.opened run
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← i1 - 1#u8
  let i3 := alloc.vec.Vec.len all
  coordinator.after.Coordinator.showings_loop { start := 0#usize, «end» := i3 }
    run rest all (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    (Array.make 1#usize [ i2 ])

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::lanes_with]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.lanes_with
  (self : coordinator.Coordinator) (run : coordinator.run.Run) («to» : Std.U32)
  (places : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (blame : coordinator.Blame)
  :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let a ← story.Story.d run.story
  let s ← lift (Array.to_slice a)
  let (a1, self1) ← coordinator.Coordinator.draw self s
  let late ←
    ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a1
  let s1 ← lift (Array.to_slice late)
  let bodies ← coordinator.after.Coordinator.showings run «to» s1
  let sums ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      seed_engine.fq.F.Insts.CoreCloneClone) (alloc.vec.Vec.new
      seed_engine.fq.F) self1.terms.n
  let s2 := alloc.vec.Vec.deref bodies
  coordinator.Coordinator.send self1 (coordinator.Job.After run
    (coordinator.after.Stage.Lanes { late, sums, places, blame })) «to»
    letter.LANES s2

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::lanes]: loop body 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.after.Coordinator.lanes_loop.body
  (all : alloc.vec.Vec Std.Usize)
  (bodies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) v i1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) bodies i
    let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v2
    let v4 ← coordinator.after.put_first v1 letter.LANES v3
    let v5 := index_mut_back v4
    ok (cont (iter1, v5))

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::lanes]: loop 0:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.after.Coordinator.lanes_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (all : alloc.vec.Vec Std.Usize)
  (bodies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, v1) => coordinator.after.Coordinator.lanes_loop.body all
      bodies iter1 v1)
    (iter, v)

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::lanes]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.lanes
  (self : coordinator.Coordinator) (run : coordinator.run.Run) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let i ← coordinator.run.Run.torn run
  let (self1, next) ←
    if i = 0#u32
    then
      do
      let (next1, self2) ←
        coordinator.run.Coordinator.start self run.mu run.story.signers
      ok (self2, next1)
    else ok (self, none)
  match next with
  | none =>
    let b ← coordinator.Blame.Insts.CoreDefaultDefault.default
    coordinator.after.Coordinator.lanes_with self1 run run.story.signers
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)) b
  | some p =>
    let (next1, entry) := p
    let a ← story.Story.d run.story
    let s ← lift (Array.to_slice a)
    let (a1, self2) ← coordinator.Coordinator.draw self1 s
    let late ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a1
    let all ← seed_engine.program.members run.story.signers
    let sums ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec
        seed_engine.fq.F.Insts.CoreCloneClone) (alloc.vec.Vec.new
        seed_engine.fq.F) self2.terms.n
    let s1 ← lift (Array.to_slice late)
    let bodies ←
      coordinator.after.Coordinator.showings run run.story.signers s1
    let i1 := alloc.vec.Vec.len all
    let v ←
      coordinator.after.Coordinator.lanes_loop
        { start := 0#usize, «end» := i1 } self2.owed all bodies
    let b ← coordinator.Blame.Insts.CoreDefaultDefault.default
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ entry ]))
    coordinator.Coordinator.send
      {
        self2
          with
          owed := v,
          beside :=
            (some (next1, alloc.vec.Vec.new (Option (alloc.vec.Vec Std.U8))))
      } (coordinator.Job.After run (coordinator.after.Stage.Lanes
      {
        late,
        sums,
        places := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
        blame := b
      })) run.story.signers letter.LIST s2

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::refuse]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.refuse_loop.body
  (after : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8))))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) self.owed j
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.U8 × (alloc.vec.Vec Std.U8)))) after j
    let s := alloc.vec.Vec.deref v1
    let v2 ←
      alloc.vec.Vec.extend_from_slice (BuiltinClone (Std.U8 × (alloc.vec.Vec
        Std.U8))) v s
    let v3 := index_mut_back v2
    ok (cont (iter1, { self with owed := v3 }))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::refuse]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.refuse_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (after : alloc.vec.Vec (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.run.Coordinator.refuse_loop.body after
      iter1 self1)
    (iter, self)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::refuse]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.refuse
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (keep : Std.Usize) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let i ← self.counts.refused + 1#u64
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec (BuiltinClone (Std.U8 ×
      (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec.new (Std.U8 × (alloc.vec.Vec
      Std.U8))) self.group.profile.n
  let (before, v1) := core.mem.replace self.owed v
  let self1 ←
    coordinator.run.Coordinator.end
      { self with owed := v1, counts := { self.counts with refused := i } } run
      keep
  let (after, v2) := core.mem.replace self1.owed before
  let (out, self2) ←
    coordinator.after.Coordinator.lanes { self1 with owed := v2 } run
  let self3 ←
    coordinator.run.Coordinator.refuse_loop
      { start := 0#usize, «end» := self.group.profile.n } self2 after
  ok (out, self3)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::passed]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.passed
  (self : coordinator.Coordinator) (run : coordinator.run.Run) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let i ← coordinator.run.Run.opened run
  let «at» ← i - 1#usize
  let («name», _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (frazil.view.Name × frazil.view.Name)) run.positions «at»
  let run1 ← coordinator.run.Coordinator.sum_of self «name» run
  let i1 ← self.counts.passed + 1#u64
  let o ←
    coordinator.run.Coordinator.signed_by
      { self with counts := { self.counts with passed := i1 } } run1
  match o with
  | none =>
    let i2 ← «at» + 1#usize
    coordinator.run.Coordinator.refuse
      { self with counts := { self.counts with passed := i1 } } run1 i2
  | some signature =>
    let self1 ←
      coordinator.run.Coordinator.show
        { self with counts := { self.counts with passed := i1 } } run1 «at»
    let self2 ← coordinator.run.Coordinator.erase self1 run1
    let i2 ← «at» + 1#usize
    let self3 ← coordinator.run.Coordinator.end self2 run1 i2
    let (l, self4) ← coordinator.Coordinator.rest { self3 with task := none }
    ok (coordinator.Turn.Signed signature l, self4)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::step]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.step
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let (r, run1) ← coordinator.run.Run.read run self.group.profile got
  match r with
  | core.result.Result.Ok «at» =>
    let (masks, bodies) ← coordinator.run.Run.last run1
    let i ← lift (UScalar.cast .U64 masks)
    let i1 ← self.counts.masked + i
    let i2 ← lift (UScalar.cast .U64 bodies)
    let i3 ← self.counts.bodies + i2
    let (self1, run2, «end») ←
      if bodies > 0#usize
      then
        do
        let (end1, self2, run3) ←
          coordinator.run.Coordinator.open
            {
              self
                with
                counts := { self.counts with masked := i1, bodies := i3 }
            } run1 got «at»
        ok (self2, run3, end1)
      else
        ok
          ({
             self
               with
               counts := { self.counts with masked := i1, bodies := i3 }
           }, run1, coordinator.run.End.Refused)
    match «end» with
    | coordinator.run.End.Refused =>
      coordinator.run.Coordinator.go_on self1 run2 masks
    | coordinator.run.End.Missed =>
      coordinator.after.Coordinator.dispute self1 run2
    | coordinator.run.End.Passed =>
      coordinator.run.Coordinator.passed self1 run2
  | core.result.Result.Err blame =>
    let i := alloc.vec.Vec.len run1.positions
    let self1 ← coordinator.run.Coordinator.end self run1 i
    coordinator.run.Coordinator.dismiss self1 run1 blame

end frazil_robust
