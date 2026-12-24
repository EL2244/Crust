-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Audit
import Rust.FrazilRobust.Funs.Certificate
import Rust.FrazilRobust.Funs.Coordinator
import Rust.FrazilRobust.Funs.CoordinatorAfter
import Rust.FrazilRobust.Funs.CoordinatorRun
import Rust.FrazilRobust.Funs.CoordinatorStep
import Rust.FrazilRobust.Funs.CoordinatorTrial
import Rust.FrazilRobust.Funs.CoreSrcOption
import Rust.FrazilRobust.Funs.Holder
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.Party
import Rust.FrazilRobust.Funs.Stock
import Rust.FrazilRobust.Funs.Story
import Rust.FrazilRobust.Funs.Watch
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::sketched]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.sketched
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (q : story.Quarrel) (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let bunches ← story.Story.bunches run.story self.group q.height
  let s := alloc.vec.Vec.deref bunches
  let a ← story.counts s
  let i ← Array.index_usize a 1#usize
  let i1 ← lift (UScalar.cast_fromBool .Usize (i > 0#usize))
  let rings ← 1#usize + i1
  let s1 := alloc.vec.Vec.deref bunches
  let h ← coordinator.after.Coordinator.hear_all self (run, q, s1) rings got
  let i2 ← coordinator.Blame.any h.blame
  let (s2, pair) ←
    if i2 = 0#u32
    then
      do
      let v ← seed_engine.program.members run.story.signers
      let s3 := alloc.vec.Vec.deref v
      let pair1 ← coordinator.after.apart s3 rings got
      ok (run.story, pair1)
    else ok (run.story, none)
  let i3 ← coordinator.Blame.any h.blame
  if i3 = 0#u32
  then
    let b := core.option.Option.is_none pair
    if b
    then
      coordinator.trial.Coordinator.proved self h.inquiry
        (coordinator.trial.Then.Dispute { run with story := s2 }) h.accounts
    else
      let s3 := alloc.vec.Vec.deref h.inquiry.case
      let i4 ←
        coordinator.after.Coordinator.cut self s3 h.inquiry.shadows h.accounts
      match pair with
      | none =>
        coordinator.run.Coordinator.dismiss self
          { run with story := s2, cut := i4 } h.blame
      | some t =>
        let ((i5, i6), ring, values) := t
        let i7 ← lift (UScalar.cast .U8 i6)
        let i8 ← lift (UScalar.cast .U8 ring)
        let s4 ← lift (Array.to_slice (Array.make 2#usize [ i7, i8 ]))
        let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let v ← coordinator.body run.coin s4 s5 s6
        let i9 ← lift (UScalar.cast .U8 i5)
        let i10 ← lift (UScalar.cast .U8 ring)
        let s7 ← lift (Array.to_slice (Array.make 2#usize [ i9, i10 ]))
        let s8 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let s9 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let v1 ← coordinator.body run.coin s7 s8 s9
        let i11 ← 1#u32 <<< i5
        let i12 ← 1#u32 <<< i6
        let i13 ← lift (i11 ||| i12)
        let s10 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
        coordinator.Coordinator.send self (coordinator.Job.After
          { run with story := s2, cut := i4 } (coordinator.after.Stage.Signs q
          (i5, i6) ring values)) i13 letter.SKETCH s10
  else
    let s3 := alloc.vec.Vec.deref h.inquiry.case
    let i4 ←
      coordinator.after.Coordinator.cut self s3 h.inquiry.shadows h.accounts
    match pair with
    | none =>
      coordinator.run.Coordinator.dismiss self
        { run with story := s2, cut := i4 } h.blame
    | some t =>
      let ((i5, i6), ring, values) := t
      let i7 ← lift (UScalar.cast .U8 i6)
      let i8 ← lift (UScalar.cast .U8 ring)
      let s4 ← lift (Array.to_slice (Array.make 2#usize [ i7, i8 ]))
      let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v ← coordinator.body run.coin s4 s5 s6
      let i9 ← lift (UScalar.cast .U8 i5)
      let i10 ← lift (UScalar.cast .U8 ring)
      let s7 ← lift (Array.to_slice (Array.make 2#usize [ i9, i10 ]))
      let s8 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let s9 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v1 ← coordinator.body run.coin s7 s8 s9
      let i11 ← 1#u32 <<< i5
      let i12 ← 1#u32 <<< i6
      let i13 ← lift (i11 ||| i12)
      let s10 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
      coordinator.Coordinator.send self (coordinator.Job.After
        { run with story := s2, cut := i4 } (coordinator.after.Stage.Signs q
        (i5, i6) ring values)) i13 letter.SKETCH s10

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::summed]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.summed
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (z : coordinator.after.Sums)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let lanes ← frazil.profile.Profile.lanes self.group.profile
  let v ← seed_engine.program.members self.asked
  let s := alloc.vec.Vec.deref v
  let i ← coordinator.run.Run.torn run
  let ((«from», points), z1) ← coordinator.after.Sums.take z s (lanes, i) got
  let s1 := alloc.vec.Vec.deref points
  let b ←
    seed_engine.firm.fit.fits self.terms seed_engine.program.Ring.F lanes
      «from» s1
  if b
  then coordinator.after.Coordinator.tested self run z1 «from»
  else
    let (i1, self1) ← coordinator.after.Coordinator.stop self
    let i2 ← lift (z1.blame.named ||| i1)
    let inquiry ←
      coordinator.after.Coordinator.on_sums self1 run
        { z1 with blame := { z1.blame with named := i2 } } «from»
    let s2 ←
      lift (Array.to_slice
        (Std.Array.empty (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))))
    coordinator.trial.Coordinator.summon self1 s2 inquiry
      (coordinator.trial.Then.Lanes run
      { z1 with blame := { z1.blame with named := i2 } })

/-- [frazil_robust::coordinator::after::{frazil_robust::coordinator::Coordinator}::after]:
    Source: 'frazil-robust/src/coordinator/after.rs' -/
def _root_.frazil_robust.coordinator.after.Coordinator.after
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (stage : coordinator.after.Stage)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  match stage with
  | coordinator.after.Stage.Lanes sums =>
    coordinator.after.Coordinator.summed self run sums got
  | coordinator.after.Stage.Places blame =>
    coordinator.after.Coordinator.placed self run blame got
  | coordinator.after.Stage.Dispute q =>
    coordinator.after.Coordinator.sketched self run q got
  | coordinator.after.Stage.Signs q ends ring values =>
    coordinator.after.Coordinator.signed self run (q, ends, ring) values got
  | coordinator.after.Stage.Pair q ring claims request =>
    let s := alloc.vec.Vec.deref claims
    coordinator.after.Coordinator.paired self run (q, ring) (s, request) got

/-- [frazil_robust::coordinator::fits]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.fits (s : frazil.coordinator.Schedule) : Result Bool := do
  let steps : Bool ←
    if 0#usize < s.width
    then
      if s.width <= frazil.profile.MOST_POSITIONS
      then ok (s.ahead <= frazil.profile.MOST_POSITIONS)
      else ok false
    else ok false
  if steps
  then
    if 0#usize < s.least
    then
      if s.least <= s.length
      then ok (s.length <= frazil.profile.MOST_POSITIONS)
      else ok false
    else ok false
  else ok false

/-- [frazil_robust::coordinator::place]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.place_loop.body
  (answers : Slice coordinator.Answer) (j : Std.Usize) (number : Std.U64)
  («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len answers
  if «at» < i
  then
    let a ← Slice.index_usize answers «at»
    if a.from != j
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else
      let a1 ← Slice.index_usize answers «at»
      if a1.number != number
      then let at1 ← «at» + 1#usize
           ok (cont at1)
      else ok (done «at»)
  else ok (done «at»)

/-- [frazil_robust::coordinator::place]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.place_loop
  (answers : Slice coordinator.Answer) (j : Std.Usize) (number : Std.U64)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => coordinator.place_loop.body answers j number at1)
    «at»

/-- [frazil_robust::coordinator::place]:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.place
  (answers : Slice coordinator.Answer) (j : Std.Usize) (number : Std.U64) :
  Result Std.Usize
  := do
  coordinator.place_loop answers j number 0#usize

/-- [frazil_robust::coordinator::empty]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.empty
  (answer : Option (alloc.vec.Vec Std.U8)) : Result Bool := do
  match answer with
  | none => ok false
  | some x => alloc.vec.Vec.is_empty Global x

/-- [frazil_robust::coordinator::unless_empty]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.unless_empty
  (answer : Option (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let b ← coordinator.empty answer
  if b
  then ok none
  else ok answer

/-- [frazil_robust::coordinator::drop_empty]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.drop_empty_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (got : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    (alloc.vec.Vec Std.U8)))) (Slice (Option (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done got)
  | some j =>
    let (o1, index_mut_back) ← Slice.index_mut_usize got j
    let o2 ← coordinator.unless_empty o1
    let s := index_mut_back o2
    ok (cont (iter1, s))

/-- [frazil_robust::coordinator::drop_empty]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.drop_empty_loop
  (iter : core.ops.range.Range Std.Usize)
  (got : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (Slice (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, got1) => coordinator.drop_empty_loop.body iter1 got1)
    (iter, got)

/-- [frazil_robust::coordinator::drop_empty]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.drop_empty
  (got : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (Slice (Option (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len got
  coordinator.drop_empty_loop { start := 0#usize, «end» := i } got

/-- [frazil_robust::coordinator::salt]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.salt
  (x : Slice Std.U8) : Result (Option (Array Std.U8 64#usize)) := do
  let i := Slice.len x
  if i != 64#usize
  then ok none
  else
    let out := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s x
    let out1 := to_slice_mut_back s1
    ok (some out1)

/-- [frazil_robust::coordinator::salts]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.salts_loop.body
  (got : Slice (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (blame : coordinator.Blame) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × coordinator.Blame) ((alloc.vec.Vec (Array Std.U8
    64#usize)) × coordinator.Blame))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, blame))
  | some i =>
    let i1 ← Slice.index_usize all i
    let s ← coordinator.bytes got i1
    let o1 ← coordinator.salt s
    match o1 with
    | none =>
      let i2 ← Slice.index_usize all i
      let i3 ← Slice.index_usize all i
      let o2 ← Slice.index_usize got i3
      let b := core.option.Option.is_some o2
      let blame1 ← coordinator.Blame.fault blame i2 b
      ok (cont (iter1, out, blame1))
    | some x =>
      let out1 ← alloc.vec.Vec.push out x
      ok (cont (iter1, out1, blame))

/-- [frazil_robust::coordinator::salts]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.salts_loop
  (iter : core.ops.range.Range Std.Usize)
  (got : Slice (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (blame : coordinator.Blame) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × coordinator.Blame)
  := do
  loop
    (fun (iter1, out1, blame1) => coordinator.salts_loop.body got all iter1
      out1 blame1)
    (iter, out, blame)

/-- [frazil_robust::coordinator::salts]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.salts
  (got : Slice (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × coordinator.Blame)
  := do
  let blame ← coordinator.Blame.Insts.CoreDefaultDefault.default
  let i := Slice.len all
  coordinator.salts_loop { start := 0#usize, «end» := i } got all
    (alloc.vec.Vec.new (Array Std.U8 64#usize)) blame

/-- [frazil_robust::coordinator::name_all]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.name_all_loop.body
  (digest : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (free : alloc.vec.Vec frazil.view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.view.Name)) (alloc.vec.Vec frazil.view.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some index =>
    let free1 ←
      alloc.vec.Vec.push free ({ batch := digest, index } : frazil.view.Name)
    ok (cont (iter1, free1))

/-- [frazil_robust::coordinator::name_all]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.name_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (free : alloc.vec.Vec frazil.view.Name) (digest : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec frazil.view.Name)
  := do
  loop
    (fun (iter1, free1) => coordinator.name_all_loop.body digest iter1 free1)
    (iter, free)

/-- [frazil_robust::coordinator::name_all]:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.name_all
  (free : alloc.vec.Vec frazil.view.Name) (digest : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec frazil.view.Name)
  := do
  coordinator.name_all_loop { start := 0#usize, «end» := count } free digest

/-- [frazil_robust::coordinator::name_kept]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.name_kept_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Option watch.Kept))
  (iter : core.ops.range.Range Std.Usize)
  (free : alloc.vec.Vec frazil.view.Name) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.view.Name) × Std.Usize) (Std.Usize × (alloc.vec.Vec
    frazil.view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (count, free))
  | some index =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        watch.Kept)) v index
    let b := core.option.Option.is_some o1
    if b
    then
      let free1 ←
        alloc.vec.Vec.push free ({ batch := a, index } : frazil.view.Name)
      let count1 ← count + 1#usize
      ok (cont (iter1, free1, count1))
    else ok (cont (iter1, free, count))

/-- [frazil_robust::coordinator::name_kept]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.name_kept_loop
  (iter : core.ops.range.Range Std.Usize)
  (free : alloc.vec.Vec frazil.view.Name) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Option watch.Kept)) (count : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec frazil.view.Name))
  := do
  loop
    (fun (iter1, free1, count1) => coordinator.name_kept_loop.body a v iter1
      free1 count1)
    (iter, free, count)

/-- [frazil_robust::coordinator::name_kept]:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.name_kept
  (free : alloc.vec.Vec frazil.view.Name) (stored : watch.Stored) :
  Result (Std.Usize × (alloc.vec.Vec frazil.view.Name))
  := do
  coordinator.name_kept_loop
    { start := 0#usize, «end» := stored.source.order.attempts } free
    stored.digest stored.attempts 0#usize

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::new]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.new
  (p : (frazil.key.Group × seed_engine.keys.Terms)) (claims : holder.Holders)
  (schedule : frazil.coordinator.Schedule) (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  let (group, terms) := p
  let s ← frazil.key.Group.impl.pk group
  let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | some verifier =>
    let r ← holder.roster group terms claims
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let all ← frazil.profile.Profile.all group.profile
      let b ← coordinator.fits schedule
      if b
      then
        let g ← frazil.key.Group.Insts.CoreCloneClone.clone group
        let ot ← frazil.view.offsets group
        let z ←
          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) fresh
        let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 terms.n
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec (BuiltinClone
            (Std.U8 × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec.new (Std.U8 ×
            (alloc.vec.Vec Std.U8))) terms.n
        let v2 ← alloc.vec.from_elem core.clone.CloneUsize 0#usize terms.n
        let v3 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec (BuiltinClone
            (Std.U8 × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec.new (Std.U8 ×
            (alloc.vec.Vec Std.U8))) terms.n
        let v4 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec (BuiltinClone
            (Std.U8 × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec.new (Std.U8 ×
            (alloc.vec.Vec Std.U8))) terms.n
        let c ← coordinator.Counts.Insts.CoreDefaultDefault.default
        ok (core.result.Result.Ok
          {
            group := g,
            terms,
            roster := val,
            table := ot,
            verifier,
            schedule,
            coins := (z, 0#u64),
            broken := false,
            named := 0#u32,
            late := (alloc.vec.Vec.new Std.Usize),
            stays := v,
            batches := (alloc.vec.Vec.new (watch.Stored × Std.Usize × Std.U32)),
            free :=
              (Array.make 3#usize [
                alloc.vec.Vec.new frazil.view.Name, alloc.vec.Vec.new
                frazil.view.Name, alloc.vec.Vec.new frazil.view.Name
                ]),
            owed := v1,
            number := 0#u64,
            asked := 0#u32,
            counted := v2,
            written := 0#u32,
            job := coordinator.Job.None,
            beside := none,
            task := none,
            signing := false,
            docket := (alloc.vec.Vec.new coordinator.trial.Exhibit),
            riding := v3,
            again := v4,
            choice :=
              {
                preparers := all,
                signers := all,
                audited := 1#usize,
                certify := false
              },
            certificates :=
              (alloc.vec.Vec.new (Std.U32 × (alloc.vec.Vec Std.U8))),
            counts := c
          })
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Coordinator (core.convert.FromSame seed_engine.Abort)
        residual

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::reschedule]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.reschedule
  (self : coordinator.Coordinator) (schedule : frazil.coordinator.Schedule) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let b ← coordinator.fits schedule
  if b
  then ok (core.result.Result.Ok (), { self with schedule })
  else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::choice]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.impl.choice
  (self : coordinator.Coordinator) : Result coordinator.Choice := do
  ok self.choice

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::busy]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.busy
  (self : coordinator.Coordinator) : Result Bool := do
  if self.broken
  then ok true
  else
    let b : Bool ←
      match self.job with
      | coordinator.Job.None => ok true
      | coordinator.Job.Salts _ _ => ok false
      | coordinator.Job.Batch _ => ok false
      | coordinator.Job.List _ => ok false
      | coordinator.Job.After _ _ => ok false
      | coordinator.Job.Trial _ => ok false
      | coordinator.Job.Exhibit _ => ok false
    ok (¬ b)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::choose]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.choose
  (self : coordinator.Coordinator) (c : coordinator.Choice) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let i ← lift (c.preparers ||| c.signers)
  let i1 ← frazil.profile.Profile.all self.group.profile
  let i2 ← lift (~~~ i1)
  let i3 ← lift (i &&& i2)
  let b ← coordinator.Coordinator.busy self
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    if i3 = 0#u32
    then
      if c.audited = 0#usize
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        if c.audited > audit.MOST
        then ok (core.result.Result.Err seed_engine.Abort.Order, self)
        else ok (core.result.Result.Ok (), { self with choice := c })
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::counts]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.impl.counts
  (self : coordinator.Coordinator) : Result coordinator.Counts := do
  ok self.counts

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::certificates]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.impl.certificates
  (self : coordinator.Coordinator) :
  Result ((alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) ×
    coordinator.Coordinator)
  := do
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Std.U32 ×
      (alloc.vec.Vec Std.U8))) self.certificates
  ok (v, { self with certificates := v1 })

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::stopped]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.stopped
  (self : coordinator.Coordinator) : Result Bool := do
  ok self.broken

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::named]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.impl.named
  (self : coordinator.Coordinator) : Result Std.U32 := do
  ok self.named

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::name]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.name
  (self : coordinator.Coordinator) (certificate1 : Slice Std.U8) :
  Result ((core.result.Result Std.U32 seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let b ← coordinator.Coordinator.busy self
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let r ← certificate.judged self.group self.terms self.roster certificate1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let self1 ←
        coordinator.Coordinator.settle self { named := val, late := 0#u32 }
      if self1.broken
      then ok (core.result.Result.Err seed_engine.Abort.Test, self1)
      else ok (core.result.Result.Ok val, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.U32 (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::relink]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.relink
  (self : coordinator.Coordinator) (holder1 : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  if holder1 < self.terms.n
  then
    let i ← self.written >>> holder1
    let i1 ← lift (i &&& 1#u32)
    if i1 = 0#u32
    then ok (core.result.Result.Ok (), self)
    else
      let b ← coordinator.Coordinator.busy self
      if b
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        if holder1 >= self.terms.n
        then ok (core.result.Result.Err seed_engine.Abort.Order, self)
        else
          let i2 ← 1#u32 <<< holder1
          let self1 ←
            coordinator.Coordinator.settle self { named := 0#u32, late := i2 }
          ok (core.result.Result.Ok (), self1)
  else
    let b ← coordinator.Coordinator.busy self
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      if holder1 >= self.terms.n
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let i ← 1#u32 <<< holder1
        let self1 ←
          coordinator.Coordinator.settle self { named := 0#u32, late := i }
        ok (core.result.Result.Ok (), self1)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::free]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.impl.free
  (self : coordinator.Coordinator) : Result (Array Std.Usize 3#usize) := do
  let v ← Array.index_usize self.free 0#usize
  let i := alloc.vec.Vec.len v
  let v1 ← Array.index_usize self.free 1#usize
  let i1 := alloc.vec.Vec.len v1
  let v2 ← Array.index_usize self.free 2#usize
  let i2 := alloc.vec.Vec.len v2
  ok (Array.make 3#usize [ i, i1, i2 ])

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::discard]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.discard
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec (BuiltinClone (Std.U8 ×
      (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec.new (Std.U8 × (alloc.vec.Vec
      Std.U8))) self.terms.n
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec (BuiltinClone (Std.U8
      × (alloc.vec.Vec Std.U8)))) v
  let v2 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec (BuiltinClone (Std.U8
      × (alloc.vec.Vec Std.U8)))) v
  ok
    {
      self
        with
        batches := (alloc.vec.Vec.new (watch.Stored × Std.Usize × Std.U32)),
        free :=
          (Array.make 3#usize [
            alloc.vec.Vec.new frazil.view.Name, alloc.vec.Vec.new
            frazil.view.Name, alloc.vec.Vec.new frazil.view.Name
            ]),
        owed := v,
        job := coordinator.Job.None,
        beside := none,
        task := none,
        docket := (alloc.vec.Vec.new coordinator.trial.Exhibit),
        riding := v1,
        again := v2
    }

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::held]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.held_loop.body
  (v : alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let (s, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (watch.Stored
        × Std.Usize × Std.U32)) v b
    let i ← items.Source.preparers s.source
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 >>> j
    let i3 ← lift (i2 &&& 1#usize)
    let out1 ← out + i3
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::held]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.held_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (watch.Stored × Std.Usize × Std.U32)) (j : Std.Usize)
  (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.held_loop.body v j iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::held]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.held
  (self : coordinator.Coordinator) (j : Std.Usize) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.batches
  coordinator.Coordinator.held_loop { start := 0#usize, «end» := i }
    self.batches j 0#usize

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::room]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.room_loop.body
  (self : coordinator.Coordinator) (all : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize all i
    let i2 ← coordinator.Coordinator.held self i1
    ok (cont (iter1, out && (i2 < party.MOST_HELD)))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::room]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.room_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (all : Slice Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.room_loop.body self all iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::room]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.room
  (self : coordinator.Coordinator) (all : Slice Std.Usize) : Result Bool := do
  let i := Slice.len all
  coordinator.Coordinator.room_loop { start := 0#usize, «end» := i } self all
    true

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::order]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.order
  (self : coordinator.Coordinator) (attempts : Std.Usize) (short : Bool) :
  Result (core.result.Result (items.Order × Std.U32) seed_engine.Abort)
  := do
  let i ← coordinator.Coordinator.active self
  let «to» ← lift (self.choice.preparers &&& i)
  let sizes : Bool ←
    if self.choice.audited < attempts
    then
      do
      let i1 ← Array.index_usize frazil.items.MOST 0#usize
      if attempts <= i1
      then
        let v ← seed_engine.program.members «to»
        let s := alloc.vec.Vec.deref v
        coordinator.Coordinator.room self s
      else ok false
    else ok false
  let b ← coordinator.Coordinator.busy self
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let i1 ← core.num.U32.count_ones «to»
    let i2 ← lift (UScalar.cast .Usize i1)
    if i2 < self.group.profile.t
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      if sizes
      then
        let i3 ← core.num.U32.count_ones «to»
        let i4 ← lift (UScalar.cast .Usize i3)
        let i5 ← 2#usize * self.group.profile.f
        let slots ← i4 - i5
        let signers ← coordinator.Coordinator.pick self «to»
        let v ← coordinator.Coordinator.usable self 0#usize signers
        let i6 := alloc.vec.Vec.len v
        let v1 ← coordinator.Coordinator.usable self 1#usize signers
        let i7 := alloc.vec.Vec.len v1
        let v2 ← coordinator.Coordinator.usable self 2#usize signers
        let i8 := alloc.vec.Vec.len v2
        let i9 ← attempts - self.choice.audited
        let i10 ← Array.index_usize (Array.make 3#usize [ i6, i7, i8 ]) 0#usize
        let i11 ← i9 + i10
        let i12 ← i11 + 1#usize
        let used ← lift (core.num.Usize.saturating_sub i12 self.schedule.least)
        let i13 ← used * 5#usize
        let i14 ← self.schedule.width + self.schedule.ahead
        let i15 ← i13 * i14
        let i16 ← core.num.Usize.div_ceil i15 8#usize
        let i17 ← i16 + self.schedule.least
        let i18 ← Array.index_usize (Array.make 3#usize [ i6, i7, i8 ]) 1#usize
        let kits ← lift (core.num.Usize.saturating_sub i17 i18)
        let i19 ← core.num.Usize.div_ceil kits slots
        let i20 ← i19 * slots
        let i21 ← Array.index_usize frazil.items.MOST 1#usize
        let i22 ← i21 / slots
        let i23 ← i22 * slots
        let kits1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i20 i23
        let i24 ← used * 5#usize
        let i25 ← core.num.Usize.div_ceil i24 8#usize
        let i26 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i25 1#usize
        let i27 ← Array.index_usize (Array.make 3#usize [ i6, i7, i8 ]) 2#usize
        let i28 ← lift (core.num.Usize.saturating_sub i26 i27)
        let i29 ← Array.index_usize frazil.items.MOST 2#usize
        let coins ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i28 i29
        let a := Array.repeat 32#usize 0#u8
        let b1 ←
          items.Order.fits { attempts, kits := kits1, coins, short, late := a }
        if b1
        then
          ok (core.result.Result.Ok
            ({ attempts, kits := kits1, coins, short, late := a }, «to»))
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::prepare]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.prepare
  (self : coordinator.Coordinator) (attempts : Std.Usize) (short : Bool) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let r ← coordinator.Coordinator.order self attempts short
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (order, «to») := val
    let self1 ←
      coordinator.Coordinator.owe_abandon { self with signing := false } «to»
    let s ←
      lift (Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ]))
    let (t, self2) ←
      coordinator.Coordinator.send self1 (coordinator.Job.Salts order «to»)
        «to» letter.SALT s
    ok (core.result.Result.Ok t, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Turn (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::resume]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.resume
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let b ← coordinator.Coordinator.busy self
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let b1 := core.option.Option.is_none self.task
    if b1
    then
      let b2 ← alloc.vec.Vec.is_empty Global self.docket
      if b2
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let (t, self1) ←
          coordinator.Coordinator.next { self with signing := true }
        ok (core.result.Result.Ok t, self1)
    else
      let (t, self1) ←
        coordinator.Coordinator.next { self with signing := true }
      ok (core.result.Result.Ok t, self1)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::begin]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.begin
  (self : coordinator.Coordinator) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let a ← frazil.key.Group.impl.tr self.group
  let o ← mldsa.hash.mu a ctx message
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  | some _ =>
    let b ← coordinator.Coordinator.busy self
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else coordinator.Coordinator.resume { self with task := o }

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::request]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.request
  (self : coordinator.Coordinator) (order : items.Order) («to» : Std.U32)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let s := alloc.vec.Vec.deref got
  let v ← seed_engine.program.members «to»
  let s1 := alloc.vec.Vec.deref v
  let (salts, blame) ← coordinator.salts s s1
  let s2 := alloc.vec.Vec.deref salts
  let s3 ← core.slice.SliceArray.as_flattened s2
  let (a, self1) ← coordinator.Coordinator.draw self s3
  let coins ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← coordinator.Blame.any blame
  if i = 0#u32
  then
    let s4 := alloc.vec.Vec.deref salts
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) coins
    let r ←
      watch.Watch.new (self1.group, self1.terms) («to», s4) (order,
        self1.choice.audited) a1
    match r with
    | core.result.Result.Ok p =>
      let (watch1, request) := p
      let s5 ← lift (Array.to_slice (Array.make 1#usize [ request ]))
      coordinator.Coordinator.send self1 (coordinator.Job.Batch watch1) «to»
        letter.JOIN s5
    | core.result.Result.Err _ =>
      let i1 ← coordinator.Blame.any blame
      let self2 ←
        coordinator.Coordinator.settle
          { self1 with broken := (self1.broken || (i1 = 0#u32)) } blame
      coordinator.Coordinator.next self2
  else
    let i1 ← coordinator.Blame.any blame
    let self2 ←
      coordinator.Coordinator.settle
        { self1 with broken := (self1.broken || (i1 = 0#u32)) } blame
    coordinator.Coordinator.next self2

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::store]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.store
  (self : coordinator.Coordinator) (stored : watch.Stored)
  (preparers : Std.U32) :
  Result coordinator.Coordinator
  := do
  let (v, index_mut_back) ← Array.index_mut_usize self.free 0#usize
  let (kept, v1) ← coordinator.name_kept v stored
  let a := index_mut_back v1
  let (v2, index_mut_back1) ← Array.index_mut_usize a 1#usize
  let v3 ← coordinator.name_all v2 stored.digest stored.source.order.kits
  let a1 := index_mut_back1 v3
  let (v4, index_mut_back2) ← Array.index_mut_usize a1 2#usize
  let v5 ← coordinator.name_all v4 stored.digest stored.source.order.coins
  let i ← kept + stored.source.order.kits
  let i1 ← i + stored.source.order.coins
  let v6 ← alloc.vec.Vec.push self.batches (stored, i1, preparers)
  let a2 := index_mut_back2 v5
  ok { self with batches := v6, free := a2 }

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::repeats]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.repeats_loop.body
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let (s, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (watch.Stored
        × Std.Usize × Std.U32)) self.batches b
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
        { «end» := 8#usize }
    let b1 ← stock.begins s.digest s1
    ok (cont (iter1, out || b1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::repeats]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.repeats_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (digest : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.repeats_loop.body self digest
      iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::repeats]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.repeats
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize) :
  Result Bool
  := do
  let a := Array.repeat 64#usize 0#u8
  let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 digest a
  let (self1, i) ←
    if b
    then ok (self, 0#usize)
    else let i1 := alloc.vec.Vec.len self.batches
         ok (self, i1)
  coordinator.Coordinator.repeats_loop { start := 0#usize, «end» := i } self1
    digest false

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::follow]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.follow
  (self : coordinator.Coordinator) (watch1 : watch.Watch) (next : watch.Next) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let preparers ← items.Source.preparers watch1.source
  let b ← coordinator.Coordinator.repeats self watch1.digest
  if b
  then
    let a := Array.repeat 64#usize 0#u8
    let b1 ← coordinator.Blame.Insts.CoreDefaultDefault.default
    coordinator.Coordinator.lose self { watch1 with digest := a } b1
  else
    match next with
    | watch.Next.Send kind «to» bodies =>
      let s := alloc.vec.Vec.deref bodies
      coordinator.Coordinator.send self (coordinator.Job.Batch watch1) «to»
        kind s
    | watch.Next.After before kind «to» bodies =>
      let s := alloc.vec.Vec.deref before
      let self1 ← coordinator.trial.Coordinator.before self preparers s
      let self2 ←
        if kind = letter.KEY
        then
          if self1.choice.certify
          then
            do
            let v ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U8)) bodies 0#usize
            let s1 := alloc.vec.Vec.deref v
            coordinator.trial.Coordinator.file self1 s1
          else ok self1
        else ok self1
      let s1 := alloc.vec.Vec.deref bodies
      coordinator.Coordinator.send self2 (coordinator.Job.Batch watch1) «to»
        kind s1
    | watch.Next.Done stored commitments =>
      let self1 ← coordinator.Coordinator.store self stored preparers
      let s := alloc.vec.Vec.deref commitments
      let self2 ← coordinator.Coordinator.owe self1 preparers letter.TAKE s
      coordinator.Coordinator.next self2
    | watch.Next.Accounts before inquiry =>
      let s := alloc.vec.Vec.deref before
      coordinator.trial.Coordinator.summon self s inquiry
        (coordinator.trial.Then.Batch watch1)
    | watch.Next.End named late =>
      coordinator.Coordinator.lose self watch1 { named, late }

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::watched]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.watched
  (self : coordinator.Coordinator) (watch1 : watch.Watch)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let i ← frazil.profile.Profile.all self.group.profile
  let i1 ← lift (~~~ self.named)
  let «open» ← lift (i &&& i1)
  let s := alloc.vec.Vec.deref got
  let (next, watch2) ←
    watch.Watch.round watch1 (self.group, self.roster) «open» s
  coordinator.Coordinator.follow self watch2 next

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::go]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.go
  (self : coordinator.Coordinator) (job : coordinator.Job)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  match job with
  | coordinator.Job.None => ok (coordinator.Turn.Empty, self)
  | coordinator.Job.Salts order «to» =>
    coordinator.Coordinator.request self order «to» got
  | coordinator.Job.Batch watch1 =>
    coordinator.Coordinator.watched self watch1 got
  | coordinator.Job.List run => coordinator.run.Coordinator.step self run got
  | coordinator.Job.After run stage =>
    coordinator.after.Coordinator.after self run stage got
  | coordinator.Job.Trial trial =>
    coordinator.trial.Coordinator.try_on self trial got
  | coordinator.Job.Exhibit exhibit =>
    coordinator.trial.Coordinator.sealed self exhibit got

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::parts]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.parts
  (self : coordinator.Coordinator) (answer : coordinator.Answer) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let s := alloc.vec.Vec.deref answer.bytes
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.counted answer.from
  let r ← letter.split s i
  match r with
  | core.result.Result.Ok parts =>
    let b := core.option.Option.is_none self.beside
    if b
    then
      let i1 := alloc.vec.Vec.len parts
      if i1 > 1#usize
      then
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) parts 0#usize
        let b1 ← alloc.vec.Vec.is_empty Global v
        if b1
        then ok parts
        else
          let y ←
            lift (Std.Array.to_slice
              (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
              (alloc.vec.Vec Std.U8) 1#usize))
          ok (alloc.slice.Slice.into_vec y)
      else ok parts
    else ok parts
  | core.result.Result.Err _ =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ]
        : Array (alloc.vec.Vec Std.U8) 1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::hear_from]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.hear_from
  (self : coordinator.Coordinator) (answers : Slice coordinator.Answer)
  (j : Std.Usize) (first : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (last : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Coordinator × (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))) × (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))))
  := do
  let «at» ← coordinator.place answers j self.number
  let i := Slice.len answers
  if «at» < i
  then
    let a ← Slice.index_usize answers «at»
    let parts ← coordinator.Coordinator.parts self a
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parts 0#usize
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) first j
    let i1 := alloc.vec.Vec.len parts
    let i2 ← i1 - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parts i2
    let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v2
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) last j
    let first1 := index_mut_back (some v1)
    let last1 := index_mut_back1 (some v3)
    ok (self, first1, last1)
  else
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) self.riding j
    let (again, v1) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Std.U8 ×
        (alloc.vec.Vec Std.U8))) v
    let (v2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) self.owed j
    let (again1, v3) ← alloc.vec.Vec.append Global again v2
    let v4 := index_mut_back1 v3
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) v4 j
    let v5 := index_mut_back2 again1
    let v6 := index_mut_back v1
    ok ({ self with owed := v5, riding := v6 }, first, last)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::gather]: loop body 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.Coordinator.gather_loop.body
  (answers : Slice coordinator.Answer) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (first : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (last : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) ×
    (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))) (coordinator.Coordinator ×
    (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec (Option
    (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, first, last))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let (self1, first1, last1) ←
      coordinator.Coordinator.hear_from self answers i1 first last
    ok (cont (iter1, self1, first1, last1))

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::gather]: loop 0:
    Source: 'frazil-robust/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.Coordinator.gather_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice coordinator.Answer) (all : alloc.vec.Vec Std.Usize)
  (first : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (last : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Coordinator × (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))) × (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, self1, first1, last1) =>
      coordinator.Coordinator.gather_loop.body answers all iter1 self1 first1
      last1)
    (iter, self, first, last)

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::gather]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.gather
  (self : coordinator.Coordinator) (answers : Slice coordinator.Answer) :
  Result ((alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) ×
    coordinator.Coordinator)
  := do
  let all ← seed_engine.program.members self.asked
  let first ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec core.clone.CloneU8)) none self.terms.n
  let last ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec core.clone.CloneU8)) none self.terms.n
  let i := alloc.vec.Vec.len all
  let (self1, first1, last1) ←
    coordinator.Coordinator.gather_loop { start := 0#usize, «end» := i } self
      answers all first last
  match self1.beside with
  | none => ok (last1, self1)
  | some beside =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last1)
    let s1 ← coordinator.drop_empty s
    let last2 := deref_mut_back s1
    let (r, _) := beside
    ok (first1, { self1 with beside := (some (r, last2)) })

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::round]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.round
  (self : coordinator.Coordinator) (answers : Slice coordinator.Answer) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (j, b) ←
    match self.job with
    | coordinator.Job.None => ok (coordinator.Job.None, true)
    | coordinator.Job.Salts _ _ => ok (self.job, false)
    | coordinator.Job.Batch _ => ok (self.job, false)
    | coordinator.Job.List _ => ok (self.job, false)
    | coordinator.Job.After _ _ => ok (self.job, false)
    | coordinator.Job.Trial _ => ok (self.job, false)
    | coordinator.Job.Exhibit _ => ok (self.job, false)
  if b
  then
    ok (core.result.Result.Err seed_engine.Abort.Order, { self with job := j })
  else
    let (got, self1) ←
      coordinator.Coordinator.gather { self with job := j } answers
    let (job, j1) := core.mem.replace self1.job coordinator.Job.None
    let (turn, self2) ←
      coordinator.Coordinator.go { self1 with job := j1 } job got
    if self2.broken
    then
      let b1 : Bool ←
        match turn with
        | coordinator.Turn.Send _ => ok false
        | coordinator.Turn.Deliver _ => ok false
        | coordinator.Turn.Signed _ _ => ok true
        | coordinator.Turn.Empty => ok false
      if b1
      then ok (core.result.Result.Ok turn, self2)
      else
        ok (core.result.Result.Err seed_engine.Abort.Test,
          { self2 with job := coordinator.Job.None })
    else ok (core.result.Result.Ok turn, self2)

end frazil_robust
