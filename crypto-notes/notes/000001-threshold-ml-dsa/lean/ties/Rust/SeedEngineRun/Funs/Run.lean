-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRun.Types
import Rust.SeedEngineLink.Models
import Rust.SeedEngineRun.Funs.RunSealed
import Rust.SeedEngineRun.Funs.RunState
import Rust.Std.Extra.SliceDefault
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::run::after::{seed_engine::run::after::Active}::precedes]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Active.precedes
  (self : run.after.Active) (check1 : Std.Usize) (ring : Std.Usize) :
  Result Bool
  := do
  if self.check < check1
  then ok true
  else if self.check = check1
       then ok (self.ring < ring)
       else ok false

/-- [seed_engine::run::after::enter]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.enter_loop.body
  (check1 : Std.Usize) (ring : Std.Usize)
  (list : alloc.vec.Vec run.after.Active) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec run.after.Active) × Std.Usize)
    (alloc.vec.Vec run.after.Active))
  := do
  if «at» > 0#usize
  then
    let i ← «at» - 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        run.after.Active) list i
    let b ← run.after.Active.precedes a check1 ring
    if b
    then ok (done list)
    else
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut list)
      let i1 ← «at» - 1#usize
      let s1 ← core.slice.Slice.swap s i1 «at»
      let at1 ← «at» - 1#usize
      let list1 := deref_mut_back s1
      ok (cont (list1, at1))
  else ok (done list)

/-- [seed_engine::run::after::enter]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.enter_loop
  (list : alloc.vec.Vec run.after.Active) (check1 : Std.Usize)
  (ring : Std.Usize) («at» : Std.Usize) :
  Result (alloc.vec.Vec run.after.Active)
  := do
  loop
    (fun (list1, at1) => run.after.enter_loop.body check1 ring list1 at1)
    (list, «at»)

/-- [seed_engine::run::after::enter]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.enter
  (list : alloc.vec.Vec run.after.Active) (a : run.after.Active) :
  Result (alloc.vec.Vec run.after.Active)
  := do
  let «at» := alloc.vec.Vec.len list
  let list1 ← alloc.vec.Vec.push list a
  run.after.enter_loop list1 a.check a.ring «at»

/-- [seed_engine::run::after::close]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.close_loop.body
  (plan : program.Plan) (store1 : store.Store) (check1 : Std.Usize)
  (list : alloc.vec.Vec run.after.Active) (tested : alloc.vec.Vec store.Data)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec run.after.Active) × (alloc.vec.Vec
    store.Data) × Std.Usize) ((alloc.vec.Vec store.Data) × (alloc.vec.Vec
    run.after.Active)))
  := do
  let i := alloc.vec.Vec.len list
  if «at» < i
  then
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        run.after.Active) list «at»
    if a.check = check1
    then
      let (a1, list1) ← alloc.vec.Vec.remove Global list «at»
      let c ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.runs.Checked) plan.checks check1
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Folds) c.folds a1.ring
      let d ← check.Claim.tested a1.claim plan f store1
      let tested1 ← alloc.vec.Vec.push tested d
      ok (cont (list1, tested1, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (list, tested, at1))
  else ok (done (tested, list))

/-- [seed_engine::run::after::close]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.close_loop
  (list : alloc.vec.Vec run.after.Active) (plan : program.Plan)
  (store1 : store.Store) (check1 : Std.Usize)
  (tested : alloc.vec.Vec store.Data) («at» : Std.Usize) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec run.after.Active))
  := do
  loop
    (fun (list1, tested1, at1) => run.after.close_loop.body plan store1 check1
      list1 tested1 at1)
    (list, tested, «at»)

/-- [seed_engine::run::after::close]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.close
  (list : alloc.vec.Vec run.after.Active) (plan : program.Plan)
  (store1 : store.Store) (check1 : Std.Usize) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec run.after.Active))
  := do
  let tested := alloc.vec.Vec.with_capacity store.Data 3#usize
  run.after.close_loop list plan store1 check1 tested 0#usize

/-- [seed_engine::run::after::twice]: loop body 1:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.twice_loop0_loop0.body
  (names : Slice (Array Std.U8 64#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let a ← Slice.index_usize names k1
    let a1 ← Slice.index_usize names i
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
    ok (cont (iter1, out || b))

/-- [seed_engine::run::after::twice]: loop 1:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.twice_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (names : Slice (Array Std.U8 64#usize)) (out : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => run.after.twice_loop0_loop0.body names i iter1 out1)
    (iter, out)

/-- [seed_engine::run::after::twice]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.twice_loop0.body
  (names : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      run.after.twice_loop0_loop0 { start := 0#usize, «end» := i } names out i
    ok (cont (iter1, out1))

/-- [seed_engine::run::after::twice]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.twice_loop0
  (iter : core.ops.range.Range Std.Usize)
  (names : Slice (Array Std.U8 64#usize)) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => run.after.twice_loop0.body names iter1 out1)
    (iter, out)

/-- [seed_engine::run::after::twice]:
    Source: 'seed-engine/src/run/after.rs' -/
@[reducible]
def _root_.seed_engine.run.after.twice
  (names : Slice (Array Std.U8 64#usize)) (count : Std.Usize) :
  Result Bool
  := do
  run.after.twice_loop0 { start := 0#usize, «end» := count } names false

/-- [seed_engine::run::after::widen]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.widen_loop0.body
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec store.Data)
  (wider : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data) × (alloc.vec.Vec store.Data)) ((alloc.vec.Vec store.Data) ×
    (alloc.vec.Vec store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (list, wider))
  | some i =>
    let (d, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) list i
    let (d1, d2) := core.mem.replace d store.Data.None
    let wider1 ← alloc.vec.Vec.push wider d1
    let list1 := index_mut_back d2
    ok (cont (iter1, list1, wider1))

/-- [seed_engine::run::after::widen]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.widen_loop0
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec store.Data)
  (wider : alloc.vec.Vec store.Data) :
  Result ((alloc.vec.Vec store.Data) × (alloc.vec.Vec store.Data))
  := do
  loop
    (fun (iter1, list1, wider1) => run.after.widen_loop0.body iter1 list1
      wider1)
    (iter, list, wider)

/-- [seed_engine::run::after::widen]: loop body 1:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.widen_loop1.body
  (iter : core.ops.range.Range Std.Usize) (wider : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wider)
  | some _ =>
    let wider1 ← alloc.vec.Vec.push wider store.Data.None
    ok (cont (iter1, wider1))

/-- [seed_engine::run::after::widen]: loop 1:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.widen_loop1
  (iter : core.ops.range.Range Std.Usize) (wider : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, wider1) => run.after.widen_loop1.body iter1 wider1)
    (iter, wider)

/-- [seed_engine::run::after::widen]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.widen
  (list : alloc.vec.Vec store.Data) (len : Std.Usize) :
  Result (alloc.vec.Vec store.Data)
  := do
  let wider := alloc.vec.Vec.with_capacity store.Data len
  let i := alloc.vec.Vec.len list
  let (list1, wider1) ←
    run.after.widen_loop0 { start := 0#usize, «end» := i } list wider
  let i1 := alloc.vec.Vec.len list1
  let wider2 ← run.after.widen_loop1 { start := i1, «end» := len } wider1
  let _ ← store.wipe list1
  ok wider2

/-- [seed_engine::run::after::masking]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.masking_loop.body
  (v : alloc.vec.Vec program.Region) (names : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (used : alloc.vec.Vec Bool)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × Bool) ((alloc.vec.Vec Bool) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (used, good))
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Region) v r
    let (name1, _) := r1.name
    if name1 < names
    then
      let r2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Region) v r
      let b ←
        program.Use.Insts.CoreCmpPartialEqUse.eq r2.stream program.Use.RunMask
      let (b1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          used name1
      let used1 := index_mut_back (b1 || b)
      ok (cont (iter1, used1, good))
    else ok (cont (iter1, used, false))

/-- [seed_engine::run::after::masking]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.masking_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Region)
  (names : Std.Usize) (used : alloc.vec.Vec Bool) (good : Bool) :
  Result ((alloc.vec.Vec Bool) × Bool)
  := do
  loop
    (fun (iter1, used1, good1) => run.after.masking_loop.body v names iter1
      used1 good1)
    (iter, used, good)

/-- [seed_engine::run::after::masking]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.masking
  (plan : program.Plan) (regions : Std.Usize) (names : Std.Usize) :
  Result (Option (alloc.vec.Vec Bool))
  := do
  let used ← alloc.vec.from_elem core.clone.CloneBool false names
  let i := alloc.vec.Vec.len plan.regions
  let (used1, good) ←
    run.after.masking_loop { start := regions, «end» := i } plan.regions names
      used true
  if good
  then ok (some used1)
  else ok none

/-- [seed_engine::run::{seed_engine::run::Run}::empty]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.empty_loop.body
  (t : keys.Terms) (v : alloc.vec.Vec program.Folds)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        v i
    match f.ring with
    | program.Ring.Bit => ok (cont (iter1, z))
    | program.Ring.Residue => ok (cont (iter1, z))
    | program.Ring.K => ok (cont (iter1, z))
    | program.Ring.F => ok (cont (iter1, z))
    | program.Ring.Z _ => ok (cont (iter1, z))
    | program.Ring.L n =>
      let s ← keys.Terms.small t
      let z1 ← lam.Lam.powers s n
      ok (cont (iter1, z1))
    | program.Ring.P => ok (cont (iter1, z))
    | program.Ring.Six => ok (cont (iter1, z))
    | program.Ring.Short => ok (cont (iter1, z))
    | program.Ring.P26 => ok (cont (iter1, z))
    | program.Ring.Large => ok (cont (iter1, z))
    | program.Ring.Large6 => ok (cont (iter1, z))

/-- [seed_engine::run::{seed_engine::run::Run}::empty]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.empty_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (v : alloc.vec.Vec program.Folds) (z : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, z1) => run.Run.empty_loop.body t v iter1 z1)
    (iter, z)

/-- [seed_engine::run::{seed_engine::run::Run}::empty]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.empty
  (keys1 : keys.Keys) (rid : Array Std.U8 64#usize) (plan : program.Plan)
  (store1 : store.Store) (kept : alloc.vec.Vec Std.U8) (without : Std.U64) :
  Result run.Run
  := do
  let i := alloc.vec.Vec.len plan.folds
  let z ←
    run.Run.empty_loop { start := 0#usize, «end» := i } plan.terms plan.folds
      (alloc.vec.Vec.new lam.Lam)
  let s ← keys.Terms.small plan.terms
  let o ← sealed.Keys.print keys1
  let a := Array.repeat 32#usize 0#u8
  let z1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  ok
    {
      plan,
      me := keys1.me,
      setup := keys1.name,
      small := s,
      rid,
      g := rid,
      stage := run.Stage.Joined,
      done := 0#usize,
      store := store1,
      link := none,
      claims := (alloc.vec.Vec.new check.Claim),
      coins := none,
      kept,
      lists := (alloc.vec.Vec.new Std.U8),
      waiting := (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)),
      dropped := (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)),
      given := (alloc.vec.Vec.new Std.Usize),
      panels := (alloc.vec.Vec.new terms.Weight),
      z,
      names := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
      active := (alloc.vec.Vec.new run.after.Active),
      without,
      firm := none,
      dead := none,
      print := o,
      sum := z1
    }

/-- [seed_engine::run::{impl core::ops::drop::Drop for seed_engine::run::Run}::drop]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.Insts.CoreOpsDropDrop.drop (self : run.Run) : Result run.Run := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.kept
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.lists
  ok { self with kept := v, lists := v1 }

/-- [seed_engine::run::after::{seed_engine::run::Run}::wait_until]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.wait_until
  (self : run.Run) (r : Std.Usize) : Result run.Run := do
  let i := alloc.vec.Vec.len self.waiting
  if i <= r
  then
    let i1 ← r + 1#usize
    let v ←
      alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneUsize)
        self.waiting i1 (alloc.vec.Vec.new Std.Usize)
    ok { self with waiting := v }
  else ok self

/-- [seed_engine::run::after::{seed_engine::run::Run}::enlist]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.enlist
  (self : run.Run) (i : Std.Usize) : Result run.Run := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes i
  let ready ←
    if n.ready < self.done
    then ok self.done
    else
      do
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) self.plan.nodes i
      ok n1.ready
  let self1 ← run.after.Run.wait_until self ready
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self1.plan.nodes i
  let b : Bool ←
    match n1.op with
    | program.Op.Drawn _ _ => ok false
    | program.Op.Second _ _ => ok false
    | program.Op.Low _ => ok false
    | program.Op.Sum _ _ => ok false
    | program.Op.Given => ok true
    | program.Op.OfSet _ => ok false
    | program.Op.Shown => ok false
    | program.Op.Xor _ _ => ok false
    | program.Op.Not _ => ok false
    | program.Op.And _ _ => ok false
    | program.Op.Flip _ _ => ok false
    | program.Op.Concat _ => ok false
    | program.Op.Pick _ _ => ok false
    | program.Op.Zero => ok false
  if b
  then let v ← alloc.vec.Vec.push self1.given i
       ok { self1 with given := v }
  else
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self1.plan.nodes i
    let b1 : Bool ←
      match n2.op with
      | program.Op.Drawn _ _ => ok true
      | program.Op.Second _ _ => ok false
      | program.Op.Low _ => ok false
      | program.Op.Sum _ _ => ok false
      | program.Op.Given => ok false
      | program.Op.OfSet _ => ok false
      | program.Op.Shown => ok true
      | program.Op.Xor _ _ => ok false
      | program.Op.Not _ => ok false
      | program.Op.And _ _ => ok false
      | program.Op.Flip _ _ => ok false
      | program.Op.Concat _ => ok false
      | program.Op.Pick _ _ => ok false
      | program.Op.Zero => ok false
    if b1
    then ok self1
    else
      let (v, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self1.waiting ready
      let v1 ← alloc.vec.Vec.push v i
      let v2 := index_mut_back v1
      ok { self1 with waiting := v2 }

/-- [seed_engine::run::after::{seed_engine::run::Run}::extend]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.Run.extend_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run) run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i => let self1 ← run.after.Run.enlist self i
              ok (cont (iter1, self1))

/-- [seed_engine::run::after::{seed_engine::run::Run}::extend]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.Run.extend_loop0
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) :
  Result run.Run
  := do
  loop
    (fun (iter1, self1) => run.after.Run.extend_loop0.body iter1 self1)
    (iter, self)

/-- [seed_engine::run::after::{seed_engine::run::Run}::extend]: loop body 1:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.Run.extend_loop1.body
  (p : program.Plan) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (keys1 : keys.Keys) (regions : Std.Usize) (used : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    (program.Plan × store.Store))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, s))
  | some name1 =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) used
        name1
    if b
    then
      let i := alloc.vec.Vec.len p.regions
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v name1
      let s1 ←
        draw.draw_among keys1 p program.Use.RunMask (name1, regions, i) a s
      ok (cont (iter1, s1))
    else ok (cont (iter1, s))

/-- [seed_engine::run::after::{seed_engine::run::Run}::extend]: loop 1:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.Run.extend_loop1
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (keys1 : keys.Keys)
  (regions : Std.Usize) (used : alloc.vec.Vec Bool) :
  Result (program.Plan × store.Store)
  := do
  loop
    (fun (iter1, s1) => run.after.Run.extend_loop1.body p v keys1 regions used
      iter1 s1)
    (iter, s)

/-- [seed_engine::run::after::{seed_engine::run::Run}::extend]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.extend
  (self : run.Run) (keys1 : keys.Keys) (regions : Std.Usize) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let first := alloc.vec.Vec.len self.store.points
  let i := alloc.vec.Vec.len self.plan.nodes
  let v ← run.after.widen self.store.points i
  let i1 := alloc.vec.Vec.len self.plan.nodes
  let v1 ← run.after.widen self.store.values i1
  let i2 := alloc.vec.Vec.len self.plan.publics
  let v2 ← run.after.widen self.store.publics i2
  let i3 := alloc.vec.Vec.len self.plan.steps
  let v3 ← run.after.widen self.store.handed i3
  let v4 ← alloc.vec.Vec.clear Global self.store.stars
  let i4 := alloc.vec.Vec.len self.plan.nodes
  let self1 ←
    run.after.Run.extend_loop0 { start := first, «end» := i4 }
      {
        self
          with
          store :=
            {
              points := v,
              values := v1,
              publics := v2,
              handed := v3,
              stars := v4
            }
      }
  let i5 ← program.Plan.impl.rounds self1.plan
  let self2 ← run.after.Run.wait_until self1 i5
  let i6 := alloc.vec.Vec.len self2.waiting
  let v5 ←
    alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneUsize)
      self2.dropped i6 (alloc.vec.Vec.new Std.Usize)
  let i7 := alloc.vec.Vec.len self2.names
  let o ← run.after.masking self2.plan regions i7
  match o with
  | none =>
    ok (core.result.Result.Err Abort.Order, { self2 with dropped := v5 })
  | some used =>
    let i8 := alloc.vec.Vec.len used
    let (p, s) ←
      run.after.Run.extend_loop1 { start := 0#usize, «end» := i8 } self2.plan
        self2.store self2.names keys1 regions used
    ok (core.result.Result.Ok (),
      { self2 with plan := p, store := s, dropped := v5 })

/-- [seed_engine::run::after::{seed_engine::run::Run}::opened]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.opened
  (keys1 : keys.Keys) (name1 : Array Std.U8 64#usize)
  (names : Slice (Array Std.U8 64#usize)) (plan : program.Plan)
  (without : Std.U64) :
  Result (core.result.Result run.Run Abort)
  := do
  let i ← rule.NAMES
  let b ← rule.off without i
  let i1 ← if b
           then ok 0#usize
           else ok (Slice.len names)
  let twice ← run.after.twice names i1
  if twice
  then ok (core.result.Result.Err Abort.Order)
  else
    if plan.run
    then
      let b1 ← program.covering.Plan.serves plan keys1
      if b1
      then
        let i2 ← plan.parties.preparers >>> keys1.me
        let i3 ← lift (i2 &&& 1#u32)
        if i3 = 0#u32
        then ok (core.result.Result.Err Abort.Order)
        else
          let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 128#usize
          let run1 ←
            run.Run.empty keys1 name1 plan
              {
                points := (alloc.vec.Vec.new store.Data),
                values := (alloc.vec.Vec.new store.Data),
                publics := (alloc.vec.Vec.new store.Data),
                handed := (alloc.vec.Vec.new store.Data),
                stars :=
                  (alloc.vec.Vec.new
                    ((program.Wire
                    ×
                    program.Wire)
                    ×
                    store.Data))
              } v without
          let v1 ← alloc.vec.Vec.clear Global run1.kept
          let v2 ←
            alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
              core.clone.CloneU8) names
          let (r, run2) ←
            run.after.Run.extend
              { run1 with stage := run.Stage.Ready, kept := v1, names := v2 }
              keys1 0#usize
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok run2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              run.Run (core.convert.FromSame Abort) residual
      else ok (core.result.Result.Err Abort.Order)
    else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::run::after::{seed_engine::run::Run}::open]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.open
  (keys1 : keys.Keys) (name1 : Array Std.U8 64#usize)
  (names : Slice (Array Std.U8 64#usize)) (plan : program.Plan) :
  Result (core.result.Result run.Run Abort)
  := do
  let b ← program.firm.Plan.is_firm plan
  if b
  then ok (core.result.Result.Err Abort.Order)
  else run.after.Run.opened keys1 name1 names plan 0#u64

/-- [seed_engine::run::nothing]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.nothing_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out store.Data.None
    ok (cont (iter1, out1))

/-- [seed_engine::run::nothing]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.nothing_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => run.nothing_loop.body iter1 out1)
    (iter, out)

/-- [seed_engine::run::nothing]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.nothing (count : Std.Usize) : Result (alloc.vec.Vec store.Data) := do
  let out := alloc.vec.Vec.with_capacity store.Data count
  run.nothing_loop { start := 0#usize, «end» := count } out

/-- [seed_engine::run::{seed_engine::run::Run}::stop]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.stop (self : run.Run) : Result run.Run := do
  let i := alloc.vec.Vec.len self.plan.nodes
  let v ← run.nothing i
  let i1 := alloc.vec.Vec.len self.plan.nodes
  let v1 ← run.nothing i1
  let i2 := alloc.vec.Vec.len self.plan.steps
  let v2 ← run.nothing i2
  let v3 ← alloc.vec.Vec.clear Global self.store.stars
  let v4 ← alloc.vec.Vec.clear Global self.active
  let v5 ← alloc.vec.Vec.clear Global self.claims
  let v6 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.kept
  let v7 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.lists
  run.firm.Run.stop_firm
    {
      self
        with
        stage := run.Stage.Stopped,
        store :=
          {
            self.store
              with
              points := v, values := v1, handed := v2, stars := v3
          },
        link := none,
        claims := v5,
        kept := v6,
        lists := v7,
        active := v4
    }

/-- [seed_engine::run::{seed_engine::run::Run}::ends]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.ends
  {T : Type} (self : run.Run) (result : core.result.Result T Abort) :
  Result ((core.result.Result T Abort) × run.Run)
  := do
  let b ← core.result.Result.is_err result
  if b
  then let self1 ← run.Run.stop self
       ok (result, self1)
  else ok (result, self)

/-- [seed_engine::run::{seed_engine::run::Run}::fits]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.fits (self : run.Run) (keys1 : keys.Keys) : Result Bool := do
  let b ← sealed.Keys.prints keys1 self.print
  if b
  then
    if keys1.me = self.me
    then
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 keys1.name
          self.setup
      if b1
      then
        keys.Terms.Insts.CoreCmpPartialEqTerms.eq keys1.terms self.plan.terms
      else ok false
    else ok false
  else ok false

/-- [seed_engine::run::after::{seed_engine::run::Run}::grow]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.grow
  (self : run.Run) (keys1 : keys.Keys) (plan : program.Plan) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let b := core.option.Option.is_some self.firm
  if b
  then
    let p ← run.firm.Run.phase self
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        run.firm.Phase.Insts.CoreCmpPartialEqPhase p run.firm.Phase.Working
    if b1
    then ok (core.result.Result.Err Abort.Order, self)
    else
      let b2 ←
        run.Stage.Insts.CoreCmpPartialEqStage.eq self.stage run.Stage.Ready
      let (self1, result) ←
        if b2
        then
          do
          let b3 ← run.Run.fits self keys1
          if b3
          then
            let b4 ← program.runs.Plan.extends plan self.plan self.done
            if b4
            then
              let regions := alloc.vec.Vec.len self.plan.regions
              let (result1, self2) ←
                run.after.Run.extend { self with plan } keys1 regions
              ok (self2, result1)
            else ok (self, core.result.Result.Err Abort.Order)
          else ok (self, core.result.Result.Err Abort.Order)
        else ok (self, core.result.Result.Err Abort.Order)
      run.Run.ends self1 result
  else
    let b1 ←
      run.Stage.Insts.CoreCmpPartialEqStage.eq self.stage run.Stage.Ready
    let (self1, result) ←
      if b1
      then
        do
        let b2 ← run.Run.fits self keys1
        if b2
        then
          let b3 ← program.runs.Plan.extends plan self.plan self.done
          if b3
          then
            let regions := alloc.vec.Vec.len self.plan.regions
            let (result1, self2) ←
              run.after.Run.extend { self with plan } keys1 regions
            ok (self2, result1)
          else ok (self, core.result.Result.Err Abort.Order)
        else ok (self, core.result.Result.Err Abort.Order)
      else ok (self, core.result.Result.Err Abort.Order)
    run.Run.ends self1 result

/-- [seed_engine::run::after::{seed_engine::run::Run}::fold_active]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.Run.fold_active_loop.body
  (p : program.Plan) (s : store.Store) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec run.after.Active)
  (coins : mldsa.keccak.Stream) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    run.after.Active) × mldsa.keccak.Stream × Bool) (program.Plan ×
    (alloc.vec.Vec run.after.Active) × mldsa.keccak.Stream × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, v, coins, good))
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        run.after.Active) v i
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.runs.Checked) p.checks a.check
    let folds ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        c.folds a.ring
    if good
    then
      let i1 ← r - folds.weighed
      let i2 := alloc.vec.Vec.len folds.levels
      if i1 <= i2
      then
        let i3 ← r - folds.weighed
        let i4 ← i3 - 1#usize
        let (good1, c1, coins1) ← check.Claim.fold a.claim p folds s i4 coins
        let v1 := index_mut_back { a with claim := c1 }
        ok (cont (iter1, v1, coins1, good1))
      else let v1 := index_mut_back a
           ok (cont (iter1, v1, coins, true))
    else let v1 := index_mut_back a
         ok (cont (iter1, v1, coins, false))

/-- [seed_engine::run::after::{seed_engine::run::Run}::fold_active]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.Run.fold_active_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (v : alloc.vec.Vec run.after.Active) (r : Std.Usize)
  (coins : mldsa.keccak.Stream) (good : Bool) :
  Result (program.Plan × (alloc.vec.Vec run.after.Active) × mldsa.keccak.Stream
    × Bool)
  := do
  loop
    (fun (iter1, v1, coins1, good1) => run.after.Run.fold_active_loop.body p s
      r iter1 v1 coins1 good1)
    (iter, v, coins, good)

/-- [seed_engine::run::after::{seed_engine::run::Run}::fold_active]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.fold_active
  (self : run.Run) (r : Std.Usize) (coins : mldsa.keccak.Stream) :
  Result (Bool × run.Run × mldsa.keccak.Stream)
  := do
  let i := alloc.vec.Vec.len self.active
  let (p, v, coins1, good) ←
    run.after.Run.fold_active_loop { start := 0#usize, «end» := i } self.plan
      self.store self.active r coins true
  ok (good, { self with plan := p, active := v }, coins1)

/-- [seed_engine::run::after::{seed_engine::run::Run}::left_active]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.left_active
  (self : run.Run) (i : Std.Usize) : Result run.Run := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      run.after.Active) self.active i
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.runs.Checked) self.plan.checks a.check
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      c.folds a.ring
  match f.last with
  | none => ok self
  | some p =>
    let (_, place) := p
    let i1 ← program.Plan.round self.plan place
    let i2 ← self.done + 1#usize
    if i1 = i2
    then
      let d ← check.Claim.left a.claim
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) self.store.handed place
      let v := index_mut_back d
      ok { self with store := { self.store with handed := v } }
    else ok self

/-- [seed_engine::run::after::{seed_engine::run::Run}::level_active]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.level_active
  (self : run.Run) (i : Std.Usize) : Result run.Run := do
  let (a, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      run.after.Active) self.active i
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.runs.Checked) self.plan.checks a.check
  let folds ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      c.folds a.ring
  let level ← self.done - folds.weighed
  let i1 := alloc.vec.Vec.len folds.levels
  if level < i1
  then
    let (d, c1) ← check.Claim.values a.claim self.plan folds self.store level
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Place)
        folds.levels level
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) self.store.handed p
    let v := index_mut_back1 d
    let v1 := index_mut_back { a with claim := c1 }
    ok { self with store := { self.store with handed := v }, active := v1 }
  else let v := index_mut_back a
       ok { self with active := v }

/-- [seed_engine::run::after::{seed_engine::run::Run}::begin_ring]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.begin_ring
  (self : run.Run) (check1 : Std.Usize) (ring : Std.Usize) :
  Result run.Run
  := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.runs.Checked) self.plan.checks check1
  let folds ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      c.folds ring
  match self.coins with
  | none => ok self
  | some coins =>
    if folds.weighed = self.done
    then
      let (c1, coins1) ←
        check.Claim.batch self.plan folds self.store coins self.without
      let v ←
        run.after.enter self.active { check := check1, ring, claim := c1 }
      ok { self with coins := (some coins1), active := v }
    else ok self

/-- [seed_engine::run::after::{seed_engine::run::Run}::begin_check]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.Run.begin_check_loop.body
  (check1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run) run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some ring =>
    let self1 ← run.after.Run.begin_ring self check1 ring
    ok (cont (iter1, self1))

/-- [seed_engine::run::after::{seed_engine::run::Run}::begin_check]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.Run.begin_check_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (check1 : Std.Usize)
  :
  Result run.Run
  := do
  loop
    (fun (iter1, self1) => run.after.Run.begin_check_loop.body check1 iter1
      self1)
    (iter, self)

/-- [seed_engine::run::after::{seed_engine::run::Run}::begin_check]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.begin_check
  (self : run.Run) (check1 : Std.Usize) : Result run.Run := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.runs.Checked) self.plan.checks check1
  let i := alloc.vec.Vec.len c.folds
  run.after.Run.begin_check_loop { start := 0#usize, «end» := i } self check1

/-- [seed_engine::run::after::{seed_engine::run::Run}::prepare_active]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.Run.prepare_active_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run) run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some check1 =>
    let self1 ← run.after.Run.begin_check self check1
    ok (cont (iter1, self1))

/-- [seed_engine::run::after::{seed_engine::run::Run}::prepare_active]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.Run.prepare_active_loop0
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) :
  Result run.Run
  := do
  loop
    (fun (iter1, self1) => run.after.Run.prepare_active_loop0.body iter1 self1)
    (iter, self)

/-- [seed_engine::run::after::{seed_engine::run::Run}::prepare_active]: loop body 1:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.Run.prepare_active_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run) run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ← run.after.Run.level_active self i
    let self2 ← run.after.Run.left_active self1 i
    ok (cont (iter1, self2))

/-- [seed_engine::run::after::{seed_engine::run::Run}::prepare_active]: loop 1:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.Run.prepare_active_loop1
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) :
  Result run.Run
  := do
  loop
    (fun (iter1, self1) => run.after.Run.prepare_active_loop1.body iter1 self1)
    (iter, self)

/-- [seed_engine::run::after::{seed_engine::run::Run}::prepare_active]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.prepare_active (self : run.Run) : Result run.Run := do
  let i := alloc.vec.Vec.len self.plan.checks
  let self1 ←
    run.after.Run.prepare_active_loop0 { start := 0#usize, «end» := i } self
  let i1 := alloc.vec.Vec.len self1.active
  run.after.Run.prepare_active_loop1 { start := 0#usize, «end» := i1 } self1

/-- [seed_engine::run::plain_part]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.plain_part
  (store1 : store.Store) (step : program.Step) (handed : store.Data)
  (weight : terms.Weight) :
  Result terms.Part
  := do
  match step.kind with
  | program.Kind.Input _ => terms.term store1 step handed weight
  | program.Kind.Note _ =>
    let b ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Short
    if b
    then
      let s ← store.Data.residues handed
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      ok (terms.Part.Short v)
    else
      let s ← store.Data.residues handed
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      ok (terms.Part.Values v)
  | program.Kind.Kept => terms.term store1 step handed weight
  | program.Kind.Open => terms.term store1 step handed weight
  | program.Kind.Loose _ => terms.term store1 step handed weight
  | program.Kind.Sum =>
    let s ← store.Data.residues handed
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    ok (terms.Part.Values v)
  | program.Kind.Cut _ =>
    let s ← store.Data.residues handed
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    ok (terms.Part.Values v)

/-- [seed_engine::run::masked]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.masked (store1 : store.Store) (step : program.Step) : Result Bool := do
  match step.mask with
  | none => ok true
  | some mask => let d ← store.Store.point store1 mask
                 store.Data.is_some d

/-- [seed_engine::run::{seed_engine::run::Run}::term]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.term
  (self : run.Run) (place : Std.Usize) (handed : store.Data)
  (weight : terms.Weight) :
  Result ((core.result.Result terms.Part Abort) × run.Run)
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let b ← run.masked self.store step
  let b1 := core.option.Option.is_some step.form
  let b2 ← store.Data.is_some handed
  if b && (b1 || b2)
  then
    match step.ring with
    | program.Ring.Bit =>
      let p ← run.plain_part self.store step handed weight
      ok (core.result.Result.Ok p, self)
    | program.Ring.Residue =>
      let p ← run.plain_part self.store step handed weight
      ok (core.result.Result.Ok p, self)
    | program.Ring.K =>
      let p ← run.plain_part self.store step handed weight
      ok (core.result.Result.Ok p, self)
    | program.Ring.F =>
      let p ← run.plain_part self.store step handed weight
      ok (core.result.Result.Ok p, self)
    | program.Ring.Z n =>
      let (points, s) ← terms.ring_form self.small self.store step n
      let s1 := alloc.vec.Vec.deref points
      let out ← gr.first self.small s1 weight.ring
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes) points
      ok (core.result.Result.Ok (terms.Part.Wide out n),
        { self with store := s })
    | program.Ring.L n =>
      let mask ←
        match step.mask with
        | none => ok (Array.to_slice (Std.Array.empty lam.Lam))
        | some mask1 =>
          do
          let d ← store.Store.point self.store mask1
          store.Data.l d
      let s ← store.Data.l handed
      let s1 := alloc.vec.Vec.deref self.z
      let l ← lam.Lam.embed s1 weight.ring n
      let p ← terms.weigh_l s mask l n
      ok (core.result.Result.Ok p, self)
    | program.Ring.P =>
      let p ← run.plain_part self.store step handed weight
      ok (core.result.Result.Ok p, self)
    | program.Ring.Six =>
      let p ← run.plain_part self.store step handed weight
      ok (core.result.Result.Ok p, self)
    | program.Ring.Short =>
      let p ← run.plain_part self.store step handed weight
      ok (core.result.Result.Ok p, self)
    | program.Ring.P26 =>
      let p ← run.plain_part self.store step handed weight
      ok (core.result.Result.Ok p, self)
    | program.Ring.Large =>
      let i ← large.lagrange step.senders self.me
      let p ← terms.large.term self.store step handed i
      ok (core.result.Result.Ok p, self)
    | program.Ring.Large6 =>
      let i ← large.lagrange step.senders self.me
      let p ← terms.large.term self.store step handed i
      ok (core.result.Result.Ok p, self)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::run::{seed_engine::run::Run}::weight]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.weight_loop.body
  (p : program.Plan) (i : Std.Usize) (v : alloc.vec.Vec terms.Weight)
  (panel : Std.U32) (slot : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (terms.Weight ×
    program.Plan × (alloc.vec.Vec terms.Weight)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let weight ← terms.Weight.new p.terms panel i slot
    let v1 ← alloc.vec.Vec.push v weight
    ok (done (weight, p, v1))
  | some i1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice terms.Weight)
        v i1
    if w.panel = panel
    then
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          terms.Weight) v i1
      if w1.slot = slot
      then
        let weight ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            terms.Weight) v i1
        ok (done (weight, p, v))
      else ok (cont iter1)
    else ok (cont iter1)

/-- [seed_engine::run::{seed_engine::run::Run}::weight]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.weight_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (i : Std.Usize)
  (v : alloc.vec.Vec terms.Weight) (panel : Std.U32) (slot : Std.Usize) :
  Result (terms.Weight × program.Plan × (alloc.vec.Vec terms.Weight))
  := do
  loop
    (fun iter1 => run.Run.weight_loop.body p i v panel slot iter1)
    iter

/-- [seed_engine::run::{seed_engine::run::Run}::weight]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.weight
  (self : run.Run) (panel : Std.U32) (slot : Std.Usize) :
  Result (terms.Weight × run.Run)
  := do
  let i := alloc.vec.Vec.len self.panels
  let (w, p, v) ←
    run.Run.weight_loop { start := 0#usize, «end» := i } self.plan self.me
      self.panels panel slot
  ok (w, { self with plan := p, panels := v })

/-- [seed_engine::run::list]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.list
  (store1 : store.Store) (mask : program.Wire) (out : program.Wire)
  (count : Std.Usize) :
  Result (core.result.Result terms.Part Abort)
  := do
  let d ← store.Store.value store1 out
  let b ← store.Data.is_some d
  if b
  then
    let d1 ← store.Store.value store1 mask
    let b1 ← store.Data.is_some d1
    if b1
    then
      let d2 ← store.Store.value store1 out
      let d3 ← store.Store.value store1 mask
      let p ← terms.list d2 d3 count
      ok (core.result.Result.Ok p)
    else ok (core.result.Result.Err Abort.Order)
  else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::run::input]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.input
  (step : program.Step) : Result (Option (program.Wire × program.Wire)) := do
  match step.kind with
  | program.Kind.Input _ =>
    match step.mask with
    | none => ok none
    | some mask =>
      match step.out with
      | none => ok none
      | some out => ok (some (mask, out))
  | program.Kind.Note _ => ok none
  | program.Kind.Kept => ok none
  | program.Kind.Open => ok none
  | program.Kind.Loose _ => ok none
  | program.Kind.Sum => ok none
  | program.Kind.Cut _ => ok none

/-- [seed_engine::run::{seed_engine::run::Run}::first_part]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.first_part
  (self : run.Run) (place : Std.Usize) :
  Result ((core.result.Result terms.Part Abort) × run.Run)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let (weight, self1) ← run.Run.weight self s.senders s1.slot
  let (d, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self1.store.handed place
  let (handed, d1) := core.mem.replace d store.Data.None
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self1.plan.steps place
  let o ← run.input s2
  match o with
  | none =>
    let v := index_mut_back d1
    run.Run.term { self1 with store := { self1.store with handed := v } } place
      handed weight
  | some p =>
    let (mask, out) := p
    let v := index_mut_back d1
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self1.plan.steps place
    let r ← run.list { self1.store with handed := v } mask out s3.count
    ok (r, { self1 with store := { self1.store with handed := v } })

/-- [seed_engine::run::{seed_engine::run::Run}::add_further]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.add_further
  (self : run.Run) (place : Std.Usize) (k1 : Std.Usize) (out : terms.Part) :
  Result (run.Run × terms.Part)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
      s.parts k1
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let (weight, self1) ← run.Run.weight self s1.senders n.slot
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self1.plan.steps place
  let p ← terms.further self1.store s2 w weight
  let out1 ← terms.Part.join out p
  ok (self1, out1)

/-- [seed_engine::run::{seed_engine::run::Run}::part]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.part_loop.body
  (place : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  (out : terms.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run × terms.Part)
    (run.Run × terms.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some k1 =>
    let (self1, out1) ← run.Run.add_further self place k1 out
    ok (cont (iter1, self1, out1))

/-- [seed_engine::run::{seed_engine::run::Run}::part]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.part_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (place : Std.Usize)
  (out : terms.Part) :
  Result (run.Run × terms.Part)
  := do
  loop
    (fun (iter1, self1, out1) => run.Run.part_loop.body place iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::run::{seed_engine::run::Run}::part]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.part
  (self : run.Run) (place : Std.Usize) :
  Result ((core.result.Result terms.Part Abort) × run.Run)
  := do
  let (r, self1) ← run.Run.first_part self place
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self1.plan.steps place
    let i := alloc.vec.Vec.len s.parts
    let (self2, out) ←
      run.Run.part_loop { start := 0#usize, «end» := i } self1 place val
    ok (core.result.Result.Ok out, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        terms.Part (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [seed_engine::run::{seed_engine::run::Run}::gather]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.gather
  (self : run.Run) (place : Std.Usize) (mine : run.Mine) :
  Result ((core.result.Result Unit Abort) × run.Run × run.Mine)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let b := core.option.Option.is_some s1.packed
  if b
  then
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps place
    let b1 ← run.masked self.store s2
    if b1
    then ok (core.result.Result.Ok (), self, mine)
    else ok (core.result.Result.Err Abort.Order, self, mine)
  else
    let i ← s.senders >>> self.me
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let (r, self1) ← run.Run.part self place
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i2 ← 1#u32 <<< self.me
        let mine1 ←
          if s.senders != i2
          then
            do
            let i3 ← terms.Part.pad_bytes val
            let i4 ← mine.room + i3
            ok { mine with room := i4 }
          else ok mine
        let v ← alloc.vec.Vec.push mine1.parts val
        let v1 ← alloc.vec.Vec.push mine1.places place
        let i3 ← 1#u32 <<< self.me
        let i4 ← lift (~~~ i3)
        let i5 ← lift (s.senders &&& i4)
        let i6 ← lift (mine1.others ||| i5)
        ok (core.result.Result.Ok (), self1,
          { mine1 with places := v1, parts := v, others := i6 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, self1, mine)
    else ok (core.result.Result.Ok (), self, mine)

/-- [seed_engine::run::{seed_engine::run::Run}::gather_all]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.gather_all_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (mine : run.Mine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run × run.Mine)
    ((core.result.Result Unit Abort) × run.Run × run.Mine))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, mine))
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.plan.rounds self.done
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let (r, self1, mine1) ← run.Run.gather self i1 mine
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, mine1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, self1, mine1))

/-- [seed_engine::run::{seed_engine::run::Run}::gather_all]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.gather_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (mine : run.Mine) :
  Result ((core.result.Result Unit Abort) × run.Run × run.Mine)
  := do
  loop
    (fun (iter1, self1, mine1) => run.Run.gather_all_loop.body iter1 self1
      mine1)
    (iter, self, mine)

/-- [seed_engine::run::{seed_engine::run::Run}::gather_all]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.gather_all
  (self : run.Run) (mine : run.Mine) :
  Result ((core.result.Result Unit Abort) × run.Run × run.Mine)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.rounds self.done
  let i := alloc.vec.Vec.len v
  run.Run.gather_all_loop { start := 0#usize, «end» := i } self mine

/-- [seed_engine::run::cells]: loop body 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.cells_loop0_loop0.body
  (terms1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (top : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some k1 =>
    let i ← mldsa.ring.Q - 2#u32
    let i1 ← Slice.index_usize terms1 k1
    let i2 ← lift (core.num.U32.wrapping_sub i i1)
    let top1 ← lift (top ||| i2)
    ok (cont (iter1, top1))

/-- [seed_engine::run::cells]: loop 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.cells_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (terms1 : Slice Std.U32)
  (top : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, top1) => run.cells_loop0_loop0.body terms1 iter1 top1)
    (iter, top)

/-- [seed_engine::run::cells]: loop body 2:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.cells_loop0_loop1.body
  (terms1 : Slice Std.U32) (i : Std.Usize) (keep : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i1 ← Slice.index_usize terms1 k1
    let i2 ← 13#usize - i
    let i3 ← i1 >>> i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i4 1074791426#u64)
    let i6 ← i5 >>> 40#i32
    let i7 ← lift (UScalar.cast .U32 i6)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out k1
    let i8 ← lift (i7 &&& keep)
    let out1 := index_mut_back i8
    ok (cont (iter1, out1))

/-- [seed_engine::run::cells]: loop 2:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.cells_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (terms1 : Slice Std.U32)
  (i : Std.Usize) (out : alloc.vec.Vec Std.U32) (keep : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => run.cells_loop0_loop1.body terms1 i keep iter1 out1)
    (iter, out)

/-- [seed_engine::run::cells]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.cells_loop0.body
  (terms1 : Slice Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (voids : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (voids, out))
  | some i2 =>
    let i3 ← i * i2
    let i4 ← i2 + 1#usize
    let i5 ← i * i4
    let top ← run.cells_loop0_loop0 { start := i3, «end» := i5 } terms1 0#u32
    let i6 ← top >>> 31#i32
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← i2 % 64#usize
    let i9 ← i7 <<< i8
    let i10 ← i2 / 64#usize
    let (i11, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        voids i10
    let i12 ← lift (i11 ||| i9)
    let i13 ← top >>> 31#i32
    let keep ← lift (core.num.U32.wrapping_sub i13 1#u32)
    let (i14, black_box_back) ← core.hint.black_box keep
    let i15 ← i * i2
    let i16 ← i2 + 1#usize
    let i17 ← i * i16
    let keep1 := black_box_back i14
    let voids1 := index_mut_back i12
    let out1 ←
      run.cells_loop0_loop1 { start := i15, «end» := i17 } terms1 i1 out keep1
    ok (cont (iter1, voids1, out1))

/-- [seed_engine::run::cells]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.cells_loop0
  (iter : core.ops.range.Range Std.Usize) (terms1 : Slice Std.U32)
  (i : Std.Usize) (i1 : Std.Usize) (voids : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, voids1, out1) => run.cells_loop0.body terms1 i i1 iter1 voids1
      out1)
    (iter, voids, out)

/-- [seed_engine::run::cells]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.cells
  (terms1 : Slice Std.U32) (cut : program.Cut) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len terms1
  let groups ← i / cut.group
  let i1 ← core.num.Usize.div_ceil groups 64#usize
  let voids ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 := Slice.len terms1
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  run.cells_loop0 { start := 0#usize, «end» := groups } terms1 cut.group
    cut.bits voids out

/-- [seed_engine::run::put]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.put
  (out : alloc.vec.Vec Std.U8) (part : terms.Part) (ring : program.Ring)
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match part with
  | terms.Part.Bytes x =>
    let s := alloc.vec.Vec.deref x
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
    if b
    then
      let b1 ← core.num.Usize.is_multiple_of count 8#usize
      if b1
      then ok out1
      else
        let i := alloc.vec.Vec.len out1
        let last ← i - 1#usize
        let i1 ← count % 8#usize
        let i2 ← 1#u8 <<< i1
        let i3 ← i2 - 1#u8
        let (i4, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.U8) out1 last
        let i5 ← lift (i4 &&& i3)
        ok (index_mut_back i5)
    else ok out1
  | terms.Part.Values x =>
    let s := alloc.vec.Vec.deref x
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.F
    wire.put_ring out s b
  | terms.Part.Wide x n => let s := alloc.vec.Vec.deref x
                           wire.put_wide out s n
  | terms.Part.Primes x =>
    let s := alloc.vec.Vec.deref x
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Six
    prime.put_ring out s b
  | terms.Part.Short x =>
    let s := alloc.vec.Vec.deref x
    wire.put_values out s 10#usize
  | terms.Part.Large x =>
    let s := alloc.vec.Vec.deref x
    wire.put_wide out s 49#usize

/-- [seed_engine::run::write_cut]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.write_cut
  (step : program.Step) (cut : program.Cut) (part : terms.Part)
  (out : alloc.vec.Vec Std.U8) (lists : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  match part with
  | terms.Part.Bytes _ =>
    let out1 ← run.put out part step.ring step.count
    ok (out1, lists)
  | terms.Part.Values terms1 =>
    let «from» := alloc.vec.Vec.len out
    let s := alloc.vec.Vec.deref terms1
    let (voids, cells) ← run.cells s cut
    let s1 := alloc.vec.Vec.deref voids
    let i ← step.count / cut.group
    let out1 ← wire.put_bits out s1 i
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out1 { start := «from» }
    let lists1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 lists s2
    let s3 := alloc.vec.Vec.deref cells
    let out2 ← wire.put_values out1 s3 cut.bits
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) voids
    let z1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) cells
    core.mem.drop (z, z1)
    ok (out2, lists1)
  | terms.Part.Wide _ _ =>
    let out1 ← run.put out part step.ring step.count
    ok (out1, lists)
  | terms.Part.Primes _ =>
    let out1 ← run.put out part step.ring step.count
    ok (out1, lists)
  | terms.Part.Short _ =>
    let out1 ← run.put out part step.ring step.count
    ok (out1, lists)
  | terms.Part.Large _ =>
    let out1 ← run.put out part step.ring step.count
    ok (out1, lists)

/-- [seed_engine::run::write]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.write
  (step : program.Step) (part : terms.Part) (out : alloc.vec.Vec Std.U8)
  (lists : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  match step.kind with
  | program.Kind.Input _ =>
    let «from» := alloc.vec.Vec.len out
    let out1 ← run.put out part step.ring step.count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out1 { start := «from» }
    let lists1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 lists s
    ok (out1, lists1)
  | program.Kind.Note _ =>
    let «from» := alloc.vec.Vec.len out
    let out1 ← run.put out part step.ring step.count
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out1 { start := «from» }
    let lists1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 lists s
    ok (out1, lists1)
  | program.Kind.Kept =>
    let out1 ← run.put out part step.ring step.count
    ok (out1, lists)
  | program.Kind.Open =>
    let out1 ← run.put out part step.ring step.count
    ok (out1, lists)
  | program.Kind.Loose _ =>
    let out1 ← run.put out part step.ring step.count
    ok (out1, lists)
  | program.Kind.Sum =>
    let out1 ← run.put out part step.ring step.count
    ok (out1, lists)
  | program.Kind.Cut cut => run.write_cut step cut part out lists

/-- [seed_engine::run::pad_part]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.pad_part_loop.body
  (these : Slice Std.Usize) (senders : Std.U32) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pads1 : pads.Pads)
  (part : terms.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pads.Pads ×
    terms.Part) (pads.Pads × terms.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads1, part))
  | some k1 =>
    let i ← Slice.index_usize these k1
    let i1 ← senders >>> i
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then
      let i3 ← Slice.index_usize these k1
      let (pads2, part1) ← pads.Pads.add pads1 k1 part (me < i3)
      ok (cont (iter1, pads2, part1))
    else ok (cont (iter1, pads1, part))

/-- [seed_engine::run::pad_part]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.pad_part_loop
  (iter : core.ops.range.Range Std.Usize) (pads1 : pads.Pads)
  (these : Slice Std.Usize) (senders : Std.U32) (me : Std.Usize)
  (part : terms.Part) :
  Result (pads.Pads × terms.Part)
  := do
  loop
    (fun (iter1, pads2, part1) => run.pad_part_loop.body these senders me iter1
      pads2 part1)
    (iter, pads1, part)

/-- [seed_engine::run::pad_part]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.pad_part
  (pads1 : pads.Pads) (these : Slice Std.Usize) (senders : Std.U32)
  (me : Std.Usize) (part : terms.Part) :
  Result (pads.Pads × terms.Part)
  := do
  let i := Slice.len these
  run.pad_part_loop { start := 0#usize, «end» := i } pads1 these senders me
    part

/-- [seed_engine::run::pad_parts]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.pad_parts_loop.body
  (keys1 : keys.Keys) (steps : Slice program.Step) (these : Slice Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec terms.Part) (pads1 : pads.Pads) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    terms.Part) × pads.Pads) (alloc.vec.Vec terms.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s ← Slice.index_usize steps i1
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        terms.Part) v1 i
    let (pads2, p1) ← run.pad_part pads1 these s.senders keys1.me p
    let v2 := index_mut_back p1
    ok (cont (iter1, v2, pads2))

/-- [seed_engine::run::pad_parts]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.pad_parts_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (steps : Slice program.Step) (these : Slice Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec terms.Part)
  (pads1 : pads.Pads) :
  Result (alloc.vec.Vec terms.Part)
  := do
  loop
    (fun (iter1, v2, pads2) => run.pad_parts_loop.body keys1 steps these v
      iter1 v2 pads2)
    (iter, v1, pads1)

/-- [seed_engine::run::pad_parts]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.pad_parts
  (keys1 : keys.Keys) (steps : Slice program.Step) (these : Slice Std.Usize)
  (r : Std.Usize) (view : Array Std.U8 64#usize) (mine : run.Mine) :
  Result run.Mine
  := do
  let pads1 ← pads.Pads.new keys1 these r view mine.room
  let i := alloc.vec.Vec.len mine.places
  let v ←
    run.pad_parts_loop { start := 0#usize, «end» := i } keys1 steps these
      mine.places mine.parts pads1
  ok { mine with parts := v }

/-- [seed_engine::run::pad_round]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.pad_round_loop.body
  (keys1 : keys.Keys) (steps : Slice program.Step) (r : Std.Usize)
  (view : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (mine : run.Mine) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Mine) run.Mine)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mine)
  | some first =>
    let i ← lanes.LANES * first
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.Usize) others { start := i }
    let i1 := Slice.len rest
    let these ←
      if i1 < lanes.LANES
      then ok rest
      else
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) rest
          { «end» := lanes.LANES }
    let mine1 ← run.pad_parts keys1 steps these r view mine
    ok (cont (iter1, mine1))

/-- [seed_engine::run::pad_round]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.pad_round_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (steps : Slice program.Step) (r : Std.Usize) (view : Array Std.U8 64#usize)
  (mine : run.Mine) (others : alloc.vec.Vec Std.Usize) :
  Result run.Mine
  := do
  loop
    (fun (iter1, mine1) => run.pad_round_loop.body keys1 steps r view others
      iter1 mine1)
    (iter, mine)

/-- [seed_engine::run::pad_round]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.pad_round
  (keys1 : keys.Keys) (steps : Slice program.Step) (r : Std.Usize)
  (view : Array Std.U8 64#usize) (mine : run.Mine) :
  Result run.Mine
  := do
  let others ← program.members mine.others
  let i := alloc.vec.Vec.len others
  let i1 ← core.num.Usize.div_ceil i lanes.LANES
  run.pad_round_loop { start := 0#usize, «end» := i1 } keys1 steps r view mine
    others

/-- [seed_engine::run::{seed_engine::run::Run}::places]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.places_loop.body
  (p : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec terms.Part) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) (program.Plan × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, v2, out))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        p.steps i1
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice terms.Part) v1
        i
    let (out1, v3) ← run.write s p1 out v2
    ok (cont (iter1, v3, out1))

/-- [seed_engine::run::{seed_engine::run::Run}::places]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.places_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec terms.Part) (out : alloc.vec.Vec Std.U8) :
  Result (program.Plan × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v3, out1) => run.Run.places_loop.body p v1 v2 iter1 v3 out1)
    (iter, v, out)

/-- [seed_engine::run::{seed_engine::run::Run}::places]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.places
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run)
  := do
  let r ← self.done + 1#usize
  let (r1, self1, mine) ←
    run.Run.gather_all self
      {
        places := (alloc.vec.Vec.new Std.Usize),
        parts := (alloc.vec.Vec.new terms.Part),
        others := 0#u32,
        room := 0#usize
      }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← rule.ROUND_VIEW
    let b ← run.Run.holds self1 i
    let view ← if b
               then ok self1.g
               else ok self1.rid
    let s := alloc.vec.Vec.deref self1.plan.steps
    let mine1 ← run.pad_round keys1 s r view mine
    let i1 ← program.Plan.sent self1.plan r self.me
    let out := alloc.vec.Vec.with_capacity Std.U8 i1
    let i2 ← rule.COVERS
    let b1 ← run.Run.holds self1 i2
    let covered ← if b1
                  then ok (some view)
                  else ok none
    let out1 ← bundle.send keys1 self1.plan self1.store r covered out
    let (s1, out2) ←
      bundle.send_rings keys1 self1.plan self1.store r covered out1
    let self2 ← run.sealed.Run.room_for_lists { self1 with store := s1 }
    let v ← alloc.vec.Vec.clear Global self2.lists
    let i3 := alloc.vec.Vec.len mine1.places
    let (p, v1, out3) ←
      run.Run.places_loop { start := 0#usize, «end» := i3 } self2.plan v
        mine1.places mine1.parts out2
    ok (core.result.Result.Ok out3, { self2 with plan := p, lists := v1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r2, self1)

/-- [seed_engine::run::put_all]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.put_all_loop.body
  (parts : Slice terms.Part) (rings : Slice program.Ring)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Slice.index_usize parts i
    let r ← Slice.index_usize rings i
    let out1 ← run.put out p r 1#usize
    ok (cont (iter1, out1))

/-- [seed_engine::run::put_all]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.put_all_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (parts : Slice terms.Part) (rings : Slice program.Ring) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => run.put_all_loop.body parts rings iter1 out1)
    (iter, out)

/-- [seed_engine::run::put_all]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.put_all
  (out : alloc.vec.Vec Std.U8) (parts : Slice terms.Part)
  (rings : Slice program.Ring) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len rings
  run.put_all_loop { start := 0#usize, «end» := i } out parts rings

/-- [seed_engine::run::pad]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.pad_loop0.body
  (pad : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) pad i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) x
        i
    let i3 ← lift (i2 ^^^ i1)
    let x1 := index_mut_back i3
    ok (cont (iter1, x1))

/-- [seed_engine::run::pad]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.pad_loop0
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U8)
  (pad : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, x1) => run.pad_loop0.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::run::pad]: loop body 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.pad_loop1.body
  (add : Bool) (pad : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      if add
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
            i
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            pad i
        mldsa.ring.add i2 i3
      else
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
            i
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            pad i
        mldsa.ring.sub i2 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) x
        i
    let x1 := index_mut_back i1
    ok (cont (iter1, x1))

/-- [seed_engine::run::pad]: loop 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.pad_loop1
  (iter : core.ops.range.Range Std.Usize) (add : Bool)
  (x : alloc.vec.Vec Std.U32) (pad : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, x1) => run.pad_loop1.body add pad iter1 x1)
    (iter, x)

/-- [seed_engine::run::pad]: loop body 2:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.pad_loop2.body
  (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U64)) (mldsa.keccak.Stream × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, x))
  | some i =>
    let (pad, s1) ← prime.draw s
    let i1 ←
      if add
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x
            i
        prime.add i2 pad
      else
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x
            i
        prime.sub i2 pad
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) x
        i
    let x1 := index_mut_back i1
    ok (cont (iter1, s1, x1))

/-- [seed_engine::run::pad]: loop 2:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.pad_loop2
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (add : Bool) (x : alloc.vec.Vec Std.U64) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1, x1) => run.pad_loop2.body add iter1 s1 x1)
    (iter, s, x)

/-- [seed_engine::run::pad]: loop body 3:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.pad_loop3.body
  (add : Bool) (pad : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      if add
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
            i
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            pad i
        fp.add i2 i3
      else
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
            i
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            pad i
        fp.sub i2 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) x
        i
    let x1 := index_mut_back i1
    ok (cont (iter1, x1))

/-- [seed_engine::run::pad]: loop 3:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.pad_loop3
  (iter : core.ops.range.Range Std.Usize) (add : Bool)
  (x : alloc.vec.Vec Std.U32) (pad : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, x1) => run.pad_loop3.body add pad iter1 x1)
    (iter, x)

/-- [seed_engine::run::pad]: loop body 4:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.pad_loop4.body
  (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U64)) (mldsa.keccak.Stream × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, x))
  | some i =>
    let (pad, s1) ← large.draw s
    let i1 ←
      if add
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x
            i
        large.add i2 pad
      else
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x
            i
        large.sub i2 pad
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) x
        i
    let x1 := index_mut_back i1
    ok (cont (iter1, s1, x1))

/-- [seed_engine::run::pad]: loop 4:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.pad_loop4
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (add : Bool) (x : alloc.vec.Vec Std.U64) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1, x1) => run.pad_loop4.body add iter1 s1 x1)
    (iter, s, x)

/-- [seed_engine::run::pad]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.pad
  (part : terms.Part) (s : mldsa.keccak.Stream) (add : Bool) :
  Result (terms.Part × mldsa.keccak.Stream)
  := do
  match part with
  | terms.Part.Bytes x =>
    let i := alloc.vec.Vec.len x
    let pad ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let i1 := alloc.vec.Vec.len x
    let pad1 := deref_mut_back s3
    let x1 ← run.pad_loop0 { start := 0#usize, «end» := i1 } x pad1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) pad1
    ok (terms.Part.Bytes x1, s2)
  | terms.Part.Values x =>
    let i := alloc.vec.Vec.len x
    let pad ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
    let (s2, s3) ← hash.residues s s1
    let i1 := alloc.vec.Vec.len x
    let pad1 := deref_mut_back s3
    let x1 ← run.pad_loop1 { start := 0#usize, «end» := i1 } add x pad1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) pad1
    ok (terms.Part.Values x1, s2)
  | terms.Part.Wide x n =>
    let i := alloc.vec.Vec.len x
    let i1 ← wire.bytes i n
    let pad ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut x)
    let pad1 := deref_mut_back s3
    let s5 := alloc.vec.Vec.deref pad1
    let s6 ← wire.add_wide s4 s5 n add
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) pad1
    let x1 := deref_mut_back1 s6
    ok (terms.Part.Wide x1 n, s2)
  | terms.Part.Primes x =>
    let i := alloc.vec.Vec.len x
    let (s1, x1) ← run.pad_loop2 { start := 0#usize, «end» := i } s add x
    ok (terms.Part.Primes x1, s1)
  | terms.Part.Short x =>
    let i := alloc.vec.Vec.len x
    let pad ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
    let (s2, s3) ← fp.residues s s1
    let i1 := alloc.vec.Vec.len x
    let pad1 := deref_mut_back s3
    let x1 ← run.pad_loop3 { start := 0#usize, «end» := i1 } add x pad1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) pad1
    ok (terms.Part.Short x1, s2)
  | terms.Part.Large x =>
    let i := alloc.vec.Vec.len x
    let (s1, x1) ← run.pad_loop4 { start := 0#usize, «end» := i } s add x
    ok (terms.Part.Large x1, s1)

/-- [seed_engine::run::cover]: loop body 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.cover_loop0_loop0.body
  (keys1 : keys.Keys) (ends : Slice Std.Usize) (k1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parts : Slice terms.Part)
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice terms.Part) ×
    mldsa.keccak.Stream) (keys.Keys × (Slice terms.Part)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys1, parts))
  | some i =>
    let (p, index_mut_back) ← Slice.index_mut_usize parts i
    let i1 ← Slice.index_usize ends k1
    let (p1, s1) ← run.pad p s (keys1.me < i1)
    let s2 := index_mut_back p1
    ok (cont (iter1, s2, s1))

/-- [seed_engine::run::cover]: loop 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.cover_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (parts : Slice terms.Part) (ends : Slice Std.Usize) (k1 : Std.Usize)
  (s : mldsa.keccak.Stream) :
  Result (keys.Keys × (Slice terms.Part))
  := do
  loop
    (fun (iter1, parts1, s1) => run.cover_loop0_loop0.body keys1 ends k1 iter1
      parts1 s1)
    (iter, parts, s)

/-- [seed_engine::run::cover]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.cover_loop0.body
  (ends : Slice Std.Usize) (name1 : Std.U8) (view : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (parts : Slice terms.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keys.Keys × (Slice
    terms.Part)) (Slice terms.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some k1 =>
    let i ← Slice.index_usize ends k1
    let s ← lift (Array.to_slice (Array.make 1#usize [ name1 ]))
    let s1 ← lift (Array.to_slice view)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let s3 ← keys.Keys.stream keys1 i (Rust.toStr "seed-engine/verdict") s2
    let i1 := Slice.len parts
    let (keys2, parts1) ←
      run.cover_loop0_loop0 { start := 0#usize, «end» := i1 } keys1 parts ends
        k1 s3
    ok (cont (iter1, keys2, parts1))

/-- [seed_engine::run::cover]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.cover_loop0
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (parts : Slice terms.Part) (ends : Slice Std.Usize) (name1 : Std.U8)
  (view : Array Std.U8 64#usize) :
  Result (Slice terms.Part)
  := do
  loop
    (fun (iter1, keys2, parts1) => run.cover_loop0.body ends name1 view iter1
      keys2 parts1)
    (iter, keys1, parts)

/-- [seed_engine::run::cover]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.cover
  (keys1 : keys.Keys) (parts : Slice terms.Part) (ends : Slice Std.Usize)
  (name1 : Std.U8) (view : Array Std.U8 64#usize) :
  Result (Slice terms.Part)
  := do
  let i := Slice.len ends
  run.cover_loop0 { start := 0#usize, «end» := i } keys1 parts ends name1 view

/-- [seed_engine::run::blinds]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.blinds
  (folds : program.Folds) (s : Std.Usize) : Result program.Wire := do
  if s = 0#usize
  then ok folds.blinds
  else
    let i ← s - 1#usize
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
      folds.further i

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_p]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.blinded_p_loop.body
  (folds : program.Folds) (self : run.Run) (r : program.Ring)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec program.Place) (b : Bool)
  (o : Option (program.Wire × program.Place)) (n : Std.Usize)
  (w : program.Wire) (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec program.Alone) (b1 : Bool) (tested : Slice fp.P)
  («at» : Std.Usize) (w1 : terms.Weight)
  (iter : core.ops.range.Range Std.Usize) (sum : fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.P) fp.P)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done sum)
  | some s =>
    let w2 ←
      run.blinds
        {
          ring := r,
          small := v,
          whole := v1,
          weighed := i,
          blocks := v2,
          levels := v3,
          split := b,
          last := o,
          tested := n,
          blinds := w,
          further := v4,
          by_slot := v5,
          alone := b1
        } s
    let d ← store.Store.point self.store w2
    let s1 ← store.Data.p d
    let i1 ← «at» + folds.tested
    let blinds ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        fp.P) s1 { start := «at», «end» := i1 }
    let i2 ← folds.tested * s
    let i3 ← s + 1#usize
    let i4 ← folds.tested * i3
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        fp.P) tested { start := i2, «end» := i4 }
    let part ← fp.P.dot blinds s2
    let i5 ← fp.lagrange_at w1.panel self.me s
    let p ← fp.P.scale part i5
    let sum1 ← fp.P.plus sum p
    ok (cont (iter1, sum1))

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_p]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.blinded_p_loop
  (folds : program.Folds) (iter : core.ops.range.Range Std.Usize)
  (self : run.Run) (r : program.Ring) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec program.Place) (b : Bool)
  (o : Option (program.Wire × program.Place)) (n : Std.Usize)
  (w : program.Wire) (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec program.Alone) (b1 : Bool) (tested : Slice fp.P)
  («at» : Std.Usize) (w1 : terms.Weight) (sum : fp.P) :
  Result fp.P
  := do
  loop
    (fun (iter1, sum1) => run.Run.blinded_p_loop.body folds self r v v1 i v2 v3
      b o n w v4 v5 b1 tested «at» w1 iter1 sum1)
    (iter, sum)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_p]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.blinded_p
  (self : run.Run) (folds : program.Folds) (tested : Slice fp.P)
  («at» : Std.Usize) (w : terms.Weight) :
  Result terms.Part
  := do
  let i := alloc.vec.Vec.len folds.further
  let i1 ← 1#usize + i
  let sum ←
    run.Run.blinded_p_loop folds { start := 0#usize, «end» := i1 } self
      folds.ring folds.small folds.whole folds.weighed folds.blocks
      folds.levels folds.split folds.last folds.tested folds.blinds
      folds.further folds.by_slot folds.alone tested «at» w fp.P.ZERO
  let s ← lift (Array.to_slice sum)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let _ ← zeroize.Zeroize.Blanket.zeroize fp.P.Insts.ZeroizeDefaultIsZeroes sum
  ok (terms.Part.Short v)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_f]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.blinded_f_loop.body
  (folds : program.Folds) (r : program.Ring) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec program.Place) (b : Bool)
  (o : Option (program.Wire × program.Place)) (n : Std.Usize)
  (w : program.Wire) (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec program.Alone) (b1 : Bool) (tested : Slice fq.F)
  («at» : Std.Usize) (w1 : terms.Weight)
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run × fq.F) fq.F)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done sum)
  | some s =>
    let (self1, weight) ←
      if s = 0#usize
      then ok (self, w1.residue)
      else
        do
        let weight1 ← fq.lagrange_at w1.panel self.me s
        ok (self, weight1)
    let w2 ←
      run.blinds
        {
          ring := r,
          small := v,
          whole := v1,
          weighed := i,
          blocks := v2,
          levels := v3,
          split := b,
          last := o,
          tested := n,
          blinds := w,
          further := v4,
          by_slot := v5,
          alone := b1
        } s
    let d ← store.Store.point self1.store w2
    let s1 ← store.Data.f d
    let blinds ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s1
        { start := «at» }
    let i1 ← folds.tested * s
    let i2 ← s + 1#usize
    let i3 ← folds.tested * i2
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        fq.F) tested { start := i1, «end» := i3 }
    let f ← terms.blinded_f blinds s2
    let f1 ← fq.F.scale f weight
    let sum1 ← fq.F.plus sum f1
    ok (cont (iter1, self1, sum1))

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_f]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.blinded_f_loop
  (folds : program.Folds) (iter : core.ops.range.Range Std.Usize)
  (self : run.Run) (r : program.Ring) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec program.Place) (b : Bool)
  (o : Option (program.Wire × program.Place)) (n : Std.Usize)
  (w : program.Wire) (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec program.Alone) (b1 : Bool) (tested : Slice fq.F)
  («at» : Std.Usize) (w1 : terms.Weight) (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, self1, sum1) => run.Run.blinded_f_loop.body folds r v v1 i v2
      v3 b o n w v4 v5 b1 tested «at» w1 iter1 self1 sum1)
    (iter, self, sum)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_f]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.blinded_f
  (self : run.Run) (folds : program.Folds) (tested : Slice fq.F)
  («at» : Std.Usize) (w : terms.Weight) :
  Result terms.Part
  := do
  let i := alloc.vec.Vec.len folds.further
  let i1 ← 1#usize + i
  let sum ←
    run.Run.blinded_f_loop folds { start := 0#usize, «end» := i1 } self
      folds.ring folds.small folds.whole folds.weighed folds.blocks
      folds.levels folds.split folds.last folds.tested folds.blinds
      folds.further folds.by_slot folds.alone tested «at» w fq.F.ZERO
  let s ← lift (Array.to_slice sum)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let _ ← zeroize.Zeroize.Blanket.zeroize fq.F.Insts.ZeroizeDefaultIsZeroes sum
  ok (terms.Part.Values v)

/-- [seed_engine::run::{seed_engine::run::Run}::slot_weight]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.slot_weight
  (self : run.Run) (panel : Std.U32) (s : Std.Usize) : Result k.K := do
  let i ← keys.Terms.slot self.plan.terms s
  let i1 ← small.Small.lagrange_at self.small panel self.me i
  k.K.embed self.small i1

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_k]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.blinded_k_loop.body
  (folds : program.Folds) (self : run.Run) (r : program.Ring)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (v3 : alloc.vec.Vec program.Place) (b : Bool)
  (o : Option (program.Wire × program.Place)) (n : Std.Usize)
  (w : program.Wire) (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec program.Alone) (b1 : Bool) (tested : Slice k.K)
  («at» : Std.Usize) (w1 : terms.Weight)
  (iter : core.ops.range.Range Std.Usize) (sum : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done sum)
  | some s =>
    let weight ←
      if s = 0#usize
      then ok w1.k
      else run.Run.slot_weight self w1.panel s
    let w2 ←
      run.blinds
        {
          ring := r,
          small := v,
          whole := v1,
          weighed := i,
          blocks := v2,
          levels := v3,
          split := b,
          last := o,
          tested := n,
          blinds := w,
          further := v4,
          by_slot := v5,
          alone := b1
        } s
    let d ← store.Store.point self.store w2
    let s1 ← store.Data.k d
    let blinds ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) s1
        { start := «at» }
    let i1 ← folds.tested * s
    let i2 ← s + 1#usize
    let i3 ← folds.tested * i2
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        k.K) tested { start := i1, «end» := i3 }
    let k1 ← terms.blinded_k blinds s2
    let k2 ← k.K.times k1 weight
    let sum1 ← k.K.plus sum k2
    ok (cont (iter1, sum1))

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_k]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.blinded_k_loop
  (folds : program.Folds) (iter : core.ops.range.Range Std.Usize)
  (self : run.Run) (r : program.Ring) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i : Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec program.Place) (b : Bool)
  (o : Option (program.Wire × program.Place)) (n : Std.Usize)
  (w : program.Wire) (v4 : alloc.vec.Vec program.Wire)
  (v5 : alloc.vec.Vec program.Alone) (b1 : Bool) (tested : Slice k.K)
  («at» : Std.Usize) (w1 : terms.Weight) (sum : k.K) :
  Result k.K
  := do
  loop
    (fun (iter1, sum1) => run.Run.blinded_k_loop.body folds self r v v1 i v2 v3
      b o n w v4 v5 b1 tested «at» w1 iter1 sum1)
    (iter, sum)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_k]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.blinded_k
  (self : run.Run) (folds : program.Folds) (tested : Slice k.K)
  («at» : Std.Usize) (w : terms.Weight) :
  Result terms.Part
  := do
  let out := alloc.vec.Vec.with_capacity Std.U8 32#usize
  let i := alloc.vec.Vec.len folds.further
  let i1 ← 1#usize + i
  let sum ←
    run.Run.blinded_k_loop folds { start := 0#usize, «end» := i1 } self
      folds.ring folds.small folds.whole folds.weighed folds.blocks
      folds.levels folds.split folds.last folds.tested folds.blinds
      folds.further folds.by_slot folds.alone tested «at» w k.K.ZERO
  let out1 ← k.K.encode sum out
  let _ ← zeroize.Zeroize.Blanket.zeroize k.K.Insts.ZeroizeDefaultIsZeroes sum
  ok (terms.Part.Bytes out1)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_l]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.blinded_l_loop0.body
  (tested : Slice lam.Lam) («at» : Std.Usize) (bits : Std.Usize)
  (blinds : store.Data) (iter : core.ops.range.Range Std.Usize) (sum : lam.Lam)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lam.Lam) lam.Lam)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let s ← store.Data.l blinds
    let i1 ← «at» + i
    let l ← Slice.index_usize s i1
    let l1 ← Slice.index_usize tested i
    let l2 ← lam.Lam.times l l1 bits
    let sum1 ← lam.Lam.plus sum l2 bits
    ok (cont (iter1, sum1))

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_l]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.blinded_l_loop0
  (iter : core.ops.range.Range Std.Usize) (tested : Slice lam.Lam)
  («at» : Std.Usize) (bits : Std.Usize) (blinds : store.Data) (sum : lam.Lam) :
  Result lam.Lam
  := do
  loop
    (fun (iter1, sum1) => run.Run.blinded_l_loop0.body tested «at» bits blinds
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_l]: loop body 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.blinded_l_loop1.body
  (s : store.Store) (v : alloc.vec.Vec program.Wire) (tested : Slice lam.Lam)
  («at» : Std.Usize) (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lam.Lam) lam.Lam)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some s1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v s1
    let d ← store.Store.point s w
    let s2 ← store.Data.l d
    let l ← Slice.index_usize s2 «at»
    let i ← 1#usize + s1
    let l1 ← Slice.index_usize tested i
    let part ← lam.Lam.times l l1 bits
    let sum1 ← lam.Lam.plus sum part bits
    ok (cont (iter1, sum1))

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_l]: loop 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.blinded_l_loop1
  (iter : core.ops.range.Range Std.Usize) (s : store.Store)
  (v : alloc.vec.Vec program.Wire) (tested : Slice lam.Lam) («at» : Std.Usize)
  (bits : Std.Usize) (sum : lam.Lam) :
  Result lam.Lam
  := do
  loop
    (fun (iter1, sum1) => run.Run.blinded_l_loop1.body s v tested «at» bits
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_l]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.blinded_l
  (self : run.Run) (folds : program.Folds) (tested : Slice lam.Lam)
  (p : (Std.Usize × Std.Usize)) (w : terms.Weight) :
  Result terms.Part
  := do
  let («at», bits) := p
  let blinds ← store.Store.point self.store folds.blinds
  let sum ←
    run.Run.blinded_l_loop0 { start := 0#usize, «end» := folds.tested } tested
      «at» bits blinds lam.Lam.ZERO
  let s := alloc.vec.Vec.deref self.z
  let l ← lam.Lam.embed s w.ring bits
  let sum1 ← lam.Lam.times sum l bits
  let i := alloc.vec.Vec.len folds.further
  let sum2 ←
    run.Run.blinded_l_loop1 { start := 0#usize, «end» := i } self.store
      folds.further tested «at» bits sum1
  let s1 ← lift (Array.to_slice sum2)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
  let _ ←
    zeroize.Zeroize.Blanket.zeroize lam.Lam.Insts.ZeroizeDefaultIsZeroes sum2
  ok (terms.Part.Wide out bits)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_large]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.blinded_large_loop.body
  (tested : Slice large.Six) («at» : Std.Usize) (blinds : store.Data)
  (iter : core.ops.range.Range Std.Usize) (sum : large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × large.Six) large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let s ← store.Data.large blinds
    let i1 ← «at» + i
    let s1 ← Slice.index_usize s i1
    let s2 ← Slice.index_usize tested i
    let s3 ← large.Six.times s1 s2
    let sum1 ← large.Six.plus sum s3
    ok (cont (iter1, sum1))

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_large]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.blinded_large_loop
  (iter : core.ops.range.Range Std.Usize) (tested : Slice large.Six)
  («at» : Std.Usize) (blinds : store.Data) (sum : large.Six) :
  Result large.Six
  := do
  loop
    (fun (iter1, sum1) => run.Run.blinded_large_loop.body tested «at» blinds
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_large]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.blinded_large
  (self : run.Run) (folds : program.Folds) (tested : Slice large.Six)
  («at» : Std.Usize) (w : terms.Weight) :
  Result terms.Part
  := do
  let blinds ← store.Store.point self.store folds.blinds
  let sum ← large.Six.Insts.CoreDefaultDefault.default
  let sum1 ←
    run.Run.blinded_large_loop { start := 0#usize, «end» := folds.tested }
      tested «at» blinds sum
  let i ← large.lagrange w.panel self.me
  let s ← large.Six.scale sum1 i
  let s1 ← lift (Array.to_slice s)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
  let _ ←
    zeroize.Zeroize.Blanket.zeroize large.Six.Insts.ZeroizeDefaultIsZeroes sum1
  ok (terms.Part.Large v)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_six]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.blinded_six_loop.body
  (tested : Slice prime.Six) («at» : Std.Usize) (blinds : store.Data)
  (iter : core.ops.range.Range Std.Usize) (sum : prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × prime.Six) prime.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let s ← store.Data.six blinds
    let i1 ← «at» + i
    let s1 ← Slice.index_usize s i1
    let s2 ← Slice.index_usize tested i
    let s3 ← prime.Six.times s1 s2
    let sum1 ← prime.Six.plus sum s3
    ok (cont (iter1, sum1))

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_six]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.blinded_six_loop
  (iter : core.ops.range.Range Std.Usize) (tested : Slice prime.Six)
  («at» : Std.Usize) (blinds : store.Data) (sum : prime.Six) :
  Result prime.Six
  := do
  loop
    (fun (iter1, sum1) => run.Run.blinded_six_loop.body tested «at» blinds
      iter1 sum1)
    (iter, sum)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded_six]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.blinded_six
  (self : run.Run) (folds : program.Folds) (tested : Slice prime.Six)
  («at» : Std.Usize) (w : terms.Weight) :
  Result terms.Part
  := do
  let blinds ← store.Store.point self.store folds.blinds
  let sum ← prime.Six.Insts.CoreDefaultDefault.default
  let sum1 ←
    run.Run.blinded_six_loop { start := 0#usize, «end» := folds.tested } tested
      «at» blinds sum
  let s ← prime.Six.scale sum1 w.prime
  let s1 ← lift (Array.to_slice s)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
  let _ ←
    zeroize.Zeroize.Blanket.zeroize prime.Six.Insts.ZeroizeDefaultIsZeroes sum1
  ok (terms.Part.Primes v)

/-- [seed_engine::run::spread::{seed_engine::run::Run}::zeros]:
    Source: 'seed-engine/src/run/spread.rs' -/
def _root_.seed_engine.run.spread.Run.zeros
  (ring : program.Ring) (count : Std.Usize) : Result store.Data := do
  match ring with
  | program.Ring.Bit =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)
  | program.Ring.Residue =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)
  | program.Ring.K =>
    let v ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO count
    ok (store.Data.K v)
  | program.Ring.F =>
    let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO count
    ok (store.Data.F v)
  | program.Ring.Z _ =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)
  | program.Ring.L _ =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)
  | program.Ring.P =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)
  | program.Ring.Six =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)
  | program.Ring.Short =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)
  | program.Ring.P26 =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)
  | program.Ring.Large =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)
  | program.Ring.Large6 =>
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO count
    ok (store.Data.L v)

/-- [seed_engine::run::spread::{seed_engine::run::Run}::add_at]: loop body 0:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.spread.Run.add_at_loop0.body
  (s : small.Small) (x : store.Data) (weight : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) sum i
    let s1 ← store.Data.k x
    let k2 ← Slice.index_usize s1 i
    let k3 ← k.K.embed s weight
    let k4 ← k.K.times k2 k3
    let k5 ← k.K.plus k1 k4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) sum i
    let sum1 := index_mut_back k5
    ok (cont (iter1, sum1))

/-- [seed_engine::run::spread::{seed_engine::run::Run}::add_at]: loop 0:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.run.spread.Run.add_at_loop0
  (iter : core.ops.range.Range Std.Usize) (s : small.Small) (x : store.Data)
  (sum : alloc.vec.Vec k.K) (weight : Std.U8) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, sum1) => run.spread.Run.add_at_loop0.body s x weight iter1
      sum1)
    (iter, sum)

/-- [seed_engine::run::spread::{seed_engine::run::Run}::add_at]: loop body 1:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.spread.Run.add_at_loop1.body
  (x : store.Data) (weight : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) sum i
    let s ← store.Data.f x
    let f1 ← Slice.index_usize s i
    let f2 ← fq.F.scale f1 weight
    let f3 ← fq.F.plus f f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) sum
        i
    let sum1 := index_mut_back f3
    ok (cont (iter1, sum1))

/-- [seed_engine::run::spread::{seed_engine::run::Run}::add_at]: loop 1:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.run.spread.Run.add_at_loop1
  (iter : core.ops.range.Range Std.Usize) (x : store.Data)
  (sum : alloc.vec.Vec fq.F) (weight : Std.U32) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, sum1) => run.spread.Run.add_at_loop1.body x weight iter1 sum1)
    (iter, sum)

/-- [seed_engine::run::spread::{seed_engine::run::Run}::add_at]: loop body 2:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.spread.Run.add_at_loop2.body
  (x : store.Data) (n : Std.Usize) (weight : lam.Lam)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) sum i
    let s ← store.Data.l x
    let l1 ← Slice.index_usize s i
    let l2 ← lam.Lam.times l1 weight n
    let l3 ← lam.Lam.plus l l2 n
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        sum i
    let sum1 := index_mut_back l3
    ok (cont (iter1, sum1))

/-- [seed_engine::run::spread::{seed_engine::run::Run}::add_at]: loop 2:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.run.spread.Run.add_at_loop2
  (iter : core.ops.range.Range Std.Usize) (x : store.Data)
  (sum : alloc.vec.Vec lam.Lam) (n : Std.Usize) (weight : lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, sum1) => run.spread.Run.add_at_loop2.body x n weight iter1
      sum1)
    (iter, sum)

/-- [seed_engine::run::spread::{seed_engine::run::Run}::add_at]:
    Source: 'seed-engine/src/run/spread.rs' -/
def _root_.seed_engine.run.spread.Run.add_at
  (self : run.Run) (sum : store.Data) (x : store.Data)
  (p : (Std.U32 × Std.Usize)) («over» : Bool) (ring : program.Ring) :
  Result store.Data
  := do
  let (panel, slot) := p
  let point ← keys.Terms.slot self.plan.terms slot
  match sum with
  | store.Data.None => ok store.Data.None
  | store.Data.Words _ => ok sum
  | store.Data.Residues _ => ok sum
  | store.Data.K sum1 =>
    let weight ← small.Small.lagrange_at self.small panel self.me point
    let weight1 ←
      if «over»
      then
        do
        let i ← small.Small.lagrange self.small panel self.me
        let i1 ← small.Small.inverse self.small i
        small.Small.mul self.small weight i1
      else ok weight
    let i := alloc.vec.Vec.len sum1
    let sum2 ←
      run.spread.Run.add_at_loop0 { start := 0#usize, «end» := i } self.small x
        sum1 weight1
    ok (store.Data.K sum2)
  | store.Data.F sum1 =>
    let weight ← fq.lagrange_at panel self.me slot
    let weight1 ←
      if «over»
      then
        do
        let i ← fq.lagrange_at panel self.me 0#usize
        let i1 ← fq.inverse i
        mldsa.ring.mul weight i1
      else ok weight
    let i := alloc.vec.Vec.len sum1
    let sum2 ←
      run.spread.Run.add_at_loop1 { start := 0#usize, «end» := i } x sum1
        weight1
    ok (store.Data.F sum2)
  | store.Data.Wide _ => ok sum
  | store.Data.L sum1 =>
    let weight ← gr.lagrange self.small panel self.me point
    let n ←
      match ring with
      | program.Ring.Bit => ok 0#usize
      | program.Ring.Residue => ok 0#usize
      | program.Ring.K => ok 0#usize
      | program.Ring.F => ok 0#usize
      | program.Ring.Z _ => ok 0#usize
      | program.Ring.L n1 => ok n1
      | program.Ring.P => ok 0#usize
      | program.Ring.Six => ok 0#usize
      | program.Ring.Short => ok 0#usize
      | program.Ring.P26 => ok 0#usize
      | program.Ring.Large => ok 0#usize
      | program.Ring.Large6 => ok 0#usize
    let weight1 ←
      if «over»
      then
        do
        let first ← gr.lagrange self.small panel self.me 0#u8
        let a ← gr.inverse self.small first
        gr.mul self.small weight a
      else ok weight
    let s := alloc.vec.Vec.deref self.z
    let weight2 ← lam.Lam.embed s weight1 n
    let i := alloc.vec.Vec.len sum1
    let sum2 ←
      run.spread.Run.add_at_loop2 { start := 0#usize, «end» := i } x sum1 n
        weight2
    ok (store.Data.L sum2)
  | store.Data.Six _ => ok sum
  | store.Data.P _ => ok sum
  | store.Data.Large _ => ok sum

/-- [seed_engine::run::spread::{seed_engine::run::Run}::slot_of]:
    Source: 'seed-engine/src/run/spread.rs' -/
def _root_.seed_engine.run.spread.Run.slot_of
  (self : run.Run) (claim : program.Alone) : Result Std.Usize := do
  let i := claim.opens
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps i
  ok s.slot

/-- [seed_engine::run::spread::{seed_engine::run::Run}::blinded_slots]: loop body 0:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.spread.Run.blinded_slots_loop.body
  (self : run.Run) (r : program.Ring) (v : alloc.vec.Vec program.Alone)
  (tested : store.Data) (rank : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Data)
    store.Data)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let claim ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Alone)
        v k1
    let own ← store.Store.point self.store claim.blinds
    let all ← store.Store.point self.store claim.common
    let both ←
      match r with
      | program.Ring.Bit =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
      | program.Ring.Residue =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
      | program.Ring.K =>
        do
        let s ← store.Data.k tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice k.K) s
            { start := i }
        let s1 ← store.Data.k own
        let k2 ← Slice.index_usize s1 rank
        let k3 ← Slice.index_usize t 0#usize
        let k4 ← k.K.times k2 k3
        let s2 ← store.Data.k all
        let k5 ← Slice.index_usize s2 rank
        let k6 ← Slice.index_usize t 1#usize
        let k7 ← k.K.times k5 k6
        let k8 ← k.K.plus k4 k7
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ k8 ] : Array k.K
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.K ret)
      | program.Ring.F =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
      | program.Ring.Z _ =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
      | program.Ring.L n =>
        do
        let s ← store.Data.l tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice lam.Lam) s
            { start := i }
        let s1 ← store.Data.l own
        let l ← Slice.index_usize s1 rank
        let l1 ← Slice.index_usize t 0#usize
        let l2 ← lam.Lam.times l l1 n
        let s2 ← store.Data.l all
        let l3 ← Slice.index_usize s2 rank
        let l4 ← Slice.index_usize t 1#usize
        let l5 ← lam.Lam.times l3 l4 n
        let l6 ← lam.Lam.plus l2 l5 n
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ l6 ] : Array lam.Lam
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.L ret)
      | program.Ring.P =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
      | program.Ring.Six =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
      | program.Ring.Short =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
      | program.Ring.P26 =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
      | program.Ring.Large =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
      | program.Ring.Large6 =>
        do
        let s ← store.Data.f tested
        let i ← 2#usize * k1
        let t ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice fq.F) s
            { start := i }
        let s1 ← store.Data.f own
        let f ← Slice.index_usize s1 rank
        let f1 ← Slice.index_usize t 0#usize
        let f2 ← fq.F.times f f1
        let s2 ← store.Data.f all
        let f3 ← Slice.index_usize s2 rank
        let f4 ← Slice.index_usize t 1#usize
        let f5 ← fq.F.times f3 f4
        let f6 ← fq.F.plus f2 f5
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f6 ] : Array fq.F
            1#usize))
        let ret := alloc.slice.Slice.into_vec y
        ok (store.Data.F ret)
    let i ← run.spread.Run.slot_of self claim
    let sum1 ←
      run.spread.Run.add_at self sum both (self.plan.parties.preparers, i)
        false r
    ok (cont (iter1, sum1))

/-- [seed_engine::run::spread::{seed_engine::run::Run}::blinded_slots]: loop 0:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.run.spread.Run.blinded_slots_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (r : program.Ring)
  (v : alloc.vec.Vec program.Alone) (tested : store.Data) (rank : Std.Usize)
  (sum : store.Data) :
  Result store.Data
  := do
  loop
    (fun (iter1, sum1) => run.spread.Run.blinded_slots_loop.body self r v
      tested rank iter1 sum1)
    (iter, sum)

/-- [seed_engine::run::spread::{seed_engine::run::Run}::blinded_slots]:
    Source: 'seed-engine/src/run/spread.rs' -/
def _root_.seed_engine.run.spread.Run.blinded_slots
  (self : run.Run) (folds : program.Folds) (tested : store.Data)
  (rank : Std.Usize) :
  Result terms.Part
  := do
  let sum ← run.spread.Run.zeros folds.ring 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 32#usize
  let i := alloc.vec.Vec.len folds.by_slot
  let sum1 ←
    run.spread.Run.blinded_slots_loop { start := 0#usize, «end» := i } self
      folds.ring folds.by_slot tested rank sum
  match folds.ring with
  | program.Ring.Bit =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)
  | program.Ring.Residue =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)
  | program.Ring.K =>
    let s ← store.Data.k sum1
    let k1 ← Slice.index_usize s 0#usize
    let out1 ← k.K.encode k1 out
    ok (terms.Part.Bytes out1)
  | program.Ring.F =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)
  | program.Ring.Z _ =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)
  | program.Ring.L n =>
    let s ← store.Data.l sum1
    let l ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice l)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
    ok (terms.Part.Wide v n)
  | program.Ring.P =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)
  | program.Ring.Six =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)
  | program.Ring.Short =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)
  | program.Ring.P26 =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)
  | program.Ring.Large =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)
  | program.Ring.Large6 =>
    let s ← store.Data.f sum1
    let f ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice f)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
    ok (terms.Part.Values v)

/-- [seed_engine::run::{seed_engine::run::Run}::blinded]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.blinded
  (self : run.Run) (folds : program.Folds) (tested : store.Data)
  (rank : Std.Usize) (w : terms.Weight) :
  Result terms.Part
  := do
  let «at» ← folds.tested * rank
  let b ← alloc.vec.Vec.is_empty Global folds.by_slot
  if b
  then
    match folds.ring with
    | program.Ring.Bit =>
      let s ← store.Data.p tested
      run.Run.blinded_p self folds s «at» w
    | program.Ring.Residue =>
      let s ← store.Data.p tested
      run.Run.blinded_p self folds s «at» w
    | program.Ring.K =>
      let s ← store.Data.k tested
      run.Run.blinded_k self folds s «at» w
    | program.Ring.F =>
      let s ← store.Data.f tested
      run.Run.blinded_f self folds s «at» w
    | program.Ring.Z _ =>
      let s ← store.Data.p tested
      run.Run.blinded_p self folds s «at» w
    | program.Ring.L bits =>
      let s ← store.Data.l tested
      run.Run.blinded_l self folds s («at», bits) w
    | program.Ring.P =>
      let s ← store.Data.p tested
      run.Run.blinded_p self folds s «at» w
    | program.Ring.Six =>
      let s ← store.Data.six tested
      run.Run.blinded_six self folds s «at» w
    | program.Ring.Short =>
      let s ← store.Data.p tested
      run.Run.blinded_p self folds s «at» w
    | program.Ring.P26 =>
      let s ← store.Data.p tested
      run.Run.blinded_p self folds s «at» w
    | program.Ring.Large =>
      let s ← store.Data.p tested
      run.Run.blinded_p self folds s «at» w
    | program.Ring.Large6 =>
      let s ← store.Data.large tested
      run.Run.blinded_large self folds s «at» w
  else run.spread.Run.blinded_slots self folds tested rank

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge_term]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.judge_term
  (self : run.Run) (check1 : Std.Usize) (i : Std.Usize)
  (tested : Slice store.Data) (v : Std.Usize) (w : terms.Weight) :
  Result terms.Part
  := do
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.runs.Checked) self.plan.checks check1
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      c.folds i
  let d ← Slice.index_usize tested i
  run.Run.blinded self f d v w

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge_terms]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.Run.judge_terms_loop.body
  (self : run.Run) (check1 : Std.Usize) (tested : Slice store.Data)
  (v : Std.Usize) (w : terms.Weight) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec terms.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    terms.Part)) (alloc.vec.Vec terms.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let p ← run.after.Run.judge_term self check1 i tested v w
    let parts1 ← alloc.vec.Vec.push parts p
    ok (cont (iter1, parts1))

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge_terms]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.Run.judge_terms_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (check1 : Std.Usize)
  (tested : Slice store.Data) (v : Std.Usize) (w : terms.Weight)
  (parts : alloc.vec.Vec terms.Part) :
  Result (alloc.vec.Vec terms.Part)
  := do
  loop
    (fun (iter1, parts1) => run.after.Run.judge_terms_loop.body self check1
      tested v w iter1 parts1)
    (iter, parts)

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge_terms]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.judge_terms
  (self : run.Run) (check1 : Std.Usize) (count : Std.Usize)
  (tested : Slice store.Data) (v : Std.Usize) (w : terms.Weight) :
  Result (alloc.vec.Vec terms.Part)
  := do
  let parts := alloc.vec.Vec.with_capacity terms.Part 3#usize
  run.after.Run.judge_terms_loop { start := 0#usize, «end» := count } self
    check1 tested v w parts

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge_one]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.judge_one
  (self : run.Run) (keys1 : keys.Keys) (check1 : Std.Usize)
  (tested : Slice store.Data) (v : Std.Usize) (w : terms.Weight)
  (out : alloc.vec.Vec Std.U8) (kept : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let i ← self.done + 1#usize
  let rings ← program.runs.Plan.rings_in self.plan i
  let i1 := alloc.vec.Vec.len rings
  let parts ← run.after.Run.judge_terms self check1 i1 tested v w
  let i2 ← rule.VERDICT_VIEW
  let b ← run.Run.holds self i2
  let view ← if b
             then ok self.g
             else ok self.rid
  let i3 ← rule.VERDICT_TARGET
  let b1 ← run.Run.holds self i3
  let name1 ← if b1
              then ok (UScalar.cast .U8 v)
              else ok 0#u8
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parts)
  let i4 ← 1#u32 <<< self.me
  let i5 ← lift (~~~ i4)
  let i6 ← lift (self.plan.parties.preparers &&& i5)
  let v1 ← program.members i6
  let s1 := alloc.vec.Vec.deref v1
  let s2 ← run.cover keys1 s s1 name1 view
  if v = self.me
  then
    let parts1 := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref parts1
    let s4 := alloc.vec.Vec.deref rings
    let kept1 ← run.put_all kept s3 s4
    ok (out, kept1)
  else
    let parts1 := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref parts1
    let s4 := alloc.vec.Vec.deref rings
    let out1 ← run.put_all out s3 s4
    ok (out1, kept)

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge_all]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.Run.judge_all_loop.body
  (self : run.Run) (keys1 : keys.Keys) (check1 : Std.Usize)
  (tested : Slice store.Data) (targets : Slice Std.Usize) (w : terms.Weight)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (kept : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, kept))
  | some t =>
    let i ← Slice.index_usize targets t
    let (out1, kept1) ←
      run.after.Run.judge_one self keys1 check1 tested i w out kept
    ok (cont (iter1, out1, kept1))

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge_all]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.Run.judge_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (keys1 : keys.Keys)
  (check1 : Std.Usize) (tested : Slice store.Data) (targets : Slice Std.Usize)
  (w : terms.Weight) (out : alloc.vec.Vec Std.U8) (kept : alloc.vec.Vec Std.U8)
  :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, kept1) => run.after.Run.judge_all_loop.body self keys1
      check1 tested targets w iter1 out1 kept1)
    (iter, out, kept)

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge_all]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.judge_all
  (self : run.Run) (keys1 : keys.Keys) (check1 : Std.Usize)
  (tested : Slice store.Data) (targets : Slice Std.Usize) (w : terms.Weight)
  (out : alloc.vec.Vec Std.U8) (kept : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len targets
  run.after.Run.judge_all_loop { start := 0#usize, «end» := i } self keys1
    check1 tested targets w out kept

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge]: loop body 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.after.Run.judge_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) s.points i
    let v := index_mut_back store.Data.None
    ok (cont (iter1, { s with points := v }))

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge]: loop 0:
    Source: 'seed-engine/src/run/after.rs' -/
@[rust_loop]
def _root_.seed_engine.run.after.Run.judge_loop
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result store.Store
  := do
  loop
    (fun (iter1, s1) => run.after.Run.judge_loop.body iter1 s1)
    (iter, s)

/-- [seed_engine::run::after::{seed_engine::run::Run}::judge]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.judge
  (self : run.Run) (keys1 : keys.Keys) (check1 : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (run.Run × (alloc.vec.Vec Std.U8))
  := do
  let (weight, self1) ← run.Run.weight self self.plan.parties.preparers 0#usize
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.runs.Checked) self1.plan.checks check1
  let (i, i1) := c.regions
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self1.names c.name
  let s ←
    draw.draw_among keys1 self1.plan program.Use.RunBlind (c.name, i, i1) a
      self1.store
  let (tested, v) ← run.after.close self1.active self1.plan s check1
  let (kept, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) self1.kept
  let kept1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) kept
  let targets ← program.members self1.plan.parties.preparers
  let s1 := alloc.vec.Vec.deref tested
  let s2 := alloc.vec.Vec.deref targets
  let (out1, kept2) ←
    run.after.Run.judge_all { self1 with store := s, kept := v1, active := v }
      keys1 check1 s1 s2 weight out kept1
  let c1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.runs.Checked) self1.plan.checks check1
  let (i2, i3) := c1.wires
  let s3 ← run.after.Run.judge_loop { start := i2, «end» := i3 } s
  ok ({ self1 with store := s3, kept := kept2, active := v }, out1)

/-- [seed_engine::run::after::{seed_engine::run::Run}::round]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.round
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run)
  := do
  let (r, self1) ← run.Run.places self keys1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← self1.done + 1#usize
    let o ← program.runs.Plan.verdict_in self1.plan i
    let (self2, out) ←
      match o with
      | none => ok (self1, val)
      | some check1 => run.after.Run.judge self1 keys1 check1 val
    let (self3, out1) ← run.sealed.Run.seal self2 keys1 out
    ok (core.result.Result.Ok out1, self3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [seed_engine::run::negate]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.negate
  (ring : program.Ring) (part : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × (alloc.vec.Vec Std.U8))
  := do
  match ring with
  | program.Ring.Bit =>
    let r ← wire.take_f part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ← fq.F.minus fq.F.ZERO val
      let out1 ← wire.put_f out f
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  | program.Ring.Residue =>
    let r ← wire.take_f part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ← fq.F.minus fq.F.ZERO val
      let out1 ← wire.put_f out f
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  | program.Ring.K =>
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out part
    ok (core.result.Result.Ok (), out1)
  | program.Ring.F =>
    let r ← wire.take_f part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ← fq.F.minus fq.F.ZERO val
      let out1 ← wire.put_f out f
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  | program.Ring.Z _ =>
    let r ← wire.take_f part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ← fq.F.minus fq.F.ZERO val
      let out1 ← wire.put_f out f
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  | program.Ring.L n =>
    let minus := Array.repeat 256#usize 0#u64
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut minus)
    let s1 ← wire.add_wide s part n false
    let minus1 := to_slice_mut_back s1
    let s2 ← lift (Array.to_slice minus1)
    let out1 ← wire.put_wide out s2 n
    ok (core.result.Result.Ok (), out1)
  | program.Ring.P =>
    let r ← wire.take_f part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ← fq.F.minus fq.F.ZERO val
      let out1 ← wire.put_f out f
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  | program.Ring.Six =>
    let s ← prime.Six.Insts.CoreDefaultDefault.default
    let r ← prime.Six.decode part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ← prime.Six.minus s val
      let out1 ← prime.Six.encode s1 out
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  | program.Ring.Short =>
    let r ← wire.take_f part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ← fq.F.minus fq.F.ZERO val
      let out1 ← wire.put_f out f
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  | program.Ring.P26 =>
    let r ← fp.take part fp.DEGREE
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let v ← fp.elements s
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) v
          0#usize
      let p1 ← fp.P.minus fp.P.ZERO p
      let s1 ← lift (Array.to_slice p1)
      let out1 ← wire.put_values out s1 10#usize
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  | program.Ring.Large =>
    let r ← wire.take_f part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f ← fq.F.minus fq.F.ZERO val
      let out1 ← wire.put_f out f
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)
  | program.Ring.Large6 =>
    let s ← large.Six.Insts.CoreDefaultDefault.default
    let r ← large.Six.decode part
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ← large.Six.minus s val
      let out1 ← large.Six.encode s1 out
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, out)

/-- [seed_engine::run::negated]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.negated_loop.body
  (rings : Slice program.Ring) (reply : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (core.result.Result (alloc.vec.Vec Std.U8) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let «at» := alloc.vec.Vec.len out
    let r ← Slice.index_usize rings i
    let r1 ← Slice.index_usize rings i
    let i1 ← program.Ring.bytes r1 1#usize
    let i2 ← «at» + i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) reply { start := «at», «end» := i2 }
    let (r2, out1) ← run.negate r s out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (done r3)

/-- [seed_engine::run::negated]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.negated_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (reply : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  loop
    (fun (iter1, out1) => run.negated_loop.body rings reply iter1 out1)
    (iter, out)

/-- [seed_engine::run::negated]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.negated
  (rings : Slice program.Ring) (reply : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let i := Slice.len reply
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := Slice.len rings
  run.negated_loop { start := 0#usize, «end» := i1 } rings reply out

/-- [seed_engine::run::after::{seed_engine::run::Run}::judged]:
    Source: 'seed-engine/src/run/after.rs' -/
def _root_.seed_engine.run.after.Run.judged
  (self : run.Run) (r : Std.Usize) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let o ← program.runs.Plan.verdict_in self.plan r
  match o with
  | none => ok (core.result.Result.Ok (), self)
  | some check1 =>
    let v ← program.runs.Plan.rings_in self.plan r
    let s := alloc.vec.Vec.deref v
    let i := Slice.len reply
    let i1 ← program.runs.Plan.tail self.plan r
    let i2 ← i - i1
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
        { start := i2 }
    let r1 ← run.negated s s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val
      let s3 := alloc.vec.Vec.deref self.kept
      let b ← hash.same s2 s3
      let c ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.runs.Checked) self.plan.checks check1
      let b1 ← run.Run.holds self c.rule
      let v1 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) self.kept
      if b || (¬ b1)
      then ok (core.result.Result.Ok (), { self with kept := v1 })
      else ok (core.result.Result.Err Abort.Test, { self with kept := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self)

/-- [seed_engine::run::{seed_engine::run::Run}::listed]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.listed
  (self : run.Run) (reply : Slice Std.U8) («at» : Array Std.Usize 2#usize)
  (p : Std.Usize) (len : Std.Usize) :
  Result ((Slice Std.U8) × (Array Std.Usize 2#usize))
  := do
  let (source, side) ←
    if p = self.me
    then
      do
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          self.lists ()
      ok (s, 1#usize)
    else ok (reply, 0#usize)
  let i ← Array.index_usize «at» side
  let i1 ← i + len
  let at1 ← Array.update «at» side i1
  let i2 ← Array.index_usize at1 side
  let i3 ← i2 - len
  let i4 ← Array.index_usize at1 side
  let list ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) source { start := i3, «end» := i4 }
  ct.open_slice core.marker.CopyU8 list
  ok (list, at1)

/-- [seed_engine::run::{seed_engine::run::Run}::read]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.read_loop.body
  (self : run.Run) (i : Std.Usize) (i1 : Std.Usize) (reply : Slice Std.U8)
  (sender : Std.Usize) (senders : alloc.vec.Vec Std.Usize) (groups : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Array Std.Usize 2#usize)
  (chain : mldsa.keccak.Xof) (voids : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize) × mldsa.keccak.Xof × (alloc.vec.Vec Std.U64)) ((core.result.Result
    (store.Data × store.Data) Abort) × (Array Std.Usize 2#usize) ×
    mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i2 ← wire.bytes i1 i
    let (bytes, at1) ← run.Run.listed self reply «at» sender i2
    let chain1 ← mldsa.keccak.Xof.absorb chain bytes
    let r ← wire.take_values bytes i1 i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (done (core.result.Result.Ok (store.Data.Residues val,
        store.Data.Words voids), at1, chain1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (store.Data × store.Data) (core.convert.FromSame Abort) residual
      ok (done (r1, at1, chain1))
  | some s =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        senders s
    let i3 ← wire.bytes groups 1#usize
    let (list, at1) ← run.Run.listed self reply «at» i2 i3
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut voids)
    let i4 ← s * groups
    let r ← wire.take_bits list groups
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val
      let s3 ← wire.copy_bits s1 i4 s2 0#usize groups
      let chain1 ← mldsa.keccak.Xof.absorb chain list
      let voids1 := deref_mut_back s3
      ok (cont (iter1, at1, chain1, voids1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (store.Data × store.Data) (core.convert.FromSame Abort) residual
      ok (done (r1, at1, chain))

/-- [seed_engine::run::{seed_engine::run::Run}::read]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.read_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (i : Std.Usize)
  (i1 : Std.Usize) (reply : Slice Std.U8) («at» : Array Std.Usize 2#usize)
  (chain : mldsa.keccak.Xof) (sender : Std.Usize)
  (senders : alloc.vec.Vec Std.Usize) (groups : Std.Usize)
  (voids : alloc.vec.Vec Std.U64) :
  Result ((core.result.Result (store.Data × store.Data) Abort) × (Array
    Std.Usize 2#usize) × mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, at1, chain1, voids1) => run.Run.read_loop.body self i i1 reply
      sender senders groups iter1 at1 chain1 voids1)
    (iter, «at», chain, voids)

/-- [seed_engine::run::{seed_engine::run::Run}::read]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.read
  (self : run.Run) (step : program.Step) (reply : Slice Std.U8)
  («at» : Array Std.Usize 2#usize) (chain : mldsa.keccak.Xof) :
  Result ((core.result.Result (store.Data × store.Data) Abort) × (Array
    Std.Usize 2#usize) × mldsa.keccak.Xof)
  := do
  let len ← program.Step.size step
  let (self1, k1, sender, len1) ←
    match step.kind with
    | program.Kind.Input p => ok (self, step.kind, p, len)
    | program.Kind.Note p => ok (self, step.kind, p, len)
    | program.Kind.Kept =>
      ok (self, program.Kind.Kept, core.num.Usize.MAX, len)
    | program.Kind.Open =>
      ok (self, program.Kind.Open, core.num.Usize.MAX, len)
    | program.Kind.Loose _ =>
      do
      let len2 ← program.Step.replied step self.me
      ok (self, step.kind, core.num.Usize.MAX, len2)
    | program.Kind.Sum => ok (self, program.Kind.Sum, core.num.Usize.MAX, len)
    | program.Kind.Cut _ => ok (self, step.kind, core.num.Usize.MAX, len)
  match k1 with
  | program.Kind.Input _ =>
    let (bytes, at1) ← run.Run.listed self1 reply «at» sender len1
    let chain1 ← mldsa.keccak.Xof.absorb chain bytes
    if len1 = 0#usize
    then
      ok (core.result.Result.Ok (store.Data.None, store.Data.None), at1,
        chain1)
    else
      let r ← store.Data.decode step.ring step.count bytes
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val, store.Data.None), at1, chain1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (store.Data × store.Data) (core.convert.FromSame Abort) residual
        ok (r1, at1, chain1)
  | program.Kind.Note _ =>
    let (bytes, at1) ← run.Run.listed self1 reply «at» sender len1
    let chain1 ← mldsa.keccak.Xof.absorb chain bytes
    if len1 = 0#usize
    then
      ok (core.result.Result.Ok (store.Data.None, store.Data.None), at1,
        chain1)
    else
      let r ← store.Data.decode step.ring step.count bytes
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val, store.Data.None), at1, chain1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (store.Data × store.Data) (core.convert.FromSame Abort) residual
        ok (r1, at1, chain1)
  | program.Kind.Kept =>
    let (bytes, at1) ← run.Run.listed self1 reply «at» sender len1
    let chain1 ← mldsa.keccak.Xof.absorb chain bytes
    if len1 = 0#usize
    then
      ok (core.result.Result.Ok (store.Data.None, store.Data.None), at1,
        chain1)
    else
      let r ← store.Data.decode step.ring step.count bytes
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val, store.Data.None), at1, chain1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (store.Data × store.Data) (core.convert.FromSame Abort) residual
        ok (r1, at1, chain1)
  | program.Kind.Open =>
    let (bytes, at1) ← run.Run.listed self1 reply «at» sender len1
    let chain1 ← mldsa.keccak.Xof.absorb chain bytes
    if len1 = 0#usize
    then
      ok (core.result.Result.Ok (store.Data.None, store.Data.None), at1,
        chain1)
    else
      let r ← store.Data.decode step.ring step.count bytes
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val, store.Data.None), at1, chain1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (store.Data × store.Data) (core.convert.FromSame Abort) residual
        ok (r1, at1, chain1)
  | program.Kind.Loose _ =>
    let (bytes, at1) ← run.Run.listed self1 reply «at» sender len1
    if len1 = 0#usize
    then
      ok (core.result.Result.Ok (store.Data.None, store.Data.None), at1, chain)
    else
      let r ← store.Data.decode step.ring step.count bytes
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val, store.Data.None), at1, chain)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (store.Data × store.Data) (core.convert.FromSame Abort) residual
        ok (r1, at1, chain)
  | program.Kind.Sum =>
    let (bytes, at1) ← run.Run.listed self1 reply «at» sender len1
    let chain1 ← mldsa.keccak.Xof.absorb chain bytes
    if len1 = 0#usize
    then
      ok (core.result.Result.Ok (store.Data.None, store.Data.None), at1,
        chain1)
    else
      let r ← store.Data.decode step.ring step.count bytes
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val, store.Data.None), at1, chain1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (store.Data × store.Data) (core.convert.FromSame Abort) residual
        ok (r1, at1, chain1)
  | program.Kind.Cut cut =>
    let senders ← program.members step.senders
    let groups ← step.count / cut.group
    let i := alloc.vec.Vec.len senders
    let i1 ← groups * i
    let i2 ← core.num.Usize.div_ceil i1 64#usize
    let voids ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
    let i3 := alloc.vec.Vec.len senders
    run.Run.read_loop { start := 0#usize, «end» := i3 } self1 cut.kept
      step.count reply «at» chain sender senders groups voids

/-- [seed_engine::run::{seed_engine::run::Run}::hand_left]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.hand_left (self : run.Run) (i : Std.Usize) : Result run.Run := do
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      self.plan.folds i
  match f.last with
  | none => ok self
  | some p =>
    let (_, place) := p
    let i1 ← program.Plan.round self.plan place
    let i2 ← self.done + 1#usize
    if i1 = i2
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) self.plan.steps place
      let i3 ← s.senders >>> self.me
      let i4 ← lift (i3 &&& 1#u32)
      if i4 = 1#u32
      then
        let c ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            check.Claim) self.claims i
        let d ← check.Claim.left c
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) self.store.handed place
        let v := index_mut_back d
        ok { self with store := { self.store with handed := v } }
      else ok self
    else ok self

/-- [seed_engine::run::{seed_engine::run::Run}::hand_level]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.hand_level (self : run.Run) (i : Std.Usize) : Result run.Run := do
  let folds ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      self.plan.folds i
  let level ← self.done - self.plan.weighed
  let i1 := alloc.vec.Vec.len folds.levels
  if level < i1
  then
    let i2 ← self.plan.parties.wide >>> self.me
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let (c, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          check.Claim) self.claims i
      let (values, c1) ← check.Claim.values c self.plan folds self.store level
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Place) folds.levels level
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) self.store.handed p
      let v := index_mut_back1 values
      let v1 := index_mut_back c1
      ok { self with store := { self.store with handed := v }, claims := v1 }
    else ok self
  else ok self

/-- [seed_engine::run::{seed_engine::run::Run}::prepares]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.prepares (self : run.Run) : Result Bool := do
  let i ← self.plan.parties.preparers >>> self.me
  let i1 ← lift (i &&& 1#u32)
  ok (i1 = 1#u32)

/-- [seed_engine::run::{seed_engine::run::Run}::batch]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.batch_loop.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (s : store.Store) (i3 : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v11 : alloc.vec.Vec check.Claim) (coins : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.Claim) × mldsa.keccak.Stream) ((alloc.vec.Vec check.Claim) ×
    mldsa.keccak.Stream))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (v11, coins))
  | some i4 =>
    let folds ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        v8 i4
    let (c, coins1) ←
      check.Claim.batch
        {
          terms := t,
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i,
          own_wires := i1,
          link := o,
          weighed := i2,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } folds s coins i3
    let v12 ← alloc.vec.Vec.push v11 c
    ok (cont (iter1, v12, coins1))

/-- [seed_engine::run::{seed_engine::run::Run}::batch]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.batch_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (s : store.Store) (v11 : alloc.vec.Vec check.Claim) (i3 : Std.U64)
  (coins : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec check.Claim) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, v12, coins1) => run.Run.batch_loop.body t p v v1 v2 v3 v4 v5
      v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 s i3 iter1 v12 coins1)
    (iter, v11, coins)

/-- [seed_engine::run::{seed_engine::run::Run}::batch]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.batch (self : run.Run) : Result run.Run := do
  let b ← run.Run.prepares self
  let (self1, due) ←
    if b
    then ok (self, decide (self.done = self.plan.weighed))
    else ok (self, false)
  if due
  then
    match self1.coins with
    | none => ok self1
    | some coins =>
      let i := alloc.vec.Vec.len self1.plan.folds
      let (v, coins1) ←
        run.Run.batch_loop { start := 0#usize, «end» := i } self1.plan.terms
          self1.plan.parties self1.plan.nodes self1.plan.steps
          self1.plan.publics self1.plan.lines self1.plan.regions
          self1.plan.ties self1.plan.numbers self1.plan.factors
          self1.plan.factors_ready self1.plan.own_wires self1.plan.link
          self1.plan.weighed self1.plan.folds self1.plan.run self1.plan.checks
          self1.plan.covered self1.plan.rounds self1.plan.firm self1.plan.seals
          self1.store self1.claims self1.without coins
      ok { self1 with claims := v, coins := (some coins1) }
  else ok self1

/-- [seed_engine::run::{seed_engine::run::Run}::step_link]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.step_link
  (self : run.Run) : Result ((core.result.Result Unit Abort) × run.Run) := do
  let prepares ← run.Run.prepares self
  if prepares
  then
    match self.plan.link with
    | none => ok (core.result.Result.Ok (), self)
    | some link1 =>
      match self.link with
      | none => ok (core.result.Result.Ok (), self)
      | some state =>
        let i ← link1.after + 1#usize
        if self.done = i
        then
          let (r, state1, s) ←
            link.State.sums state self.plan self.me self.store
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (),
              { self with store := s, link := (some state1) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r1, { self with store := s, link := (some state1) })
        else
          let i1 ← link1.after + 3#usize
          if self.done = i1
          then
            let (state1, s) ←
              link.State.prove state self.plan self.me self.rid self.g
                self.store
            ok (core.result.Result.Ok (),
              { self with store := s, link := (some state1) })
          else
            let i2 ← link1.after + 4#usize
            if self.done = i2
            then
              let (state1, s) ← link.State.rows state self.plan self.store
              ok (core.result.Result.Ok (),
                { self with store := s, link := (some state1) })
            else ok (core.result.Result.Ok (), self)
  else ok (core.result.Result.Ok (), self)

/-- [seed_engine::run::{seed_engine::run::Run}::complete]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.complete_loop.body
  (p : program.Plan) (i : Std.Usize) (i1 : Std.Usize) (s : store.Store)
  (v : alloc.vec.Vec Std.Usize) (prepares : Bool)
  (iter : core.ops.range.Range Std.Usize) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done there)
  | some k1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        k1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        k1
    let node ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        p.nodes i3
    if node.ready = i1
    then
      let d ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
          s.points i2
      let b ← store.Data.is_some d
      let d1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
          s.values i2
      let b1 ← store.Data.is_some d1
      let i4 ← node.known >>> i
      let i5 ← lift (i4 &&& 1#u32)
      ok (cont (iter1, (there && (b || (¬ prepares))) && (b1 || (i5 = 0#u32))))
    else ok (cont (iter1, there))

/-- [seed_engine::run::{seed_engine::run::Run}::complete]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.complete_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (i : Std.Usize)
  (i1 : Std.Usize) (s : store.Store) (v : alloc.vec.Vec Std.Usize)
  (there : Bool) (prepares : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, there1) => run.Run.complete_loop.body p i i1 s v prepares
      iter1 there1)
    (iter, there)

/-- [seed_engine::run::{seed_engine::run::Run}::complete]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.complete (self : run.Run) : Result Bool := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.waiting self.done
  let there ← alloc.vec.Vec.is_empty Global v
  let prepares ← run.Run.prepares self
  let i := alloc.vec.Vec.len self.given
  run.Run.complete_loop { start := 0#usize, «end» := i } self.plan self.me
    self.done self.store self.given there prepares

/-- [seed_engine::run::{seed_engine::run::Run}::form]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.form_loop.body
  (p : program.Plan) (i : Std.Usize) (s : small.Small)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s1 : store.Store) (left : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store ×
    (alloc.vec.Vec Std.Usize)) (store.Store × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s1, left))
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i1
    let (b, s2) ← terms.form p s1 i2 s i
    if b
    then ok (cont (iter1, s2, left))
    else
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i1
      let left1 ← alloc.vec.Vec.push left i3
      ok (cont (iter1, s2, left1))

/-- [seed_engine::run::{seed_engine::run::Run}::form]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.form_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (i : Std.Usize)
  (s : small.Small) (s1 : store.Store) (all : alloc.vec.Vec Std.Usize)
  (left : alloc.vec.Vec Std.Usize) :
  Result (store.Store × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, s2, left1) => run.Run.form_loop.body p i s all iter1 s2 left1)
    (iter, s1, left)

/-- [seed_engine::run::{seed_engine::run::Run}::form]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.form
  (self : run.Run) : Result ((core.result.Result Unit Abort) × run.Run) := do
  let b ←
    core.cmp.PartialEq.ne.trait_default run.Stage.Insts.CoreCmpPartialEqStage
      self.stage run.Stage.Ready
  if b
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) self.waiting self.done
    let (all, v1) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.Usize) v
    let i := alloc.vec.Vec.len all
    let v2 := index_mut_back v1
    let (s, left) ←
      run.Run.form_loop { start := 0#usize, «end» := i } self.plan self.me
        self.small self.store all (alloc.vec.Vec.new Std.Usize)
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) v2 self.done
    let v3 := index_mut_back1 left
    ok (core.result.Result.Ok (), { self with store := s, waiting := v3 })

/-- [seed_engine::run::spread::{seed_engine::run::Run}::over_slots]: loop body 0:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.spread.Run.over_slots_loop.body
  (self : run.Run) (t : keys.Terms) (i : Std.U32) (i1 : Std.U32)
  (wide : Std.U32) (i2 : Std.U32) (b : Bool) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b1 : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b2 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i6 : Std.Usize) (a : Array Std.U8 64#usize) (s : small.Small)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (s1 : run.Stage)
  (i7 : Std.Usize) (s2 : store.Store) (o3 : Option link.State)
  (v11 : alloc.vec.Vec check.Claim) (o4 : Option mldsa.keccak.Stream)
  (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8)
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v16 : alloc.vec.Vec Std.Usize) (v17 : alloc.vec.Vec terms.Weight)
  (v18 : alloc.vec.Vec lam.Lam) (v19 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v20 : alloc.vec.Vec run.after.Active) (i8 : Std.U64)
  (o5 : Option run.firm.State) (o6 : Option run.dead.Dead)
  (o7 : Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (i9 : Std.Usize)
  (level : Std.Usize) (r : program.Ring) (v21 : alloc.vec.Vec Std.Usize)
  (v22 : alloc.vec.Vec Std.Usize) (i10 : Std.Usize)
  (v23 : alloc.vec.Vec Std.Usize) (v24 : alloc.vec.Vec program.Place)
  (b3 : Bool) (o8 : Option (program.Wire × program.Place)) (i11 : Std.Usize)
  (w : program.Wire) (v25 : alloc.vec.Vec program.Wire)
  (v26 : alloc.vec.Vec program.Alone) (b4 : Bool)
  (iter : core.ops.range.Range Std.Usize) (sum : store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Data)
    store.Data)
  := do
  let (o9, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o9 with
  | none => ok (done sum)
  | some k1 =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Claim)
        v11 i9
    let values ←
      check.Claim.values_in c k1
        {
          terms := t,
          parties :=
            { preparers := i, outsiders := i1, wide, narrow := i2, folds := b },
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i3,
          own_wires := i4,
          link := o,
          weighed := i5,
          folds := v8,
          run := b1,
          checks := v9,
          covered := b2,
          rounds := v10,
          firm := o1,
          seals := o2
        }
        {
          ring := r,
          small := v21,
          whole := v22,
          weighed := i10,
          blocks := v23,
          levels := v24,
          split := b3,
          last := o8,
          tested := i11,
          blinds := w,
          further := v25,
          by_slot := v26,
          alone := b4
        } s2 level
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Alone)
        v26 k1
    let i12 ←
      run.spread.Run.slot_of
        {
          plan :=
            {
              terms := t,
              parties :=
                {
                  preparers := i,
                  outsiders := i1,
                  wide,
                  narrow := i2,
                  folds := b
                },
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i3,
              own_wires := i4,
              link := o,
              weighed := i5,
              folds := v8,
              run := b1,
              checks := v9,
              covered := b2,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          me := i6,
          setup := a,
          small := s,
          rid := a1,
          g := a2,
          stage := s1,
          done := i7,
          store := s2,
          link := o3,
          claims := v11,
          coins := o4,
          kept := v12,
          lists := v13,
          waiting := v14,
          dropped := v15,
          given := v16,
          panels := v17,
          z := v18,
          names := v19,
          active := v20,
          without := i8,
          firm := o5,
          dead := o6,
          print := o7,
          sum := z
        } a3
    let sum1 ←
      run.spread.Run.add_at
        {
          plan :=
            {
              terms := t,
              parties :=
                {
                  preparers := i,
                  outsiders := i1,
                  wide,
                  narrow := i2,
                  folds := b
                },
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i3,
              own_wires := i4,
              link := o,
              weighed := i5,
              folds := v8,
              run := b1,
              checks := v9,
              covered := b2,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          me := i6,
          setup := a,
          small := s,
          rid := a1,
          g := a2,
          stage := s1,
          done := i7,
          store := s2,
          link := o3,
          claims := v11,
          coins := o4,
          kept := v12,
          lists := v13,
          waiting := v14,
          dropped := v15,
          given := v16,
          panels := v17,
          z := v18,
          names := v19,
          active := v20,
          without := i8,
          firm := o5,
          dead := o6,
          print := o7,
          sum := z
        } sum values (self.plan.parties.wide, i12) true r
    ok (cont (iter1, sum1))

/-- [seed_engine::run::spread::{seed_engine::run::Run}::over_slots]: loop 0:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.run.spread.Run.over_slots_loop
  (self : run.Run) (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (i : Std.U32) (i1 : Std.U32) (wide : Std.U32) (i2 : Std.U32) (b : Bool)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec program.Shown) (v3 : alloc.vec.Vec program.Line)
  (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b1 : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b2 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i6 : Std.Usize) (a : Array Std.U8 64#usize) (s : small.Small)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (s1 : run.Stage)
  (i7 : Std.Usize) (s2 : store.Store) (o3 : Option link.State)
  (v11 : alloc.vec.Vec check.Claim) (o4 : Option mldsa.keccak.Stream)
  (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8)
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v16 : alloc.vec.Vec Std.Usize) (v17 : alloc.vec.Vec terms.Weight)
  (v18 : alloc.vec.Vec lam.Lam) (v19 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v20 : alloc.vec.Vec run.after.Active) (i8 : Std.U64)
  (o5 : Option run.firm.State) (o6 : Option run.dead.Dead)
  (o7 : Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (i9 : Std.Usize)
  (level : Std.Usize) (r : program.Ring) (v21 : alloc.vec.Vec Std.Usize)
  (v22 : alloc.vec.Vec Std.Usize) (i10 : Std.Usize)
  (v23 : alloc.vec.Vec Std.Usize) (v24 : alloc.vec.Vec program.Place)
  (b3 : Bool) (o8 : Option (program.Wire × program.Place)) (i11 : Std.Usize)
  (w : program.Wire) (v25 : alloc.vec.Vec program.Wire)
  (v26 : alloc.vec.Vec program.Alone) (b4 : Bool) (sum : store.Data) :
  Result store.Data
  := do
  loop
    (fun (iter1, sum1) => run.spread.Run.over_slots_loop.body self t i i1 wide
      i2 b v v1 v2 v3 v4 v5 v6 v7 i3 i4 o i5 v8 b1 v9 b2 v10 o1 o2 i6 a s a1 a2
      s1 i7 s2 o3 v11 o4 v12 v13 v14 v15 v16 v17 v18 v19 v20 i8 o5 o6 o7 z i9
      level r v21 v22 i10 v23 v24 b3 o8 i11 w v25 v26 b4 iter1 sum1)
    (iter, sum)

/-- [seed_engine::run::spread::{seed_engine::run::Run}::over_slots]:
    Source: 'seed-engine/src/run/spread.rs' -/
def _root_.seed_engine.run.spread.Run.over_slots
  (self : run.Run) (i : Std.Usize) (level : Std.Usize) :
  Result store.Data
  := do
  let folds ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      self.plan.folds i
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      folds.blocks level
  let i2 ← 2#usize * i1
  let i3 ← i2 - 2#usize
  let sum ← run.spread.Run.zeros folds.ring i3
  let i4 := alloc.vec.Vec.len folds.by_slot
  run.spread.Run.over_slots_loop self { start := 0#usize, «end» := i4 }
    self.plan.terms self.plan.parties.preparers self.plan.parties.outsiders
    self.plan.parties.wide self.plan.parties.narrow self.plan.parties.folds
    self.plan.nodes self.plan.steps self.plan.publics self.plan.lines
    self.plan.regions self.plan.ties self.plan.numbers self.plan.factors
    self.plan.factors_ready self.plan.own_wires self.plan.link
    self.plan.weighed self.plan.folds self.plan.run self.plan.checks
    self.plan.covered self.plan.rounds self.plan.firm self.plan.seals 
    self.me self.setup self.small self.rid self.g self.stage self.done
    self.store self.link self.claims self.coins self.kept self.lists
    self.waiting self.dropped self.given self.panels self.z self.names
    self.active self.without self.firm self.dead self.print self.sum i level
    folds.ring folds.small folds.whole folds.weighed folds.blocks folds.levels
    folds.split folds.last folds.tested folds.blinds folds.further
    folds.by_slot folds.alone sum

/-- [seed_engine::run::spread::{seed_engine::run::Run}::hand_slots]: loop body 0:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.spread.Run.hand_slots_loop.body
  (t : keys.Terms) (i : Std.U32) (i1 : Std.U32) (wide : Std.U32) (i2 : Std.U32)
  (b : Bool) (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec program.Shown) (v3 : alloc.vec.Vec program.Line)
  (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b1 : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b2 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i6 : Std.Usize) (i7 : Std.Usize) (v11 : alloc.vec.Vec check.Claim)
  (i8 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done s)
  | some k1 =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        v8 i8
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Alone)
        f.by_slot k1
    let i9 ←
      program.Plan.round
        {
          terms := t,
          parties :=
            { preparers := i, outsiders := i1, wide, narrow := i2, folds := b },
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i3,
          own_wires := i4,
          link := o,
          weighed := i5,
          folds := v8,
          run := b1,
          checks := v9,
          covered := b2,
          rounds := v10,
          firm := o1,
          seals := o2
        } a.opens
    let i10 ← i7 + 1#usize
    if i9 = i10
    then
      let i11 := a.opens
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) v1 i11
      let i12 ← s1.senders >>> i6
      let i13 ← lift (i12 &&& 1#u32)
      if i13 = 1#u32
      then
        let c ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            check.Claim) v11 i8
        let d ← check.Claim.left_in c k1
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) s.handed i11
        let v12 := index_mut_back d
        ok (cont (iter1, { s with handed := v12 }))
      else ok (cont (iter1, s))
    else ok (cont (iter1, s))

/-- [seed_engine::run::spread::{seed_engine::run::Run}::hand_slots]: loop 0:
    Source: 'seed-engine/src/run/spread.rs' -/
@[rust_loop]
def _root_.seed_engine.run.spread.Run.hand_slots_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.U32)
  (i1 : Std.U32) (wide : Std.U32) (i2 : Std.U32) (b : Bool)
  (v : alloc.vec.Vec program.Node) (v1 : alloc.vec.Vec program.Step)
  (v2 : alloc.vec.Vec program.Shown) (v3 : alloc.vec.Vec program.Line)
  (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (o : Option program.Link) (i5 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b1 : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b2 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i6 : Std.Usize) (i7 : Std.Usize) (s : store.Store)
  (v11 : alloc.vec.Vec check.Claim) (i8 : Std.Usize) :
  Result store.Store
  := do
  loop
    (fun (iter1, s1) => run.spread.Run.hand_slots_loop.body t i i1 wide i2 b v
      v1 v2 v3 v4 v5 v6 v7 i3 i4 o i5 v8 b1 v9 b2 v10 o1 o2 i6 i7 v11 i8 iter1
      s1)
    (iter, s)

/-- [seed_engine::run::spread::{seed_engine::run::Run}::hand_slots]:
    Source: 'seed-engine/src/run/spread.rs' -/
def _root_.seed_engine.run.spread.Run.hand_slots
  (self : run.Run) (i : Std.Usize) : Result run.Run := do
  let level ← self.done - self.plan.weighed
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      self.plan.folds i
  let i1 := alloc.vec.Vec.len f.levels
  let s ←
    if level < i1
    then
      do
      let i2 ← self.plan.parties.wide >>> self.me
      let i3 ← lift (i2 &&& 1#u32)
      if i3 = 1#u32
      then
        let sum ← run.spread.Run.over_slots self i level
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Folds) self.plan.folds i
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Place) f1.levels level
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) self.store.handed p
        let v := index_mut_back sum
        ok { self.store with handed := v }
      else ok self.store
    else ok self.store
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      self.plan.folds i
  let i2 := alloc.vec.Vec.len f1.by_slot
  let s1 ←
    run.spread.Run.hand_slots_loop { start := 0#usize, «end» := i2 }
      self.plan.terms self.plan.parties.preparers self.plan.parties.outsiders
      self.plan.parties.wide self.plan.parties.narrow self.plan.parties.folds
      self.plan.nodes self.plan.steps self.plan.publics self.plan.lines
      self.plan.regions self.plan.ties self.plan.numbers self.plan.factors
      self.plan.factors_ready self.plan.own_wires self.plan.link
      self.plan.weighed self.plan.folds self.plan.run self.plan.checks
      self.plan.covered self.plan.rounds self.plan.firm self.plan.seals 
      self.me self.done s self.claims i
  ok { self with store := s1 }

/-- [seed_engine::run::{seed_engine::run::Run}::prepare]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.prepare_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run) run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        self.plan.folds i
    let b ← alloc.vec.Vec.is_empty Global f.by_slot
    if b
    then
      let self1 ← run.Run.hand_level self i
      let self2 ← run.Run.hand_left self1 i
      ok (cont (iter1, self2))
    else let self1 ← run.spread.Run.hand_slots self i
         ok (cont (iter1, self1))

/-- [seed_engine::run::{seed_engine::run::Run}::prepare]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.prepare_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) :
  Result run.Run
  := do
  loop
    (fun (iter1, self1) => run.Run.prepare_loop.body iter1 self1)
    (iter, self)

/-- [seed_engine::run::{seed_engine::run::Run}::prepare]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.prepare
  (self : run.Run) : Result ((core.result.Result Unit Abort) × run.Run) := do
  let (r, self1) ← run.Run.form self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self1.waiting self1.done
    let b ← alloc.vec.Vec.is_empty Global v
    if b
    then
      let (r1, self2) ← run.Run.step_link self1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b1 ← run.Run.complete self2
        if b1
        then
          let self3 ← run.Run.batch self2
          let i := alloc.vec.Vec.len self3.claims
          let self4 ←
            run.Run.prepare_loop { start := 0#usize, «end» := i } self3
          let self5 ← run.after.Run.prepare_active self4
          let self6 ← run.firm.Run.prepare_firm self5
          ok (core.result.Result.Ok (),
            { self6 with stage := run.Stage.Prepared })
        else ok (core.result.Result.Err Abort.Order, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, self2)
    else ok (core.result.Result.Err Abort.Order, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [seed_engine::run::parts::{seed_engine::run::Run}::take_part]: loop body 0:
    Source: 'seed-engine/src/run/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.parts.Run.take_part_loop.body
  (words : Std.Usize) (shown : alloc.vec.Vec Std.U64) (factor : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← i % words
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) shown
        i1
    let i3 ← i / words
    let i4 ← factor >>> i3
    let i5 ← lift (i4 &&& 1#u8)
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← core.num.U64.wrapping_neg i6
    let i8 ← lift (i2 &&& i7)
    let (i9, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) x
        i
    let i10 ← lift (i9 ^^^ i8)
    let x1 := index_mut_back i10
    ok (cont (iter1, x1))

/-- [seed_engine::run::parts::{seed_engine::run::Run}::take_part]: loop 0:
    Source: 'seed-engine/src/run/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.run.parts.Run.take_part_loop
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (x : alloc.vec.Vec Std.U64) (shown : alloc.vec.Vec Std.U64) (factor : Std.U8)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, x1) => run.parts.Run.take_part_loop.body words shown factor
      iter1 x1)
    (iter, x)

/-- [seed_engine::run::parts::{seed_engine::run::Run}::take_part]:
    Source: 'seed-engine/src/run/parts.rs' -/
def _root_.seed_engine.run.parts.Run.take_part
  (self : run.Run) (place : Std.Usize) (reply : Slice Std.U8)
  («at» : Std.Usize) (parts : Slice mldsa.keccak.Xof) :
  Result ((core.result.Result Unit Abort) × run.Run × Std.Usize × (Slice
    mldsa.keccak.Xof))
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  match step.mask with
  | none => ok (core.result.Result.Err Abort.Order, self, «at», parts)
  | some mask =>
    match step.out with
    | none => ok (core.result.Result.Err Abort.Order, self, «at», parts)
    | some out =>
      let (d, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) self.store.points mask
      let (points, d1) := core.mem.replace d store.Data.None
      let len ← program.Step.replied { step with mask := (some mask) } self.me
      let words ← core.num.Usize.div_ceil step.count 64#usize
      match points with
      | store.Data.None =>
        let at1 ← «at» + len
        let v := index_mut_back d1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) v out
        let v1 := index_mut_back1 store.Data.None
        ok (core.result.Result.Ok (),
          { self with store := { self.store with points := v1 } }, at1, parts)
      | store.Data.Words x =>
        if len > 0#usize
        then
          let i ← «at» + len
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
              { start := «at», «end» := i }
          let r ← wire.take_bits s step.count
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let i1 ← keys.Terms.slot self.plan.terms step.slot
            let factor ← small.Small.phi_at self.small step.unseen self.me i1
            let (x1, index_mut_back1) ← Slice.index_mut_usize parts step.part
            let i2 ← «at» + len
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
                { start := «at», «end» := i2 }
            let x2 ← mldsa.keccak.Xof.absorb x1 s1
            let i3 := alloc.vec.Vec.len x
            let v := index_mut_back d1
            let x3 ←
              run.parts.Run.take_part_loop { start := 0#usize, «end» := i3 }
                words x val factor
            let at1 ← «at» + len
            let (_, index_mut_back2) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                store.Data) v out
            let v1 := index_mut_back2 (store.Data.Words x3)
            let parts1 := index_mut_back1 x2
            ok (core.result.Result.Ok (),
              { self with store := { self.store with points := v1 } }, at1,
              parts1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            let v := index_mut_back d1
            ok (r1, { self with store := { self.store with points := v } },
              «at», parts)
        else
          let at1 ← «at» + len
          let v := index_mut_back d1
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              store.Data) v out
          let v1 := index_mut_back1 points
          ok (core.result.Result.Ok (),
            { self with store := { self.store with points := v1 } }, at1,
            parts)
      | store.Data.Residues _ =>
        let at1 ← «at» + len
        let v := index_mut_back d1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) v out
        let v1 := index_mut_back1 points
        ok (core.result.Result.Ok (),
          { self with store := { self.store with points := v1 } }, at1, parts)
      | store.Data.K _ =>
        let at1 ← «at» + len
        let v := index_mut_back d1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) v out
        let v1 := index_mut_back1 points
        ok (core.result.Result.Ok (),
          { self with store := { self.store with points := v1 } }, at1, parts)
      | store.Data.F _ =>
        let at1 ← «at» + len
        let v := index_mut_back d1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) v out
        let v1 := index_mut_back1 points
        ok (core.result.Result.Ok (),
          { self with store := { self.store with points := v1 } }, at1, parts)
      | store.Data.Wide _ =>
        let at1 ← «at» + len
        let v := index_mut_back d1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) v out
        let v1 := index_mut_back1 points
        ok (core.result.Result.Ok (),
          { self with store := { self.store with points := v1 } }, at1, parts)
      | store.Data.L _ =>
        let at1 ← «at» + len
        let v := index_mut_back d1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) v out
        let v1 := index_mut_back1 points
        ok (core.result.Result.Ok (),
          { self with store := { self.store with points := v1 } }, at1, parts)
      | store.Data.Six _ =>
        let at1 ← «at» + len
        let v := index_mut_back d1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) v out
        let v1 := index_mut_back1 points
        ok (core.result.Result.Ok (),
          { self with store := { self.store with points := v1 } }, at1, parts)
      | store.Data.P _ =>
        let at1 ← «at» + len
        let v := index_mut_back d1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) v out
        let v1 := index_mut_back1 points
        ok (core.result.Result.Ok (),
          { self with store := { self.store with points := v1 } }, at1, parts)
      | store.Data.Large _ =>
        let at1 ← «at» + len
        let v := index_mut_back d1
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) v out
        let v1 := index_mut_back1 points
        ok (core.result.Result.Ok (),
          { self with store := { self.store with points := v1 } }, at1, parts)

/-- [seed_engine::run::parts::{seed_engine::run::Run}::close_parts]: loop body 0:
    Source: 'seed-engine/src/run/parts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.parts.Run.close_parts_loop.body
  (self : run.Run) (unseen : Slice Std.U32) (rest : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec mldsa.keccak.Xof) (chain : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Xof) × mldsa.keccak.Xof) mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done chain)
  | some i =>
    let (o1, parts1) ← alloc.vec.Vec.pop Global parts
    let i1 ← rule.PART_HASHES
    let b ← run.Run.holds self i1
    match o1 with
    | none => ok (cont (iter1, parts1, chain))
    | some part =>
      if b
      then
        let own ← mldsa.keccak.Xof.digest64 part
        let i2 ← Slice.index_usize unseen i
        let i3 ← i2 >>> self.me
        let i4 ← lift (i3 &&& 1#u32)
        if i4 = 1#u32
        then
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rest
              { «end» := 64#usize }
          let chain1 ← mldsa.keccak.Xof.absorb chain s
          ok (cont (iter1, parts1, chain1))
        else
          let s ← lift (Array.to_slice own)
          let chain1 ← mldsa.keccak.Xof.absorb chain s
          ok (cont (iter1, parts1, chain1))
      else ok (cont (iter1, parts1, chain))

/-- [seed_engine::run::parts::{seed_engine::run::Run}::close_parts]: loop 0:
    Source: 'seed-engine/src/run/parts.rs' -/
@[rust_loop]
def _root_.seed_engine.run.parts.Run.close_parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  (unseen : Slice Std.U32) (parts : alloc.vec.Vec mldsa.keccak.Xof)
  (rest : Slice Std.U8) (chain : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, parts1, chain1) => run.parts.Run.close_parts_loop.body self
      unseen rest iter1 parts1 chain1)
    (iter, parts, chain)

/-- [seed_engine::run::parts::{seed_engine::run::Run}::close_parts]:
    Source: 'seed-engine/src/run/parts.rs' -/
def _root_.seed_engine.run.parts.Run.close_parts
  (self : run.Run) (unseen : Slice Std.U32)
  (parts : alloc.vec.Vec mldsa.keccak.Xof) (rest : Slice Std.U8)
  (chain : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parts)
  let s1 ← lift (core.slice.Slice.reverse s)
  let i := Slice.len unseen
  let parts1 := deref_mut_back s1
  run.parts.Run.close_parts_loop { start := 0#usize, «end» := i } self unseen
    parts1 rest chain

/-- [seed_engine::run::raise]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.raise
  (last : Slice Std.Usize) (w : program.Wire) («to» : Std.Usize) :
  Result (Slice Std.Usize)
  := do
  let i ← Slice.index_usize last w
  if i < «to»
  then Slice.update last w «to»
  else ok last

/-- [seed_engine::run::last_reads]: loop body 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop0_loop0.body
  (v : alloc.vec.Vec program.Node) (i : Std.Usize)
  (reads : alloc.vec.Vec program.Wire) (iter : core.ops.range.Range Std.Usize)
  (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some k1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads k1
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let s1 ← run.raise s w n.ready
    let last1 := deref_mut_back s1
    ok (cont (iter1, last1))

/-- [seed_engine::run::last_reads]: loop 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (last : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (reads : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop0_loop0.body v i reads iter1
      last1)
    (iter, last)

/-- [seed_engine::run::last_reads]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop0.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let reads ← terms.operands n.op
    let i1 := alloc.vec.Vec.len reads
    let last1 ←
      run.last_reads_loop0_loop0 { start := 0#usize, «end» := i1 } v last i
        reads
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq n1.ring program.Ring.Bit
    let own ←
      if b
      then
        do
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) v i
        if n2.output
        then ok core.num.Usize.MAX
        else
          let n3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              program.Node) v i
          ok n3.ready
      else ok core.num.Usize.MAX
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last1)
    let s1 ← run.raise s i own
    let last2 := deref_mut_back s1
    ok (cont (iter1, last2))

/-- [seed_engine::run::last_reads]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (last : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop0.body v iter1 last1)
    (iter, last)

/-- [seed_engine::run::last_reads]: loop body 3:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop1_loop0.body
  (folded : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some t =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let s1 ← run.raise s w folded
    let last1 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut last1)
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let s3 ← run.raise s2 w1 folded
    let last2 := deref_mut_back1 s3
    ok (cont (iter1, last2))

/-- [seed_engine::run::last_reads]: loop 3:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize)
  (folded : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire)) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop1_loop0.body folded v iter1
      last1)
    (iter, last)

/-- [seed_engine::run::last_reads]: loop body 4:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop1_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some k1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        v k1
    let s1 ← run.raise s w i
    let last1 := deref_mut_back s1
    ok (cont (iter1, last1))

/-- [seed_engine::run::last_reads]: loop 4:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (last : alloc.vec.Vec Std.Usize) (v : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop1_loop1.body i v iter1 last1)
    (iter, last)

/-- [seed_engine::run::last_reads]: loop body 2:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop1.body
  (v : alloc.vec.Vec program.Line) (i : Std.Usize) (folded : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i1 =>
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v i1
    let i2 := alloc.vec.Vec.len line.form.products
    let last1 ←
      run.last_reads_loop1_loop0 { start := 0#usize, «end» := i2 } last folded
        line.form.products
    let last2 ←
      match line.form.linear with
      | none => ok last1
      | some w =>
        do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last1)
        let s1 ← run.raise s w i
        ok (deref_mut_back s1)
    let last3 ←
      match line.wire with
      | none => ok last2
      | some w =>
        do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last2)
        let s1 ← run.raise s w i
        ok (deref_mut_back s1)
    let i3 := alloc.vec.Vec.len line.parts
    let last4 ←
      run.last_reads_loop1_loop1 { start := 0#usize, «end» := i3 } i last3
        line.parts
    match line.dot with
    | none => ok (cont (iter1, last4))
    | some dot =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last4)
      let s1 ← run.raise s dot.left.wire i
      let last5 := deref_mut_back s1
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut last5)
      let s3 ← run.raise s2 dot.right.wire i
      let last6 := deref_mut_back1 s3
      ok (cont (iter1, last6))

/-- [seed_engine::run::last_reads]: loop 2:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Line)
  (i : Std.Usize) (last : alloc.vec.Vec Std.Usize) (folded : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop1.body v i folded iter1 last1)
    (iter, last)

/-- [seed_engine::run::last_reads]: loop body 6:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop2_loop0.body
  (v : alloc.vec.Vec program.Step) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some k1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) s1.also k1
    let s2 ← run.raise s w core.num.Usize.MAX
    let last1 := deref_mut_back s2
    ok (cont (iter1, last1))

/-- [seed_engine::run::last_reads]: loop 6:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (last : alloc.vec.Vec Std.Usize) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop2_loop0.body v i iter1 last1)
    (iter, last)

/-- [seed_engine::run::last_reads]: loop body 5:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop2.body
  (v : alloc.vec.Vec program.Step) (iter : core.ops.range.Range Std.Usize)
  (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let last1 ←
      match s.mask with
      | none => ok last
      | some w =>
        do
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
        let s2 ← run.raise s1 w core.num.Usize.MAX
        ok (deref_mut_back s2)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i
    let i1 := alloc.vec.Vec.len s1.also
    let last2 ←
      run.last_reads_loop2_loop0 { start := 0#usize, «end» := i1 } v last1 i
    ok (cont (iter1, last2))

/-- [seed_engine::run::last_reads]: loop 5:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (last : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop2.body v iter1 last1)
    (iter, last)

/-- [seed_engine::run::last_reads]: loop body 8:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop3_loop0.body
  (v : alloc.vec.Vec program.Numbers) (link1 : program.Link) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) ((alloc.vec.Vec Std.Usize) × program.Link))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (last, link1))
  | some b =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v i
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.U32)) n.bits b
    let i1 ← link1.after + 4#usize
    let s1 ← run.raise s w i1
    let last1 := deref_mut_back s1
    ok (cont (iter1, last1))

/-- [seed_engine::run::last_reads]: loop 8:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Numbers)
  (last : alloc.vec.Vec Std.Usize) (link1 : program.Link) (i : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × program.Link)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop3_loop0.body v link1 i iter1
      last1)
    (iter, last)

/-- [seed_engine::run::last_reads]: loop body 7:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop3.body
  (v : alloc.vec.Vec program.Numbers) (iter : core.ops.range.Range Std.Usize)
  (last : alloc.vec.Vec Std.Usize) (link1 : program.Link) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × program.Link) ((alloc.vec.Vec Std.Usize) × program.Link))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (last, link1))
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Numbers) v i
    let i1 := alloc.vec.Vec.len n.bits
    let (last1, link2) ←
      run.last_reads_loop3_loop0 { start := 0#usize, «end» := i1 } v last link1
        i
    ok (cont (iter1, last1, link2))

/-- [seed_engine::run::last_reads]: loop 7:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Numbers)
  (last : alloc.vec.Vec Std.Usize) (link1 : program.Link) :
  Result ((alloc.vec.Vec Std.Usize) × program.Link)
  := do
  loop
    (fun (iter1, last1, link2) => run.last_reads_loop3.body v iter1 last1
      link2)
    (iter, last, link1)

/-- [seed_engine::run::last_reads]: loop body 10:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop4_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec program.Dealer) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some k1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut last)
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) v i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        d.sums k1
    let i2 ← i + 4#usize
    let s2 ← run.raise s s1.nu_bits i2
    let last1 := deref_mut_back s2
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut last1)
    let d1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) v i1
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Sums)
        d1.sums k1
    let i3 ← i + 4#usize
    let s5 ← run.raise s3 s4.quotients i3
    let last2 := deref_mut_back1 s5
    ok (cont (iter1, last2))

/-- [seed_engine::run::last_reads]: loop 10:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop4_loop0
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (v : alloc.vec.Vec program.Dealer) (i1 : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop4_loop0.body i v i1 iter1 last1)
    (iter, last)

/-- [seed_engine::run::last_reads]: loop body 9:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.last_reads_loop4.body
  (i : Std.Usize) (v : alloc.vec.Vec program.Dealer)
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i1 =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.Dealer) v i1
    let i2 := alloc.vec.Vec.len d.sums
    let last1 ←
      run.last_reads_loop4_loop0 { start := 0#usize, «end» := i2 } last i v i1
    ok (cont (iter1, last1))

/-- [seed_engine::run::last_reads]: loop 9:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.last_reads_loop4
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (v : alloc.vec.Vec program.Dealer) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, last1) => run.last_reads_loop4.body i v iter1 last1)
    (iter, last)

/-- [seed_engine::run::last_reads]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.last_reads
  (plan : program.Plan) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len plan.nodes
  let last ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i
  let i1 := alloc.vec.Vec.len plan.nodes
  let last1 ←
    run.last_reads_loop0 { start := 0#usize, «end» := i1 } plan.nodes last
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      plan.folds 0#usize
  let b ← alloc.vec.Vec.is_empty Global f.blocks
  let i2 ← lift (UScalar.cast_fromBool .Usize (¬ b))
  let i3 ← plan.weighed + i2
  let f1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      plan.folds 0#usize
  let i4 ← lift (UScalar.cast_fromBool .Usize f1.split)
  let folded ← i3 + i4
  let i5 := alloc.vec.Vec.len plan.lines
  let last2 ←
    run.last_reads_loop1 { start := 0#usize, «end» := i5 } plan.lines
      plan.weighed last1 folded
  let i6 := alloc.vec.Vec.len plan.steps
  let last3 ←
    run.last_reads_loop2 { start := 0#usize, «end» := i6 } plan.steps last2
  match plan.link with
  | none => ok last3
  | some link1 =>
    let i7 := alloc.vec.Vec.len plan.numbers
    let (last4, link2) ←
      run.last_reads_loop3 { start := 0#usize, «end» := i7 } plan.numbers last3
        link1
    let i8 := alloc.vec.Vec.len link2.dealers
    run.last_reads_loop4 { start := 0#usize, «end» := i8 } last4 link2.after
      link2.dealers

/-- [seed_engine::run::clear_fill]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.clear_fill_loop.body
  (count : Std.Usize) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i ← count % 64#usize
    let i1 ← 1#u64 <<< i
    let i2 ← i1 - 1#u64
    let i3 ← c + 1#usize
    let i4 ← i3 * words
    let i5 ← i4 - 1#usize
    let i6 ← Slice.index_usize planes i5
    let i7 ← lift (i6 &&& i2)
    let s ← Slice.update planes i5 i7
    ok (cont (iter1, s))

/-- [seed_engine::run::clear_fill]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.clear_fill_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (count : Std.Usize) (words : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, planes1) => run.clear_fill_loop.body count words iter1
      planes1)
    (iter, planes)

/-- [seed_engine::run::clear_fill]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.clear_fill
  (planes : Slice Std.U64) (count : Std.Usize) : Result (Slice Std.U64) := do
  let words ← core.num.Usize.div_ceil count 64#usize
  let b ← core.num.Usize.is_multiple_of count 64#usize
  let i ← if b
          then ok 0#usize
          else let i1 := Slice.len planes
               i1 / words
  run.clear_fill_loop { start := 0#usize, «end» := i } planes count words

/-- [seed_engine::run::beside]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.beside_loop.body
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst
  : core.default.Default T) (rows : Slice T) (gaps : Slice T)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← count * s
    let i1 ← s + 1#usize
    let i2 ← count * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        T) rows { start := i, «end» := i2 }
    let out1 ←
      alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out s1
    let i3 := Slice.len gaps
    if s < i3
    then
      let t ← Slice.index_usize gaps s
      let out2 ← alloc.vec.Vec.push out1 t
      ok (cont (iter1, out2))
    else
      let t ← coredefaultDefaultInst.default
      let out2 ← alloc.vec.Vec.push out1 t
      ok (cont (iter1, out2))

/-- [seed_engine::run::beside]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.beside_loop
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst
  : core.default.Default T) (iter : core.ops.range.Range Std.Usize)
  (rows : Slice T) (gaps : Slice T) (count : Std.Usize) (out : alloc.vec.Vec T)
  :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => run.beside_loop.body coremarkerCopyInst
      coredefaultDefaultInst rows gaps count iter1 out1)
    (iter, out)

/-- [seed_engine::run::beside]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.beside
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst
  : core.default.Default T) (rows : Slice T) (gaps : Slice T)
  (count : Std.Usize) (slots : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  let i ← count + 1#usize
  let i1 ← i * slots
  let out := alloc.vec.Vec.with_capacity T i1
  run.beside_loop coremarkerCopyInst coredefaultDefaultInst
    { start := 0#usize, «end» := slots } rows gaps count out

/-- [seed_engine::run::zero]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.zero (ring : program.Ring) : Result terms.Part := do
  match ring with
  | program.Ring.Bit =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 fq.DEGREE
    ok (terms.Part.Values v)
  | program.Ring.Residue =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 fq.DEGREE
    ok (terms.Part.Values v)
  | program.Ring.K =>
    let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 32#usize
    ok (terms.Part.Bytes v)
  | program.Ring.F =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 fq.DEGREE
    ok (terms.Part.Values v)
  | program.Ring.Z _ =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 fq.DEGREE
    ok (terms.Part.Values v)
  | program.Ring.L n =>
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 256#usize
    ok (terms.Part.Wide v n)
  | program.Ring.P =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 fq.DEGREE
    ok (terms.Part.Values v)
  | program.Ring.Six =>
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 6#usize
    ok (terms.Part.Primes v)
  | program.Ring.Short =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 fq.DEGREE
    ok (terms.Part.Values v)
  | program.Ring.P26 =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 fp.DEGREE
    ok (terms.Part.Short v)
  | program.Ring.Large =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 fq.DEGREE
    ok (terms.Part.Values v)
  | program.Ring.Large6 =>
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 6#usize
    ok (terms.Part.Large v)

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop body 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.begin_loop0_loop0.body
  (mac : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some b =>
    let i ← Array.index_usize mac b
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        kept b
    let i2 ← lift (i1 ^^^ i)
    let kept1 := index_mut_back i2
    ok (cont (iter1, kept1))

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.begin_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (kept : alloc.vec.Vec Std.U8)
  (mac : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, kept1) => run.Run.begin_loop0_loop0.body mac iter1 kept1)
    (iter, kept)

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.begin_loop0.body
  (t : keys.Terms) (me : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (without : Std.U64) (rid : Array Std.U8 64#usize)
  (targets : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (kept : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (out, kept))
  | some i =>
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        targets i
    if v5 != me
    then
      let i1 ← rule.JOIN_ENDS
      let b ← rule.off without i1
      let ends ←
        if b
        then ok (Array.repeat 2#usize 0#u8)
        else
          do
          let i2 ← lift (UScalar.cast .U8 me)
          let i3 ← lift (UScalar.cast .U8 v5)
          ok (Array.make 2#usize [ i2, i3 ] : Array Std.U8 2#usize)
      let mac := Array.repeat 32#usize 0#u8
      let s ← lift (Array.to_slice rid)
      let s1 ← lift (Array.to_slice ends)
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
      let s3 ←
        keys.Keys.stream
          {
            terms := t,
            me,
            «name» := a,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t1,
            origin := o,
            salt := a1,
            «seal» := o1
          } v5 (Rust.toStr "seed-engine/join") s2
      let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut mac)
      let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
      let mac1 := to_slice_mut_back s5
      let s6 ← lift (Array.to_slice mac1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
      let s7 ← lift (Array.to_slice rid)
      let i2 ← Array.index_usize ends 1#usize
      let i3 ← Array.index_usize ends 0#usize
      let s8 ← lift (Array.to_slice (Array.make 2#usize [ i2, i3 ]))
      let s9 ← lift (Array.to_slice (Array.make 2#usize [ s7, s8 ]))
      let s10 ←
        keys.Keys.stream
          {
            terms := t,
            me,
            «name» := a,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t1,
            origin := o,
            salt := a1,
            «seal» := o1
          } v5 (Rust.toStr "seed-engine/join") s9
      let (s11, to_slice_mut_back1) ← lift (Array.to_slice_mut mac1)
      let (_, s12) ← mldsa.keccak.Stream.squeeze s10 s11
      let mac2 := to_slice_mut_back1 s12
      let kept1 ←
        run.Run.begin_loop0_loop0 { start := 0#usize, «end» := 32#usize } kept
          mac2
      ok (cont (iter1, out1, kept1))
    else ok (cont (iter1, out, kept))

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.begin_loop0
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (me : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (without : Std.U64) (rid : Array Std.U8 64#usize)
  (targets : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8)
  (kept : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, kept1) => run.Run.begin_loop0.body t me a v v1 v2 v3 v4
      t1 o a1 o1 without rid targets iter1 out1 kept1)
    (iter, out, kept)

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop body 2:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.begin_loop1.body
  (v : alloc.vec.Vec program.Node) (last : alloc.vec.Vec Std.Usize)
  (rounds : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (waiting : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (dropped : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (given : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec (alloc.vec.Vec Std.Usize)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (waiting, dropped, given))
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b : Bool ←
      match n.op with
      | program.Op.Drawn _ _ => ok false
      | program.Op.Second _ _ => ok false
      | program.Op.Low _ => ok false
      | program.Op.Sum _ _ => ok false
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok false
      | program.Op.Shown => ok false
      | program.Op.Xor _ _ => ok false
      | program.Op.Not _ => ok false
      | program.Op.And _ _ => ok false
      | program.Op.Flip _ _ => ok false
      | program.Op.Concat _ => ok false
      | program.Op.Pick _ _ => ok false
      | program.Op.Zero => ok false
    let given1 ← if b
                 then alloc.vec.Vec.push given i
                 else ok given
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let waiting1 ←
      if n1.ready <= rounds
      then
        do
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) v i
        let b1 : Bool ←
          match n2.op with
          | program.Op.Drawn _ _ => ok true
          | program.Op.Second _ _ => ok true
          | program.Op.Low _ => ok false
          | program.Op.Sum _ _ => ok false
          | program.Op.Given => ok true
          | program.Op.OfSet _ => ok false
          | program.Op.Shown => ok true
          | program.Op.Xor _ _ => ok false
          | program.Op.Not _ => ok false
          | program.Op.And _ _ => ok false
          | program.Op.Flip _ _ => ok false
          | program.Op.Concat _ => ok false
          | program.Op.Pick _ _ => ok false
          | program.Op.Zero => ok false
        if b1
        then ok waiting
        else
          let (v1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.Usize)) waiting n1.ready
          let v2 ← alloc.vec.Vec.push v1 i
          ok (index_mut_back v2)
      else ok waiting
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        last i
    if i1 <= rounds
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          last i
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) dropped i2
      let v2 ← alloc.vec.Vec.push v1 i
      let dropped1 := index_mut_back v2
      ok (cont (iter1, waiting1, dropped1, given1))
    else ok (cont (iter1, waiting1, dropped, given1))

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop 2:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.begin_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (last : alloc.vec.Vec Std.Usize) (rounds : Std.Usize)
  (waiting : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (dropped : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (given : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, waiting1, dropped1, given1) => run.Run.begin_loop1.body v last
      rounds iter1 waiting1 dropped1 given1)
    (iter, waiting, dropped, given)

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop body 4:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.begin_loop2_loop0.body
  (mac : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some b =>
    let i ← Array.index_usize mac b
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        kept b
    let i2 ← lift (i1 ^^^ i)
    let kept1 := index_mut_back i2
    ok (cont (iter1, kept1))

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop 4:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.begin_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (kept : alloc.vec.Vec Std.U8)
  (mac : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, kept1) => run.Run.begin_loop2_loop0.body mac iter1 kept1)
    (iter, kept)

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop body 3:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.begin_loop2.body
  (t : keys.Terms) (me : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (Array Std.U8 32#usize)) (t1 : keys.Tag)
  (o : keys.Origin) (a1 : Array Std.U8 64#usize) (o1 : Option sealed.Hedge)
  (without : Std.U64) (rid : Array Std.U8 64#usize)
  (targets : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (kept : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (out, kept))
  | some i =>
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        targets i
    if v5 != me
    then
      let i1 ← rule.JOIN_ENDS
      let b ← rule.off without i1
      let ends ←
        if b
        then ok (Array.repeat 2#usize 0#u8)
        else
          do
          let i2 ← lift (UScalar.cast .U8 me)
          let i3 ← lift (UScalar.cast .U8 v5)
          ok (Array.make 2#usize [ i2, i3 ] : Array Std.U8 2#usize)
      let mac := Array.repeat 32#usize 0#u8
      let s ← lift (Array.to_slice rid)
      let s1 ← lift (Array.to_slice ends)
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
      let s3 ←
        keys.Keys.stream
          {
            terms := t,
            me,
            «name» := a,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t1,
            origin := o,
            salt := a1,
            «seal» := o1
          } v5 (Rust.toStr "seed-engine/join") s2
      let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut mac)
      let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
      let mac1 := to_slice_mut_back s5
      let s6 ← lift (Array.to_slice mac1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
      let s7 ← lift (Array.to_slice rid)
      let i2 ← Array.index_usize ends 1#usize
      let i3 ← Array.index_usize ends 0#usize
      let s8 ← lift (Array.to_slice (Array.make 2#usize [ i2, i3 ]))
      let s9 ← lift (Array.to_slice (Array.make 2#usize [ s7, s8 ]))
      let s10 ←
        keys.Keys.stream
          {
            terms := t,
            me,
            «name» := a,
            pairs := v,
            sets := v1,
            seeds := v2,
            crews := v3,
            covers := v4,
            tag := t1,
            origin := o,
            salt := a1,
            «seal» := o1
          } v5 (Rust.toStr "seed-engine/join") s9
      let (s11, to_slice_mut_back1) ← lift (Array.to_slice_mut mac1)
      let (_, s12) ← mldsa.keccak.Stream.squeeze s10 s11
      let mac2 := to_slice_mut_back1 s12
      let kept1 ←
        run.Run.begin_loop2_loop0 { start := 0#usize, «end» := 32#usize } kept
          mac2
      ok (cont (iter1, out1, kept1))
    else ok (cont (iter1, out, kept))

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop 3:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.begin_loop2
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (me : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : keys.Tag) (o : keys.Origin) (a1 : Array Std.U8 64#usize)
  (o1 : Option sealed.Hedge) (without : Std.U64) (rid : Array Std.U8 64#usize)
  (targets : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.U8)
  (kept : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, kept1) => run.Run.begin_loop2.body t me a v v1 v2 v3 v4
      t1 o a1 o1 without rid targets iter1 out1 kept1)
    (iter, out, kept)

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop body 5:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.begin_loop3.body
  (v : alloc.vec.Vec program.Node) (last : alloc.vec.Vec Std.Usize)
  (rounds : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (waiting : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (dropped : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (given : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec (alloc.vec.Vec Std.Usize)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (waiting, dropped, given))
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b : Bool ←
      match n.op with
      | program.Op.Drawn _ _ => ok false
      | program.Op.Second _ _ => ok false
      | program.Op.Low _ => ok false
      | program.Op.Sum _ _ => ok false
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok false
      | program.Op.Shown => ok false
      | program.Op.Xor _ _ => ok false
      | program.Op.Not _ => ok false
      | program.Op.And _ _ => ok false
      | program.Op.Flip _ _ => ok false
      | program.Op.Concat _ => ok false
      | program.Op.Pick _ _ => ok false
      | program.Op.Zero => ok false
    let given1 ← if b
                 then alloc.vec.Vec.push given i
                 else ok given
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let waiting1 ←
      if n1.ready <= rounds
      then
        do
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) v i
        let b1 : Bool ←
          match n2.op with
          | program.Op.Drawn _ _ => ok true
          | program.Op.Second _ _ => ok true
          | program.Op.Low _ => ok false
          | program.Op.Sum _ _ => ok false
          | program.Op.Given => ok true
          | program.Op.OfSet _ => ok false
          | program.Op.Shown => ok true
          | program.Op.Xor _ _ => ok false
          | program.Op.Not _ => ok false
          | program.Op.And _ _ => ok false
          | program.Op.Flip _ _ => ok false
          | program.Op.Concat _ => ok false
          | program.Op.Pick _ _ => ok false
          | program.Op.Zero => ok false
        if b1
        then ok waiting
        else
          let (v1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.Usize)) waiting n1.ready
          let v2 ← alloc.vec.Vec.push v1 i
          ok (index_mut_back v2)
      else ok waiting
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        last i
    if i1 <= rounds
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          last i
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) dropped i2
      let v2 ← alloc.vec.Vec.push v1 i
      let dropped1 := index_mut_back v2
      ok (cont (iter1, waiting1, dropped1, given1))
    else ok (cont (iter1, waiting1, dropped, given1))

/-- [seed_engine::run::{seed_engine::run::Run}::begin]: loop 5:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.begin_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (last : alloc.vec.Vec Std.Usize) (rounds : Std.Usize)
  (waiting : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (dropped : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (given : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, waiting1, dropped1, given1) => run.Run.begin_loop3.body v last
      rounds iter1 waiting1 dropped1 given1)
    (iter, waiting, dropped, given)

/-- [seed_engine::run::{seed_engine::run::Run}::begin]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.begin
  (keys1 : keys.Keys) (salt : name.Salt) (request : name.Request)
  (held : Slice Std.U8) (plan : program.Plan) (without : Std.U64) :
  Result (core.result.Result (run.Run × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← rule.OWN_SALT
  let b ← rule.off without i
  if b
  then
    let r ← name.Request.fits request keys1 salt
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let same : Bool ←
        if plan.parties.preparers = request.preparers
        then ok (plan.parties.outsiders = request.outsiders)
        else ok false
      let same1 : Bool ←
        if same
        then do
             let b1 ← program.firm.Plan.is_firm plan
             ok (¬ b1)
        else ok false
      let same2 : Bool ←
        if same1
        then sealed.Keys.prints keys1 salt.print
        else ok false
      if plan.run
      then ok (core.result.Result.Err Abort.Order)
      else
        let b1 ← program.covering.Plan.serves plan keys1
        if b1
        then
          if same2
          then
            let rid ← name.Request.name request held
            let targets ← program.Plan.targets plan
            let i1 := alloc.vec.Vec.len targets
            let i2 ← 32#usize * i1
            let out := alloc.vec.Vec.with_capacity Std.U8 i2
            let i3 ← program.Plan.verdict_bytes plan
            let i4 ← 32#usize + i3
            let kept ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
            let kept1 ← alloc.vec.Vec.truncate Global kept 32#usize
            let i5 := alloc.vec.Vec.len targets
            let (out1, kept2) ←
              run.Run.begin_loop0 { start := 0#usize, «end» := i5 } keys1.terms
                keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds
                keys1.crews keys1.covers keys1.tag keys1.origin keys1.salt
                keys1.seal without rid targets out kept1
            let s := alloc.vec.Vec.deref out1
            ct.open_slice core.marker.CopyU8 s
            let last ← run.last_reads plan
            let rounds ← program.Plan.impl.rounds plan
            let i6 ← rounds + 1#usize
            let waiting ←
              alloc.vec.from_elem (core.clone.CloneallocvecVec
                core.clone.CloneUsize) (alloc.vec.Vec.new Std.Usize) i6
            let i7 ← rounds + 1#usize
            let dropped ←
              alloc.vec.from_elem (core.clone.CloneallocvecVec
                core.clone.CloneUsize) (alloc.vec.Vec.new Std.Usize) i7
            let i8 := alloc.vec.Vec.len plan.nodes
            let (waiting1, dropped1, given) ←
              run.Run.begin_loop1 { start := 0#usize, «end» := i8 } plan.nodes
                last rounds waiting dropped (alloc.vec.Vec.new Std.Usize)
            let nodes := alloc.vec.Vec.len plan.nodes
            let publics := alloc.vec.Vec.len plan.publics
            let steps := alloc.vec.Vec.len plan.steps
            let v ← run.nothing nodes
            let v1 ← run.nothing nodes
            let v2 ← run.nothing publics
            let v3 ← run.nothing steps
            let run1 ←
              run.Run.empty keys1 rid plan
                {
                  points := v,
                  values := v1,
                  publics := v2,
                  handed := v3,
                  stars :=
                    (alloc.vec.Vec.new
                      ((program.Wire
                      ×
                      program.Wire)
                      ×
                      store.Data))
                } kept2 without
            ok (core.result.Result.Ok
              ({ run1 with waiting := waiting1, dropped := dropped1, given },
              out1))
          else ok (core.result.Result.Err Abort.Order)
        else ok (core.result.Result.Err Abort.Order)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (run.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  else
    let r ← name.Request.admits request keys1 salt
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let same : Bool ←
        if plan.parties.preparers = request.preparers
        then ok (plan.parties.outsiders = request.outsiders)
        else ok false
      let same1 : Bool ←
        if same
        then do
             let b1 ← program.firm.Plan.is_firm plan
             ok (¬ b1)
        else ok false
      let same2 : Bool ←
        if same1
        then sealed.Keys.prints keys1 salt.print
        else ok false
      if plan.run
      then ok (core.result.Result.Err Abort.Order)
      else
        let b1 ← program.covering.Plan.serves plan keys1
        if b1
        then
          if same2
          then
            let rid ← name.Request.name request held
            let targets ← program.Plan.targets plan
            let i1 := alloc.vec.Vec.len targets
            let i2 ← 32#usize * i1
            let out := alloc.vec.Vec.with_capacity Std.U8 i2
            let i3 ← program.Plan.verdict_bytes plan
            let i4 ← 32#usize + i3
            let kept ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
            let kept1 ← alloc.vec.Vec.truncate Global kept 32#usize
            let i5 := alloc.vec.Vec.len targets
            let (out1, kept2) ←
              run.Run.begin_loop2 { start := 0#usize, «end» := i5 } keys1.terms
                keys1.me keys1.name keys1.pairs keys1.sets keys1.seeds
                keys1.crews keys1.covers keys1.tag keys1.origin keys1.salt
                keys1.seal without rid targets out kept1
            let s := alloc.vec.Vec.deref out1
            ct.open_slice core.marker.CopyU8 s
            let last ← run.last_reads plan
            let rounds ← program.Plan.impl.rounds plan
            let i6 ← rounds + 1#usize
            let waiting ←
              alloc.vec.from_elem (core.clone.CloneallocvecVec
                core.clone.CloneUsize) (alloc.vec.Vec.new Std.Usize) i6
            let i7 ← rounds + 1#usize
            let dropped ←
              alloc.vec.from_elem (core.clone.CloneallocvecVec
                core.clone.CloneUsize) (alloc.vec.Vec.new Std.Usize) i7
            let i8 := alloc.vec.Vec.len plan.nodes
            let (waiting1, dropped1, given) ←
              run.Run.begin_loop3 { start := 0#usize, «end» := i8 } plan.nodes
                last rounds waiting dropped (alloc.vec.Vec.new Std.Usize)
            let nodes := alloc.vec.Vec.len plan.nodes
            let publics := alloc.vec.Vec.len plan.publics
            let steps := alloc.vec.Vec.len plan.steps
            let v ← run.nothing nodes
            let v1 ← run.nothing nodes
            let v2 ← run.nothing publics
            let v3 ← run.nothing steps
            let run1 ←
              run.Run.empty keys1 rid plan
                {
                  points := v,
                  values := v1,
                  publics := v2,
                  handed := v3,
                  stars :=
                    (alloc.vec.Vec.new
                      ((program.Wire
                      ×
                      program.Wire)
                      ×
                      store.Data))
                } kept2 without
            ok (core.result.Result.Ok
              ({ run1 with waiting := waiting1, dropped := dropped1, given },
              out1))
          else ok (core.result.Result.Err Abort.Order)
        else ok (core.result.Result.Err Abort.Order)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (run.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual

/-- [seed_engine::run::{seed_engine::run::Run}::start]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.start
  (keys1 : keys.Keys) (salt : name.Salt) (request : name.Request)
  (held : Slice Std.U8) (plan : program.Plan) :
  Result (core.result.Result (run.Run × (alloc.vec.Vec Std.U8)) Abort)
  := do
  run.Run.begin keys1 salt request held plan 0#u64

/-- [seed_engine::run::{seed_engine::run::Run}::rid]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.impl.rid (self : run.Run) : Result (Array Std.U8 64#usize) := do
  ok self.rid

/-- [seed_engine::run::{seed_engine::run::Run}::plan]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.impl.plan (self : run.Run) : Result program.Plan := do
  ok self.plan

/-- [seed_engine::run::{seed_engine::run::Run}::done]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.impl.done (self : run.Run) : Result Std.Usize := do
  ok self.done

/-- [seed_engine::run::{seed_engine::run::Run}::take_place]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.take_place_loop.body
  (r : program.Ring) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (shown : store.Data) (iter : core.ops.range.Range Std.Usize)
  (s : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k1 =>
    let (mask, out) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v k1
    let (d, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) s.points mask
    let (points, d1) := core.mem.replace d store.Data.None
    let points1 ← terms.shift points shown r
    let v1 := index_mut_back d1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) v1 out
    let v2 := index_mut_back1 points1
    ok (cont (iter1, { s with points := v2 }))

/-- [seed_engine::run::{seed_engine::run::Run}::take_place]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.take_place_loop
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) (r : program.Ring)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (shown : store.Data) :
  Result store.Store
  := do
  loop
    (fun (iter1, s1) => run.Run.take_place_loop.body r v shown iter1 s1)
    (iter, s)

/-- [seed_engine::run::{seed_engine::run::Run}::take_place]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.take_place
  (self : run.Run) (place : Std.Usize) (reply : Slice Std.U8)
  («at» : Array Std.Usize 2#usize) (chain : mldsa.keccak.Xof) :
  Result ((core.result.Result Unit Abort) × run.Run × (Array Std.Usize 2#usize)
    × mldsa.keccak.Xof)
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let (r, at1, chain1) ← run.Run.read self step reply «at» chain
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (shown, voids) := val
    let (s, at2, chain2, r1, o) ←
      match step.mask with
      | none => ok (self.store, at1, chain1, step.ring, none)
      | some mask =>
        do
        let (s1, a, x, r2, w) ←
          match step.out with
          | none => ok (self.store, at1, chain1, step.ring, mask)
          | some out =>
            do
            let (d, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                store.Data) self.store.points mask
            let (points, d1) := core.mem.replace d store.Data.None
            let (v, r3, held) ←
              match step.ring with
              | program.Ring.Bit =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.Bit, program.Ring.Bit)
              | program.Ring.Residue =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.Residue, program.Ring.Residue)
              | program.Ring.K =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.K, program.Ring.K)
              | program.Ring.F =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.F, program.Ring.F)
              | program.Ring.Z n =>
                do
                let i ← program.Plan.held self.plan n
                let v1 := index_mut_back d1
                ok (v1, step.ring, program.Ring.Z i)
              | program.Ring.L _ =>
                let v1 := index_mut_back d1
                ok (v1, step.ring, step.ring)
              | program.Ring.P =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.P, program.Ring.P)
              | program.Ring.Six =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.Six, program.Ring.Six)
              | program.Ring.Short =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.Short, program.Ring.Short)
              | program.Ring.P26 =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.P26, program.Ring.P26)
              | program.Ring.Large =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.Large, program.Ring.Large)
              | program.Ring.Large6 =>
                let v1 := index_mut_back d1
                ok (v1, program.Ring.Large6, program.Ring.Large6)
            let points1 ← terms.shift points shown held
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                store.Data) v out
            let (_, index_mut_back2) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                store.Data) self.store.values mask
            let v1 := index_mut_back2 store.Data.None
            let v2 := index_mut_back1 points1
            ok ({ self.store with points := v2, values := v1 }, at1, chain1,
              r3, mask)
        ok (s1, a, x, r2, some w)
    let i := alloc.vec.Vec.len step.also
    let s1 ←
      run.Run.take_place_loop { start := 0#usize, «end» := i } s r1 step.also
        shown
    let s2 ←
      match step.voids with
      | none => ok s1
      | some p =>
        do
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) s1.publics p
        let v := index_mut_back voids
        ok { s1 with publics := v }
    match step.public with
    | none =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) s2.handed place
      let v := index_mut_back shown
      ok (core.result.Result.Ok (),
        { self with store := { s2 with handed := v } }, at2, chain2)
    | some p =>
      let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq r1 program.Ring.Bit
      if b
      then
        let b1 := core.option.Option.is_some o
        if b1
        then
          if step.read
          then
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                store.Data) s2.publics p
            let v := index_mut_back shown
            ok (core.result.Result.Ok (),
              { self with store := { s2 with publics := v } }, at2, chain2)
          else
            ok (core.result.Result.Ok (), { self with store := s2 }, at2,
              chain2)
        else
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              store.Data) s2.publics p
          let v := index_mut_back shown
          ok (core.result.Result.Ok (),
            { self with store := { s2 with publics := v } }, at2, chain2)
      else
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) s2.publics p
        let v := index_mut_back shown
        ok (core.result.Result.Ok (),
          { self with store := { s2 with publics := v } }, at2, chain2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, at1, chain1)

/-- [seed_engine::run::{seed_engine::run::Run}::take_places]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.take_places_loop0.body
  (a : Array Std.U8 64#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    mldsa.keccak.Xof)) (alloc.vec.Vec mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i1 =>
    let i2 ← i + 1#usize
    let x ← hash.part i2 a i1
    let parts1 ← alloc.vec.Vec.push parts x
    ok (cont (iter1, parts1))

/-- [seed_engine::run::{seed_engine::run::Run}::take_places]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.take_places_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (parts : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (alloc.vec.Vec mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, parts1) => run.Run.take_places_loop0.body a i iter1 parts1)
    (iter, parts)

/-- [seed_engine::run::{seed_engine::run::Run}::take_places]: loop body 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.take_places_loop1.body
  (reply : Slice Std.U8) (unseen : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  (chain : mldsa.keccak.Xof) («at» : Array Std.Usize 2#usize)
  (parts : alloc.vec.Vec mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run ×
    mldsa.keccak.Xof × (Array Std.Usize 2#usize) × (alloc.vec.Vec
    mldsa.keccak.Xof)) ((core.result.Result Unit Abort) × run.Run ×
    mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let s := alloc.vec.Vec.deref unseen
    let i ← Array.index_usize «at» 0#usize
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
        { start := i }
    let chain1 ← run.parts.Run.close_parts self s parts s1 chain
    ok (done (core.result.Result.Ok (), self, chain1))
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.plan.rounds self.done
    let place ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps place
    if s.unseen = 0#u32
    then
      let (r, self1, at1, chain1) ←
        run.Run.take_place self place reply «at» chain
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (cont (iter1, self1, chain1, at1, parts))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (done (r1, self1, chain1))
    else
      let (i1, index_mut_back) ← Array.index_mut_usize «at» 0#usize
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parts)
      let (r, self1, i2, s2) ← run.parts.Run.take_part self place reply i1 s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let parts1 := deref_mut_back s2
        let a := index_mut_back i2
        ok (cont (iter1, self1, chain, a, parts1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (done (r1, self1, chain))

/-- [seed_engine::run::{seed_engine::run::Run}::take_places]: loop 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.take_places_loop1
  (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  (reply : Slice Std.U8) (chain : mldsa.keccak.Xof)
  («at» : Array Std.Usize 2#usize) (unseen : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec mldsa.keccak.Xof) :
  Result ((core.result.Result Unit Abort) × run.Run × mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, self1, chain1, at1, parts1) => run.Run.take_places_loop1.body
      reply unseen iter1 self1 chain1 at1 parts1)
    (iter, self, chain, «at», parts)

/-- [seed_engine::run::{seed_engine::run::Run}::take_places]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.take_places
  (self : run.Run) (reply : Slice Std.U8) (chain : mldsa.keccak.Xof) :
  Result ((core.result.Result Unit Abort) × run.Run × mldsa.keccak.Xof)
  := do
  let «at» := Array.repeat 2#usize 0#usize
  let i ← self.done + 1#usize
  let unseen ← program.parts.Plan.parts_in self.plan i
  let i1 := alloc.vec.Vec.len unseen
  let parts ←
    run.Run.take_places_loop0 { start := 0#usize, «end» := i1 } self.g
      self.done (alloc.vec.Vec.new mldsa.keccak.Xof)
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.rounds self.done
  let i2 := alloc.vec.Vec.len v
  run.Run.take_places_loop1 { start := 0#usize, «end» := i2 } self reply chain
    «at» unseen parts

/-- [seed_engine::run::{seed_engine::run::Run}::taken]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.taken_loop.body
  (p : program.Plan) (s : store.Store) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.Claim)
  (coins : mldsa.keccak.Stream) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.Claim) × mldsa.keccak.Stream × Bool) (program.Plan × (alloc.vec.Vec
    check.Claim) × mldsa.keccak.Stream × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, v, coins, good))
  | some i =>
    let folds ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        p.folds i
    let i1 ← r - p.weighed
    let level ← i1 - 1#usize
    if good
    then
      let i2 := alloc.vec.Vec.len folds.levels
      if level < i2
      then
        let (c, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            check.Claim) v i
        let (good1, c1, coins1) ← check.Claim.fold c p folds s level coins
        let v1 := index_mut_back c1
        ok (cont (iter1, v1, coins1, good1))
      else ok (cont (iter1, v, coins, true))
    else ok (cont (iter1, v, coins, false))

/-- [seed_engine::run::{seed_engine::run::Run}::taken]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.taken_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (s : store.Store)
  (v : alloc.vec.Vec check.Claim) (r : Std.Usize) (coins : mldsa.keccak.Stream)
  (good : Bool) :
  Result (program.Plan × (alloc.vec.Vec check.Claim) × mldsa.keccak.Stream ×
    Bool)
  := do
  loop
    (fun (iter1, v1, coins1, good1) => run.Run.taken_loop.body p s r iter1 v1
      coins1 good1)
    (iter, v, coins, good)

/-- [seed_engine::run::{seed_engine::run::Run}::taken]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.taken
  (self : run.Run) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let r ← self.done + 1#usize
  let i := Slice.len reply
  let i1 ← program.Plan.replied self.plan r self.me
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let r1 ← run.sealed.Run.unsealed self reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let chain ← hash.chain r self.g
      let (r2, self1, chain1) ← run.Run.take_places self val chain
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (g, coins) ← hash.close chain1
        let weighs : Bool ←
          if r = self1.plan.weighed
          then ok true
          else ok self1.plan.run
        let i2 ← if weighs
                 then rule.WEIGHTS
                 else rule.LEVEL_COINS
        let b ← run.Run.holds self1 i2
        let coins1 ←
          if b
          then ok coins
          else
            do
            let x ← hash.chain r self1.g
            let (_, coins2) ← hash.close x
            ok coins2
        let (o, o1) ←
          match self1.plan.link with
          | none => ok (none, self1.link)
          | some link1 =>
            do
            let (l, o2) ←
              match self1.link with
              | none => ok (link1, none)
              | some state =>
                do
                let i3 ← link1.after + 1#usize
                let s ←
                  if r = i3
                  then link.State.weigh state self1.plan self1.rid self1.store
                  else ok state
                ok (link1, some s)
            ok (some l, o2)
        let (r3, self2) ←
          run.after.Run.judged
            {
              self1
                with
                plan := { self1.plan with link := o }, g, done := r, link := o1
            } r val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (good, self3, coins2) ← run.after.Run.fold_active self2 r coins1
          let i3 := alloc.vec.Vec.len self3.claims
          let (p, v, coins3, good1) ←
            run.Run.taken_loop { start := 0#usize, «end» := i3 } self3.plan
              self3.store self3.claims r coins2 good
          if good1
          then
            ok (core.result.Result.Ok (),
              { self3 with plan := p, claims := v, coins := (some coins3) })
          else
            ok (core.result.Result.Err Abort.Test,
              { self3 with plan := p, claims := v, coins := (some coins3) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r4, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self)

/-- [seed_engine::run::{seed_engine::run::Run}::joined]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.joined
  (self : run.Run) (keys1 : keys.Keys) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let i := Slice.len reply
  if i != 32#usize
  then ok (core.result.Result.Err Abort.Malformed, self)
  else
    let s := alloc.vec.Vec.deref self.kept
    let b ← hash.same reply s
    if b
    then
      let s1 ← draw.draw keys1 self.plan program.Use.Source self.rid self.store
      let s2 ← draw.draw keys1 self.plan program.Use.Mask self.rid s1
      let b1 := core.option.Option.is_some self.plan.link
      if b1
      then
        let (s3, s4) ← link.State.start self.plan self.me s2 self.without
        ok (core.result.Result.Ok (),
          { self with store := s4, link := (some s3) })
      else ok (core.result.Result.Ok (), { self with store := s2 })
    else ok (core.result.Result.Err Abort.Test, self)

/-- [seed_engine::run::{seed_engine::run::Run}::settle]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.settle
  (self : run.Run) : Result ((core.result.Result Unit Abort) × run.Run) := do
  let (result, self1) ← run.Run.form self
  run.Run.ends self1 result

/-- [seed_engine::run::{seed_engine::run::Run}::ends_of]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.ends_of
  (self : run.Run) (v : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← rule.OUTSIDER_PADS
  let b ← run.Run.holds self i
  let i1 ← lift (UScalar.cast_fromBool .U32 b)
  let i2 ← i1 <<< v
  let ends ← lift (self.plan.parties.preparers ||| i2)
  let b1 ← run.Run.prepares self
  let ends1 ←
    if b1
    then ok ends
    else
      do
      let i3 ← rule.OUTSIDER_PADS
      let b2 ← run.Run.holds self i3
      if b2
      then ok ends
      else ok 0#u32
  let i3 ← 1#u32 <<< self.me
  let i4 ← lift (~~~ i3)
  let i5 ← lift (ends1 &&& i4)
  program.members i5

/-- [seed_engine::run::{seed_engine::run::Run}::verdict_term]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.verdict_term
  (self : run.Run) (i : Std.Usize) (tested : Slice store.Data)
  (rank : Std.Usize) (w : terms.Weight) :
  Result terms.Part
  := do
  let folds ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      self.plan.folds i
  let b ← run.Run.prepares self
  if b
  then let d ← Slice.index_usize tested i
       run.Run.blinded self folds d rank w
  else run.zero folds.ring

/-- [seed_engine::run::{seed_engine::run::Run}::toward]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.toward_loop.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i3 : Std.Usize) (a : Array Std.U8 64#usize) (s : small.Small)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (s1 : run.Stage)
  (i4 : Std.Usize) (s2 : store.Store) (o3 : Option link.State)
  (v11 : alloc.vec.Vec check.Claim) (o4 : Option mldsa.keccak.Stream)
  (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8)
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v16 : alloc.vec.Vec Std.Usize) (v17 : alloc.vec.Vec terms.Weight)
  (v18 : alloc.vec.Vec lam.Lam) (v19 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v20 : alloc.vec.Vec run.after.Active) (i5 : Std.U64)
  (o5 : Option run.firm.State) (o6 : Option run.dead.Dead)
  (o7 : Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (tested : Slice store.Data)
  (rank : Std.Usize) (w : terms.Weight) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec terms.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    terms.Part)) (alloc.vec.Vec terms.Part))
  := do
  let (o8, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o8 with
  | none => ok (done parts)
  | some i6 =>
    let p1 ←
      run.Run.verdict_term
        {
          plan :=
            {
              terms := t,
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i,
              own_wires := i1,
              link := o,
              weighed := i2,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          me := i3,
          setup := a,
          small := s,
          rid := a1,
          g := a2,
          stage := s1,
          done := i4,
          store := s2,
          link := o3,
          claims := v11,
          coins := o4,
          kept := v12,
          lists := v13,
          waiting := v14,
          dropped := v15,
          given := v16,
          panels := v17,
          z := v18,
          names := v19,
          active := v20,
          without := i5,
          firm := o5,
          dead := o6,
          print := o7,
          sum := z
        } i6 tested rank w
    let parts1 ← alloc.vec.Vec.push parts p1
    ok (cont (iter1, parts1))

/-- [seed_engine::run::{seed_engine::run::Run}::toward]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.toward_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i3 : Std.Usize) (a : Array Std.U8 64#usize) (s : small.Small)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (s1 : run.Stage)
  (i4 : Std.Usize) (s2 : store.Store) (o3 : Option link.State)
  (v11 : alloc.vec.Vec check.Claim) (o4 : Option mldsa.keccak.Stream)
  (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8)
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v16 : alloc.vec.Vec Std.Usize) (v17 : alloc.vec.Vec terms.Weight)
  (v18 : alloc.vec.Vec lam.Lam) (v19 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v20 : alloc.vec.Vec run.after.Active) (i5 : Std.U64)
  (o5 : Option run.firm.State) (o6 : Option run.dead.Dead)
  (o7 : Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (tested : Slice store.Data)
  (rank : Std.Usize) (w : terms.Weight) (parts : alloc.vec.Vec terms.Part) :
  Result (alloc.vec.Vec terms.Part)
  := do
  loop
    (fun (iter1, parts1) => run.Run.toward_loop.body t p v v1 v2 v3 v4 v5 v6 v7
      i i1 o i2 v8 b v9 b1 v10 o1 o2 i3 a s a1 a2 s1 i4 s2 o3 v11 o4 v12 v13
      v14 v15 v16 v17 v18 v19 v20 i5 o5 o6 o7 z tested rank w iter1 parts1)
    (iter, parts)

/-- [seed_engine::run::{seed_engine::run::Run}::toward]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.toward
  (self : run.Run) (keys1 : keys.Keys) (tested : Slice store.Data)
  (p : (Std.Usize × Std.Usize)) (w : terms.Weight) :
  Result (alloc.vec.Vec terms.Part)
  := do
  let (rank, v) := p
  let parts := alloc.vec.Vec.with_capacity terms.Part 2#usize
  let i := alloc.vec.Vec.len self.plan.folds
  let parts1 ←
    run.Run.toward_loop { start := 0#usize, «end» := i } self.plan.terms
      self.plan.parties self.plan.nodes self.plan.steps self.plan.publics
      self.plan.lines self.plan.regions self.plan.ties self.plan.numbers
      self.plan.factors self.plan.factors_ready self.plan.own_wires
      self.plan.link self.plan.weighed self.plan.folds self.plan.run
      self.plan.checks self.plan.covered self.plan.rounds self.plan.firm
      self.plan.seals self.me self.setup self.small self.rid self.g self.stage
      self.done self.store self.link self.claims self.coins self.kept
      self.lists self.waiting self.dropped self.given self.panels self.z
      self.names self.active self.without self.firm self.dead self.print
      self.sum tested rank w parts
  let i1 ← rule.VERDICT_VIEW
  let b ← run.Run.holds self i1
  let view ← if b
             then ok self.g
             else ok self.rid
  let i2 ← rule.VERDICT_TARGET
  let b1 ← run.Run.holds self i2
  let name1 ← if b1
              then ok v
              else ok 0#usize
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parts1)
  let v1 ← run.Run.ends_of self v
  let s1 := alloc.vec.Vec.deref v1
  let i3 ← lift (UScalar.cast .U8 name1)
  let s2 ← run.cover keys1 s s1 i3 view
  ok (deref_mut_back s2)

/-- [seed_engine::run::{seed_engine::run::Run}::toward_all]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.toward_all_loop.body
  (p : program.Plan) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (s : small.Small) (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (s1 : run.Stage) (i1 : Std.Usize) (s2 : store.Store) (o : Option link.State)
  (v : alloc.vec.Vec check.Claim) (o1 : Option mldsa.keccak.Stream)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec terms.Weight) (v7 : alloc.vec.Vec lam.Lam)
  (v8 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v9 : alloc.vec.Vec run.after.Active) (i2 : Std.U64)
  (o2 : Option run.firm.State) (o3 : Option run.dead.Dead)
  (o4 : Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (keys1 : keys.Keys)
  (tested : Slice store.Data) (w : terms.Weight)
  (targets : alloc.vec.Vec Std.Usize) (rings : alloc.vec.Vec program.Ring)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (kept : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o5, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o5 with
  | none => ok (done (out, kept))
  | some rank =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        targets rank
    if i3 = i
    then
      let v10 ←
        run.Run.toward
          {
            plan := p,
            me := i,
            setup := a,
            small := s,
            rid := a1,
            g := a2,
            stage := s1,
            done := i1,
            store := s2,
            link := o,
            claims := v,
            coins := o1,
            kept := v1,
            lists := v2,
            waiting := v3,
            dropped := v4,
            given := v5,
            panels := v6,
            z := v7,
            names := v8,
            active := v9,
            without := i2,
            firm := o2,
            dead := o3,
            print := o4,
            sum := z
          } keys1 tested (rank, i) w
      let s3 := alloc.vec.Vec.deref v10
      let s4 := alloc.vec.Vec.deref rings
      let kept1 ← run.put_all kept s3 s4
      ok (cont (iter1, out, kept1))
    else
      let b ←
        run.Run.prepares
          {
            plan := p,
            me := i,
            setup := a,
            small := s,
            rid := a1,
            g := a2,
            stage := s1,
            done := i1,
            store := s2,
            link := o,
            claims := v,
            coins := o1,
            kept := v1,
            lists := v2,
            waiting := v3,
            dropped := v4,
            given := v5,
            panels := v6,
            z := v7,
            names := v8,
            active := v9,
            without := i2,
            firm := o2,
            dead := o3,
            print := o4,
            sum := z
          }
      if b
      then
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            targets rank
        let v10 ←
          run.Run.toward
            {
              plan := p,
              me := i,
              setup := a,
              small := s,
              rid := a1,
              g := a2,
              stage := s1,
              done := i1,
              store := s2,
              link := o,
              claims := v,
              coins := o1,
              kept := v1,
              lists := v2,
              waiting := v3,
              dropped := v4,
              given := v5,
              panels := v6,
              z := v7,
              names := v8,
              active := v9,
              without := i2,
              firm := o2,
              dead := o3,
              print := o4,
              sum := z
            } keys1 tested (rank, i4) w
        let s3 := alloc.vec.Vec.deref v10
        let s4 := alloc.vec.Vec.deref rings
        let out1 ← run.put_all out s3 s4
        ok (cont (iter1, out1, kept))
      else ok (cont (iter1, out, kept))

/-- [seed_engine::run::{seed_engine::run::Run}::toward_all]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.toward_all_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (s : small.Small) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (s1 : run.Stage) (i1 : Std.Usize)
  (s2 : store.Store) (o : Option link.State) (v : alloc.vec.Vec check.Claim)
  (o1 : Option mldsa.keccak.Stream) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec terms.Weight) (v7 : alloc.vec.Vec lam.Lam)
  (v8 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v9 : alloc.vec.Vec run.after.Active) (i2 : Std.U64)
  (o2 : Option run.firm.State) (o3 : Option run.dead.Dead)
  (o4 : Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (keys1 : keys.Keys)
  (tested : Slice store.Data) (w : terms.Weight) (out : alloc.vec.Vec Std.U8)
  (kept : alloc.vec.Vec Std.U8) (targets : alloc.vec.Vec Std.Usize)
  (rings : alloc.vec.Vec program.Ring) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, kept1) => run.Run.toward_all_loop.body p i a s a1 a2 s1
      i1 s2 o v o1 v1 v2 v3 v4 v5 v6 v7 v8 v9 i2 o2 o3 o4 z keys1 tested w
      targets rings iter1 out1 kept1)
    (iter, out, kept)

/-- [seed_engine::run::{seed_engine::run::Run}::toward_all]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.toward_all
  (self : run.Run) (keys1 : keys.Keys) (tested : Slice store.Data)
  (w : terms.Weight) (out : alloc.vec.Vec Std.U8) (kept : alloc.vec.Vec Std.U8)
  :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  let targets ← program.Plan.targets self.plan
  let rings ← program.Plan.rings self.plan
  let i := alloc.vec.Vec.len targets
  run.Run.toward_all_loop { start := 0#usize, «end» := i } self.plan 
    self.me self.setup self.small self.rid self.g self.stage self.done
    self.store self.link self.claims self.coins self.kept self.lists
    self.waiting self.dropped self.given self.panels self.z self.names
    self.active self.without self.firm self.dead self.print self.sum keys1
    tested w out kept targets rings

/-- [seed_engine::run::{seed_engine::run::Run}::weigh_slots]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.weigh_slots_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (p : program.Parties) (i3 : Std.Usize) (s : small.Small)
  (v : alloc.vec.Vec lam.Lam) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some s1 =>
    let slot ←
      keys.Terms.slot { n := i, f := i1, holders := a, long := l, slots := i2 }
        s1
    let weight ← gr.lagrange s p.preparers i3 slot
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) x s1
    let s2 := alloc.vec.Vec.deref v
    let l2 ← lam.Lam.embed s2 weight n
    let l3 ← lam.Lam.times l1 l2 n
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice lam.Lam) x
        s1
    let x1 := index_mut_back l3
    ok (cont (iter1, x1))

/-- [seed_engine::run::{seed_engine::run::Run}::weigh_slots]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.weigh_slots_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (p : program.Parties) (i3 : Std.Usize) (s : small.Small)
  (v : alloc.vec.Vec lam.Lam) (n : Std.Usize) (x : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, x1) => run.Run.weigh_slots_loop.body i i1 a l i2 p i3 s v n
      iter1 x1)
    (iter, x)

/-- [seed_engine::run::{seed_engine::run::Run}::weigh_slots]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.weigh_slots
  (self : run.Run) (ring : program.Ring) (tested : store.Data) :
  Result store.Data
  := do
  match ring with
  | program.Ring.Bit => ok tested
  | program.Ring.Residue => ok tested
  | program.Ring.K => ok tested
  | program.Ring.F => ok tested
  | program.Ring.Z _ => ok tested
  | program.Ring.L n =>
    match tested with
    | store.Data.None => ok store.Data.None
    | store.Data.Words _ => ok tested
    | store.Data.Residues _ => ok tested
    | store.Data.K _ => ok tested
    | store.Data.F _ => ok tested
    | store.Data.Wide _ => ok tested
    | store.Data.L x =>
      let x1 ←
        run.Run.weigh_slots_loop
          { start := 1#usize, «end» := self.plan.terms.slots }
          self.plan.terms.n self.plan.terms.f self.plan.terms.holders
          self.plan.terms.long self.plan.terms.slots self.plan.parties 
          self.me self.small self.z n x
      ok (store.Data.L x1)
    | store.Data.Six _ => ok tested
    | store.Data.P _ => ok tested
    | store.Data.Large _ => ok tested
  | program.Ring.P => ok tested
  | program.Ring.Six => ok tested
  | program.Ring.Short => ok tested
  | program.Ring.P26 => ok tested
  | program.Ring.Large => ok tested
  | program.Ring.Large6 => ok tested

/-- [seed_engine::run::{seed_engine::run::Run}::tested]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.tested (self : run.Run) (i : Std.Usize) : Result store.Data := do
  let folds ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      self.plan.folds i
  let c ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice check.Claim)
      self.claims i
  let rows ← check.Claim.tested c self.plan folds self.store
  let i1 := alloc.vec.Vec.len folds.further
  let slots ← 1#usize + i1
  let short ←
    program.Ring.Insts.CoreCmpPartialEqRing.eq folds.ring program.Ring.P26
  let i2 ← rule.LINK_SUMS
  let i3 ← rule.SHORT_SUMS
  let i4 ← lift (UScalar.cast_fromBool .Usize short)
  let i5 ← Array.index_usize (Array.make 2#usize [ i2, i3 ]) i4
  let b ← run.Run.holds self i5
  let i6 ← lift (UScalar.cast_fromBool .Usize b)
  let held ← i6 * slots
  match self.link with
  | none => ok rows
  | some link1 =>
    let (b1, _) ← program.Plan.linked self.plan folds.ring
    if b1
    then
      let i7 ← lift (UScalar.cast_fromBool .Usize short)
      let gaps ← link.State.gap link1 self.plan self.store i7 held
      if short
      then
        let s ← store.Data.p rows
        let s1 ← store.Data.p gaps
        let i8 ← folds.tested - 1#usize
        let v ←
          run.beside fp.P.Insts.CoreMarkerCopy fp.P.Insts.CoreDefaultDefault s
            s1 i8 slots
        ok (store.Data.P v)
      else
        let s ← store.Data.f rows
        let s1 ← store.Data.f gaps
        let i8 ← folds.tested - 1#usize
        let v ←
          run.beside fq.F.Insts.CoreMarkerCopy fq.F.Insts.CoreDefaultDefault s
            s1 i8 slots
        ok (store.Data.F v)
    else ok rows

/-- [seed_engine::run::{seed_engine::run::Run}::weighed]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.weighed (self : run.Run) (i : Std.Usize) : Result store.Data := do
  let wires ← run.Run.tested self i
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
      self.plan.folds i
  let b ← alloc.vec.Vec.is_empty Global f.further
  if b
  then ok wires
  else
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Folds)
        self.plan.folds i
    run.Run.weigh_slots self f1.ring wires

/-- [seed_engine::run::{seed_engine::run::Run}::all_tested]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.all_tested_loop.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i3 : Std.Usize) (a : Array Std.U8 64#usize) (s : small.Small)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (s1 : run.Stage)
  (i4 : Std.Usize) (s2 : store.Store) (o3 : Option link.State)
  (v11 : alloc.vec.Vec check.Claim) (o4 : Option mldsa.keccak.Stream)
  (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8)
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v16 : alloc.vec.Vec Std.Usize) (v17 : alloc.vec.Vec terms.Weight)
  (v18 : alloc.vec.Vec lam.Lam) (v19 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v20 : alloc.vec.Vec run.after.Active) (i5 : Std.U64)
  (o5 : Option run.firm.State) (o6 : Option run.dead.Dead)
  (o7 : Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (tested : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o8, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o8 with
  | none => ok (done tested)
  | some i6 =>
    let d ←
      run.Run.weighed
        {
          plan :=
            {
              terms := t,
              parties := p,
              nodes := v,
              steps := v1,
              publics := v2,
              lines := v3,
              regions := v4,
              ties := v5,
              numbers := v6,
              factors := v7,
              factors_ready := i,
              own_wires := i1,
              link := o,
              weighed := i2,
              folds := v8,
              run := b,
              checks := v9,
              covered := b1,
              rounds := v10,
              firm := o1,
              seals := o2
            },
          me := i3,
          setup := a,
          small := s,
          rid := a1,
          g := a2,
          stage := s1,
          done := i4,
          store := s2,
          link := o3,
          claims := v11,
          coins := o4,
          kept := v12,
          lists := v13,
          waiting := v14,
          dropped := v15,
          given := v16,
          panels := v17,
          z := v18,
          names := v19,
          active := v20,
          without := i5,
          firm := o5,
          dead := o6,
          print := o7,
          sum := z
        } i6
    let tested1 ← alloc.vec.Vec.push tested d
    ok (cont (iter1, tested1))

/-- [seed_engine::run::{seed_engine::run::Run}::all_tested]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.all_tested_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (i3 : Std.Usize) (a : Array Std.U8 64#usize) (s : small.Small)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize) (s1 : run.Stage)
  (i4 : Std.Usize) (s2 : store.Store) (o3 : Option link.State)
  (v11 : alloc.vec.Vec check.Claim) (o4 : Option mldsa.keccak.Stream)
  (v12 : alloc.vec.Vec Std.U8) (v13 : alloc.vec.Vec Std.U8)
  (v14 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v15 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v16 : alloc.vec.Vec Std.Usize) (v17 : alloc.vec.Vec terms.Weight)
  (v18 : alloc.vec.Vec lam.Lam) (v19 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v20 : alloc.vec.Vec run.after.Active) (i5 : Std.U64)
  (o5 : Option run.firm.State) (o6 : Option run.dead.Dead)
  (o7 : Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  (z : zeroize.Zeroizing (Array Std.U8 32#usize))
  (tested : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, tested1) => run.Run.all_tested_loop.body t p v v1 v2 v3 v4 v5
      v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 i3 a s a1 a2 s1 i4 s2 o3 v11 o4 v12
      v13 v14 v15 v16 v17 v18 v19 v20 i5 o5 o6 o7 z iter1 tested1)
    (iter, tested)

/-- [seed_engine::run::{seed_engine::run::Run}::all_tested]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.all_tested
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((alloc.vec.Vec store.Data) × run.Run)
  := do
  let tested := alloc.vec.Vec.with_capacity store.Data 2#usize
  let b ← run.Run.prepares self
  if b
  then
    let s ← draw.draw keys1 self.plan program.Use.Blind self.rid self.store
    let i := alloc.vec.Vec.len self.plan.folds
    let tested1 ←
      run.Run.all_tested_loop { start := 0#usize, «end» := i } self.plan.terms
        self.plan.parties self.plan.nodes self.plan.steps self.plan.publics
        self.plan.lines self.plan.regions self.plan.ties self.plan.numbers
        self.plan.factors self.plan.factors_ready self.plan.own_wires
        self.plan.link self.plan.weighed self.plan.folds self.plan.run
        self.plan.checks self.plan.covered self.plan.rounds self.plan.firm
        self.plan.seals self.me self.setup self.small self.rid self.g
        self.stage self.done s self.link self.claims self.coins self.kept
        self.lists self.waiting self.dropped self.given self.panels self.z
        self.names self.active self.without self.firm self.dead self.print
        self.sum tested
    ok (tested1, { self with store := s })
  else ok (tested, self)

/-- [seed_engine::run::{seed_engine::run::Run}::verdict]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.verdict
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((alloc.vec.Vec Std.U8) × run.Run)
  := do
  let (tested, self1) ← run.Run.all_tested self keys1
  let (weight, self2) ←
    run.Run.weight self1 self1.plan.parties.preparers 0#usize
  let i ← program.Plan.verdict_bytes self2.plan
  let v ← program.Plan.targets self2.plan
  let i1 := alloc.vec.Vec.len v
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let (kept, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) self2.kept
  let kept1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) kept
  let s := alloc.vec.Vec.deref tested
  let (out1, kept2) ←
    run.Run.toward_all { self2 with kept := v1 } keys1 s weight out kept1
  let v2 ← alloc.vec.Vec.clear Global self2.claims
  let v3 ← alloc.vec.Vec.clear Global self2.store.stars
  ok (out1,
    {
      self2
        with
        store := { self2.store with stars := v3 },
        link := none,
        claims := v2,
        kept := kept2
    })

/-- [seed_engine::run::{seed_engine::run::Run}::next]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.next
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run)
  := do
  let i ← program.Plan.impl.rounds self.plan
  if self.done = i
  then
    let (out, self1) ← run.Run.verdict self keys1
    ok (core.result.Result.Ok out, { self1 with stage := run.Stage.Verdict })
  else
    let (r, self1) ← run.after.Run.round self keys1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok val, { self1 with stage := run.Stage.Sent })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, self1)

/-- [seed_engine::run::{seed_engine::run::Run}::prepared]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.prepared
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let b ← run.Run.fits self keys1
  if b
  then
    if self.plan.run
    then
      let i ← program.Plan.impl.rounds self.plan
      if self.done = i
      then ok (core.result.Result.Err Abort.Order, self)
      else
        let b1 ←
          core.cmp.PartialEq.ne.trait_default
            run.Stage.Insts.CoreCmpPartialEqStage self.stage run.Stage.Prepared
        if b1
        then run.Run.prepare self
        else ok (core.result.Result.Ok (), self)
    else
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          run.Stage.Insts.CoreCmpPartialEqStage self.stage run.Stage.Prepared
      if b1
      then run.Run.prepare self
      else ok (core.result.Result.Ok (), self)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::run::{seed_engine::run::Run}::message]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.message_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i1 =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) s.points i2
    let v2 := index_mut_back store.Data.None
    ok (cont (iter1, { s with points := v2 }))

/-- [seed_engine::run::{seed_engine::run::Run}::message]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.message_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (s : store.Store)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result store.Store
  := do
  loop
    (fun (iter1, s1) => run.Run.message_loop.body i v iter1 s1)
    (iter, s)

/-- [seed_engine::run::{seed_engine::run::Run}::message]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.message
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run)
  := do
  let (r, self1) ← run.Run.prepared self keys1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self2) ← run.Run.next self1 keys1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self2.dropped self2.done
      let i := alloc.vec.Vec.len v
      let s ←
        run.Run.message_loop { start := 0#usize, «end» := i } self2.done
          self2.store self2.dropped
      let s1 := alloc.vec.Vec.deref val
      ct.open_slice core.marker.CopyU8 s1
      ok (core.result.Result.Ok val, { self2 with store := s })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [seed_engine::run::{seed_engine::run::Run}::slot_factor]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.slot_factor
  (self : run.Run) (p : program.Place) (s : Std.Usize) : Result k.K := do
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps p
  let k1 ← run.Run.slot_weight self s1.senders s
  let k2 ← run.Run.slot_weight self s1.senders 0#usize
  let k3 ← k.K.inverse k2
  k.K.times k1 k3

/-- [seed_engine::run::{seed_engine::run::Run}::waits_for_verdict]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.waits_for_verdict (self : run.Run) : Result Bool := do
  run.Stage.Insts.CoreCmpPartialEqStage.eq self.stage run.Stage.Verdict

/-- [seed_engine::run::{seed_engine::run::Run}::passes]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.passes
  (self : run.Run) (reply : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default run.Stage.Insts.CoreCmpPartialEqStage
      self.stage run.Stage.Verdict
  if b
  then ok (core.result.Result.Err Abort.Order)
  else
    let i := Slice.len reply
    let i1 := alloc.vec.Vec.len self.kept
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let v ← program.Plan.rings self.plan
      let s := alloc.vec.Vec.deref v
      let r ← run.negated s reply
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref val
        let s2 := alloc.vec.Vec.deref self.kept
        let b1 ← hash.same s1 s2
        if b1
        then ok (core.result.Result.Ok self.g)
        else ok (core.result.Result.Err Abort.Test)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array Std.U8 64#usize) (core.convert.FromSame Abort) residual

/-- [seed_engine::run::{seed_engine::run::Run}::bits]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.bits
  (self : run.Run) (w : program.Wire) : Result (Slice Std.U64) := do
  let d ← store.Store.point self.store w
  store.Data.words d

/-- [seed_engine::run::{seed_engine::run::Run}::residues]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.residues
  (self : run.Run) (w : program.Wire) : Result (Slice Std.U32) := do
  let d ← store.Store.point self.store w
  store.Data.residues d

/-- [seed_engine::run::{seed_engine::run::Run}::wide]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.wide
  (self : run.Run) (w : program.Wire) : Result (Slice Std.U64) := do
  let d ← store.Store.point self.store w
  store.Data.wide d

/-- [seed_engine::run::{seed_engine::run::Run}::public_wide]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.public_wide
  (self : run.Run) (p : program.Public) : Result (Slice Std.U64) := do
  let d ← store.Store.public self.store p
  store.Data.wide d

/-- [seed_engine::run::{seed_engine::run::Run}::open_until]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.open_until (self : run.Run) (round : Std.Usize) : Result Bool := do
  let b ← run.Stage.Insts.CoreCmpPartialEqStage.eq self.stage run.Stage.Ready
  if b
  then ok (self.done <= round)
  else
    let b1 ←
      run.Stage.Insts.CoreCmpPartialEqStage.eq self.stage run.Stage.Prepared
    if b1
    then ok (self.done <= round)
    else ok false

/-- [seed_engine::run::{seed_engine::run::Run}::given]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.impl.given
  (self : run.Run) (w : program.Wire) (ring : program.Ring) : Result Bool := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq node.ring ring
  if b
  then
    let b1 : Bool ←
      match node.op with
      | program.Op.Drawn _ _ => ok false
      | program.Op.Second _ _ => ok false
      | program.Op.Low _ => ok false
      | program.Op.Sum _ _ => ok false
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok false
      | program.Op.Shown => ok false
      | program.Op.Xor _ _ => ok false
      | program.Op.Not _ => ok false
      | program.Op.And _ _ => ok false
      | program.Op.Flip _ _ => ok false
      | program.Op.Concat _ => ok false
      | program.Op.Pick _ _ => ok false
      | program.Op.Zero => ok false
    if b1
    then run.Run.open_until self node.ready
    else ok false
  else ok false

/-- [seed_engine::run::{seed_engine::run::Run}::give_wide]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_wide
  (self : run.Run) (w : program.Wire) (planes : alloc.vec.Vec Std.U64) :
  Result run.Run
  := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  match node.ring with
  | program.Ring.Bit => fail panic
  | program.Ring.Residue => fail panic
  | program.Ring.K => fail panic
  | program.Ring.F => fail panic
  | program.Ring.Z n =>
    let b ← run.Run.impl.given self w node.ring
    massert b
    let i := alloc.vec.Vec.len planes
    let i1 ← self.small.m * node.count
    massert (i = i1)
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut planes)
    let i2 ← program.Plan.held self.plan n
    let s1 ← lifts.cut s i2
    let planes1 := deref_mut_back s1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) self.store.points w
    let v := index_mut_back (store.Data.Wide planes1)
    ok { self with store := { self.store with points := v } }
  | program.Ring.L _ => fail panic
  | program.Ring.P => fail panic
  | program.Ring.Six => fail panic
  | program.Ring.Short => fail panic
  | program.Ring.P26 => fail panic
  | program.Ring.Large => fail panic
  | program.Ring.Large6 => fail panic

/-- [seed_engine::run::{seed_engine::run::Run}::give_primes]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_primes
  (self : run.Run) (w : program.Wire) (points : alloc.vec.Vec Std.U64) :
  Result run.Run
  := do
  let b ← run.Run.impl.given self w program.Ring.P
  massert b
  let i := alloc.vec.Vec.len points
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  massert (i = n.count)
  let d ← store.Data.reduced (store.Data.Wide points) program.Ring.P
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back d
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::k]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.k (self : run.Run) (w : program.Wire) : Result (Slice k.K) := do
  let d ← store.Store.point self.store w
  store.Data.k d

/-- [seed_engine::run::{seed_engine::run::Run}::f]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.f (self : run.Run) (w : program.Wire) : Result (Slice fq.F) := do
  let d ← store.Store.point self.store w
  store.Data.f d

/-- [seed_engine::run::{seed_engine::run::Run}::p]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.p (self : run.Run) (w : program.Wire) : Result (Slice fp.P) := do
  let d ← store.Store.point self.store w
  store.Data.p d

/-- [seed_engine::run::{seed_engine::run::Run}::known_bits]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.known_bits
  (self : run.Run) (w : program.Wire) : Result (Slice Std.U64) := do
  let d ← store.Store.value self.store w
  store.Data.words d

/-- [seed_engine::run::{seed_engine::run::Run}::known_residues]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.known_residues
  (self : run.Run) (w : program.Wire) : Result (Slice Std.U32) := do
  let d ← store.Store.value self.store w
  store.Data.residues d

/-- [seed_engine::run::{seed_engine::run::Run}::known_k]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.known_k
  (self : run.Run) (w : program.Wire) : Result (Slice k.K) := do
  let d ← store.Store.value self.store w
  store.Data.k d

/-- [seed_engine::run::{seed_engine::run::Run}::known_f]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.known_f
  (self : run.Run) (w : program.Wire) : Result (Slice fq.F) := do
  let d ← store.Store.value self.store w
  store.Data.f d

/-- [seed_engine::run::{seed_engine::run::Run}::public_bits]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.public_bits
  (self : run.Run) (p : program.Public) : Result (Slice Std.U64) := do
  let d ← store.Store.public self.store p
  store.Data.words d

/-- [seed_engine::run::{seed_engine::run::Run}::public_residues]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.public_residues
  (self : run.Run) (p : program.Public) : Result (Slice Std.U32) := do
  let d ← store.Store.public self.store p
  store.Data.residues d

/-- [seed_engine::run::{seed_engine::run::Run}::gets]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.gets (self : run.Run) (p : program.Place) : Result Bool := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps p
  let b ←
    program.Kind.Insts.CoreCmpPartialEqKind.eq s.kind (program.Kind.Loose
      self.me)
  if b
  then
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps p
    ok (s1.round <= self.done)
  else ok false

/-- [seed_engine::run::{seed_engine::run::Run}::private_k]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.private_k
  (self : run.Run) (p : program.Place) : Result (Slice k.K) := do
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.handed p
  let all ← store.Data.k d
  let b ← run.Run.gets self p
  let i ← lift (UScalar.cast_fromBool .Usize b)
  let i1 := Slice.len all
  let i2 ← i * i1
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    k.K) all { «end» := i2 }

/-- [seed_engine::run::{seed_engine::run::Run}::private_f]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.private_f
  (self : run.Run) (p : program.Place) : Result (Slice fq.F) := do
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.handed p
  let all ← store.Data.f d
  let b ← run.Run.gets self p
  let i ← lift (UScalar.cast_fromBool .Usize b)
  let i1 := Slice.len all
  let i2 ← i * i1
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    fq.F) all { «end» := i2 }

/-- [seed_engine::run::{seed_engine::run::Run}::weights]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.weights
  (self : run.Run) (t : program.Tie) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  match self.link with
  | none =>
    Shared0Slice.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U32)
  | some link1 =>
    let i := alloc.vec.Vec.len link1.weights
    if t < i
    then
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U32))) link1.weights t
      ok (alloc.vec.Vec.deref v)
    else Shared0Slice.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U32)

/-- [seed_engine::run::{seed_engine::run::Run}::give_bits]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_bits
  (self : run.Run) (w : program.Wire) (planes : alloc.vec.Vec Std.U64) :
  Result run.Run
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let i ← core.num.Usize.div_ceil n.count 64#usize
  let words ← self.small.m * i
  let b ← run.Run.impl.given self w program.Ring.Bit
  massert b
  let i1 := alloc.vec.Vec.len planes
  massert (i1 = words)
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut planes)
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let s1 ← run.clear_fill s n1.count
  let planes1 := deref_mut_back s1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back (store.Data.Words planes1)
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::give_residues]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_residues
  (self : run.Run) (w : program.Wire) (points : alloc.vec.Vec Std.U32) :
  Result run.Run
  := do
  let b ← run.Run.impl.given self w program.Ring.Residue
  if b
  then ok ()
  else do
       let b1 ← run.Run.impl.given self w program.Ring.Short
       massert b1
  let i := alloc.vec.Vec.len points
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  massert (i = n.count)
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let d ← store.Data.reduced (store.Data.Residues points) n1.ring
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back d
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::give_large]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_large
  (self : run.Run) (w : program.Wire) (points : alloc.vec.Vec Std.U64) :
  Result run.Run
  := do
  let b ← run.Run.impl.given self w program.Ring.Large
  massert b
  let i := alloc.vec.Vec.len points
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  massert (i = n.count)
  let d ← store.Data.reduced (store.Data.Wide points) program.Ring.Large
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back d
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::give_k]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_k
  (self : run.Run) (w : program.Wire) (points : alloc.vec.Vec k.K) :
  Result run.Run
  := do
  let b ← run.Run.impl.given self w program.Ring.K
  massert b
  let i := alloc.vec.Vec.len points
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  massert (i = n.count)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back (store.Data.K points)
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::give_f]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_f
  (self : run.Run) (w : program.Wire) (points : alloc.vec.Vec fq.F) :
  Result run.Run
  := do
  let b ← run.Run.impl.given self w program.Ring.F
  massert b
  let i := alloc.vec.Vec.len points
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  massert (i = n.count)
  let d ← store.Data.reduced (store.Data.F points) program.Ring.F
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back d
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::give_p]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_p
  (self : run.Run) (w : program.Wire) (points : alloc.vec.Vec fp.P) :
  Result run.Run
  := do
  let b ← run.Run.impl.given self w program.Ring.P26
  massert b
  let i := alloc.vec.Vec.len points
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  massert (i = n.count)
  let d ← store.Data.reduced (store.Data.P points) program.Ring.P26
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.points w
  let v := index_mut_back d
  ok { self with store := { self.store with points := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::give_public]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_public
  (self : run.Run) (p : program.Public) (bits : alloc.vec.Vec Std.U64) :
  Result run.Run
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  let b ← run.Run.open_until self s.ready
  massert b
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  massert s1.given
  let i := alloc.vec.Vec.len bits
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  let i1 ← core.num.Usize.div_ceil s2.count 64#usize
  massert (i = i1)
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bits)
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  let s5 ← run.clear_fill s3 s4.count
  let bits1 := deref_mut_back s5
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.publics p
  let v := index_mut_back (store.Data.Words bits1)
  ok { self with store := { self.store with publics := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::give_picks]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_picks
  (self : run.Run) (p : program.Picks) (lanes1 : alloc.vec.Vec Std.U32) :
  Result run.Run
  := do
  let shown ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  let b ← run.Run.open_until self shown.ready
  massert b
  massert shown.given
  let i := alloc.vec.Vec.len lanes1
  massert (i = shown.count)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.publics p
  let v := index_mut_back (store.Data.Residues lanes1)
  ok { self with store := { self.store with publics := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::give_factors]: loop body 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.give_factors_loop0_loop0.body
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («over» : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) factors t
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    ok (cont (iter1, «over» || (i1 >= mldsa.ring.Q)))

/-- [seed_engine::run::{seed_engine::run::Run}::give_factors]: loop 1:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.give_factors_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (t : Std.Usize)
  («over» : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, over1) => run.Run.give_factors_loop0_loop0.body factors t
      iter1 over1)
    (iter, «over»)

/-- [seed_engine::run::{seed_engine::run::Run}::give_factors]: loop body 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.Run.give_factors_loop0.body
  (p : program.Plan) («at» : Std.Usize)
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) program.Plan)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some t =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) factors t
    let i := alloc.vec.Vec.len v
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        p.factors «at»
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) factors t
    let i2 := alloc.vec.Vec.len v1
    let «over» ←
      run.Run.give_factors_loop0_loop0 { start := 0#usize, «end» := i2 }
        factors t (i != i1)
    massert (¬ «over»)
    ok (cont iter1)

/-- [seed_engine::run::{seed_engine::run::Run}::give_factors]: loop 0:
    Source: 'seed-engine/src/run.rs' -/
@[rust_loop]
def _root_.seed_engine.run.Run.give_factors_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan) («at» : Std.Usize)
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result program.Plan
  := do
  loop
    (fun iter1 => run.Run.give_factors_loop0.body p «at» factors iter1)
    iter

/-- [seed_engine::run::{seed_engine::run::Run}::give_factors]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.give_factors
  (self : run.Run) (slot : program.Factors)
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result run.Run
  := do
  let b ← run.Run.open_until self self.done
  massert b
  let o ← program.Plan.weights_ready self.plan
  let b1 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      (some self.done) o
  massert b1
  match slot with
  | program.Factors.Direct _ _ => ok self
  | program.Factors.Given «at» =>
    match self.link with
    | none => ok self
    | some link1 =>
      let i := alloc.vec.Vec.len factors
      massert (i = program.SUMS)
      let p ←
        run.Run.give_factors_loop0 { start := 0#usize, «end» := program.SUMS }
          self.plan «at» factors
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U32))) link1.factors «at»
      let v := index_mut_back factors
      ok { self with plan := p, link := (some { link1 with factors := v }) }

/-- [seed_engine::run::{seed_engine::run::Run}::entered]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.entered
  (self : run.Run) (w : program.Wire) (ring : program.Ring) : Result Bool := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let kind : Bool ←
    match node.op with
    | program.Op.Drawn _ _ => ok false
    | program.Op.Second _ _ => ok false
    | program.Op.Low _ => ok false
    | program.Op.Sum _ _ => ok false
    | program.Op.Given => run.Run.open_until self node.ready
    | program.Op.OfSet _ => run.Run.open_until self node.ready
    | program.Op.Shown =>
      do
      let i ← node.ready - 1#usize
      run.Run.open_until self i
    | program.Op.Xor _ _ => ok false
    | program.Op.Not _ => ok false
    | program.Op.And _ _ => ok false
    | program.Op.Flip _ _ => ok false
    | program.Op.Concat _ => ok false
    | program.Op.Pick _ _ => ok false
    | program.Op.Zero => ok false
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq node.ring ring
  if b
  then
    let i ← node.known >>> self.me
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then ok kind
    else ok false
  else ok false

/-- [seed_engine::run::{seed_engine::run::Run}::enter_bits]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.enter_bits
  (self : run.Run) (w : program.Wire) (values : alloc.vec.Vec Std.U64) :
  Result run.Run
  := do
  let b ← run.Run.entered self w program.Ring.Bit
  massert b
  let i := alloc.vec.Vec.len values
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let i1 ← core.num.Usize.div_ceil n.count 64#usize
  massert (i = i1)
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  let s1 ← run.clear_fill s n1.count
  let values1 := deref_mut_back s1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.values w
  let v := index_mut_back (store.Data.Words values1)
  ok { self with store := { self.store with values := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::enter_residues]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.enter_residues
  (self : run.Run) (w : program.Wire) (values : alloc.vec.Vec Std.U32) :
  Result run.Run
  := do
  let b ← run.Run.entered self w program.Ring.Residue
  massert b
  let i := alloc.vec.Vec.len values
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  massert (i = n.count)
  let d ← store.Data.reduced (store.Data.Residues values) program.Ring.Residue
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.values w
  let v := index_mut_back d
  ok { self with store := { self.store with values := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::handed]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.handed
  (self : run.Run) (p : program.Place) (ring : program.Ring)
  (count : Std.Usize) :
  Result Bool
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps p
  let kind : Bool ←
    match step.kind with
    | program.Kind.Input _ => ok false
    | program.Kind.Note _ => ok true
    | program.Kind.Kept => ok false
    | program.Kind.Open => ok false
    | program.Kind.Loose _ => ok true
    | program.Kind.Sum => ok true
    | program.Kind.Cut _ => ok true
  if kind
  then
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring ring
    if b
    then
      if step.count = count
      then let i ← step.round - 1#usize
           run.Run.open_until self i
      else ok false
    else ok false
  else ok false

/-- [seed_engine::run::{seed_engine::run::Run}::hand_residues]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.hand_residues
  (self : run.Run) (p : program.Place) (values : alloc.vec.Vec Std.U32) :
  Result run.Run
  := do
  let i := alloc.vec.Vec.len values
  let b ← run.Run.handed self p program.Ring.Residue i
  massert b
  let d ← store.Data.reduced (store.Data.Residues values) program.Ring.Residue
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.handed p
  let v := index_mut_back d
  ok { self with store := { self.store with handed := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::hand_k]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.hand_k
  (self : run.Run) (p : program.Place) (points : alloc.vec.Vec k.K) :
  Result run.Run
  := do
  let i := alloc.vec.Vec.len points
  let b ← run.Run.handed self p program.Ring.K i
  massert b
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.handed p
  let v := index_mut_back (store.Data.K points)
  ok { self with store := { self.store with handed := v } }

/-- [seed_engine::run::{seed_engine::run::Run}::hand_f]:
    Source: 'seed-engine/src/run.rs' -/
def _root_.seed_engine.run.Run.hand_f
  (self : run.Run) (p : program.Place) (points : alloc.vec.Vec fq.F) :
  Result run.Run
  := do
  let i := alloc.vec.Vec.len points
  let b ← run.Run.handed self p program.Ring.F i
  massert b
  let d ← store.Data.reduced (store.Data.F points) program.Ring.F
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.store.handed p
  let v := index_mut_back d
  ok { self with store := { self.store with handed := v } }

end seed_engine
