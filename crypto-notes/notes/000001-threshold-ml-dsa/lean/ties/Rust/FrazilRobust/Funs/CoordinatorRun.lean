-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.Audit
import Rust.FrazilRobust.Funs.Coordinator
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.Story
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::enter]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.enter
  (self : coordinator.Coordinator) (p : (frazil.view.Name × frazil.view.Name))
  (story1 : story.Story)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name)) :
  Result (Bool × story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    frazil.view.Name)))
  := do
  let (a, k) := p
  let o ← coordinator.Coordinator.stored self a
  match o with
  | none => ok (false, story1, digests)
  | some x =>
    let o1 ← coordinator.Coordinator.stored self k
    match o1 with
    | none => ok (false, story1, digests)
    | some y =>
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          watch.Kept)) x.attempts a.index
      match o2 with
      | none => ok (false, story1, digests)
      | some kept =>
        let (i, story2) ← story.Story.source story1 x.source
        let (i1, story3) ← story.Story.source story2 y.source
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 kept.shown
        let t ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            items.Told) y.kits k.index
        let v1 ←
          alloc.vec.Vec.push story3.positions
            ({
               attempt := (i, a.index),
               kit := (i1, k.index),
               shown := v,
               told := t
             } : story.Position)
        let digests1 ← alloc.vec.Vec.push digests (kept.d, k)
        ok (true, { story3 with positions := v1 }, digests1)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::enter_all]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.enter_all_loop.body
  (self : coordinator.Coordinator)
  (positions : Slice (frazil.view.Name × frazil.view.Name))
  (iter : core.ops.range.Range Std.Usize) (story1 : story.Story)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Story ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name)) × Bool) (Bool
    × story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    frazil.view.Name))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, story1, digests))
  | some i =>
    if good
    then
      let p ← Slice.index_usize positions i
      let (good1, story2, digests1) ←
        coordinator.run.Coordinator.enter self p story1 digests
      ok (cont (iter1, story2, digests1, good1))
    else ok (cont (iter1, story1, digests, false))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::enter_all]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.enter_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (positions : Slice (frazil.view.Name × frazil.view.Name))
  (story1 : story.Story)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (good : Bool) :
  Result (Bool × story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    frazil.view.Name)))
  := do
  loop
    (fun (iter1, story2, digests1, good1) =>
      coordinator.run.Coordinator.enter_all_loop.body self positions iter1
      story2 digests1 good1)
    (iter, story1, digests, good)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::enter_all]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.enter_all
  (self : coordinator.Coordinator)
  (positions : Slice (frazil.view.Name × frazil.view.Name))
  (story1 : story.Story)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name)) :
  Result (Bool × story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    frazil.view.Name)))
  := do
  let i := Slice.len positions
  coordinator.run.Coordinator.enter_all_loop { start := 0#usize, «end» := i }
    self positions story1 digests true

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::story]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.story
  (self : coordinator.Coordinator) (signers : Std.U32)
  (coin : frazil.view.Name)
  (positions : Slice (frazil.view.Name × frazil.view.Name)) :
  Result (Option (story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    frazil.view.Name))))
  := do
  let story1 ← story.Story.new signers
  let o ← coordinator.Coordinator.stored self coin
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (i, story2) ← story.Story.source story1 val.source
    let (b, story3, digests) ←
      coordinator.run.Coordinator.enter_all self positions
        { story2 with coin := (i, coin.index) } (alloc.vec.Vec.new ((Array
        Std.U8 64#usize) × frazil.view.Name))
    if b
    then ok (some (story3, digests))
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (story.Story × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
      frazil.view.Name))) residual

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::new]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Signer.new : Result coordinator.run.Signer := do
  let a ← story.unsent
  ok
    {
      sent := a,
      terms :=
        (alloc.vec.Vec.new
          ((alloc.vec.Vec
          seed_engine.k.K)
          ×
          (Array
          Std.U8
          64#usize))),
      chain := none,
      accept := (alloc.vec.Vec.new Std.U8),
      bundles := (alloc.vec.Vec.new Std.U32)
    }

/-- [frazil_robust::coordinator::run::silent]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.silent_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec coordinator.run.Signer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.run.Signer)) (alloc.vec.Vec coordinator.run.Signer))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let s ← coordinator.run.Signer.new
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::run::silent]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.silent_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec coordinator.run.Signer) :
  Result (alloc.vec.Vec coordinator.run.Signer)
  := do
  loop
    (fun (iter1, out1) => coordinator.run.silent_loop.body iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::run::silent]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.run.silent
  (count : Std.Usize) : Result (alloc.vec.Vec coordinator.run.Signer) := do
  coordinator.run.silent_loop { start := 0#usize, «end» := count }
    (alloc.vec.Vec.new coordinator.run.Signer)

/-- [frazil_robust::coordinator::run::pairs]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.pairs_loop.body
  (attempts : Slice frazil.view.Name) (kits : Slice frazil.view.Name)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (frazil.view.Name × frazil.view.Name))) (alloc.vec.Vec (frazil.view.Name ×
    frazil.view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize attempts i
    let n1 ← Slice.index_usize kits i
    let out1 ← alloc.vec.Vec.push out (n, n1)
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::run::pairs]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (attempts : Slice frazil.view.Name)
  (kits : Slice frazil.view.Name)
  (out : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) :
  Result (alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  := do
  loop
    (fun (iter1, out1) => coordinator.run.pairs_loop.body attempts kits iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::run::pairs]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.run.pairs
  (attempts : Slice frazil.view.Name) (kits : Slice frazil.view.Name)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  := do
  coordinator.run.pairs_loop { start := 0#usize, «end» := count } attempts kits
    (alloc.vec.Vec.new (frazil.view.Name × frazil.view.Name))

/-- [frazil_robust::coordinator::run::has_name]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.has_name_loop.body
  (all : Slice frazil.view.Name) («name» : frazil.view.Name)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize all i
    let b ← frazil.view.Name.Insts.CoreCmpPartialEqName.eq n «name»
    ok (cont (iter1, out || b))

/-- [frazil_robust::coordinator::run::has_name]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.has_name_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice frazil.view.Name)
  («name» : frazil.view.Name) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.run.has_name_loop.body all «name» iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::run::has_name]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.has_name
  (all : Slice frazil.view.Name) («name» : frazil.view.Name) :
  Result Bool
  := do
  let i := Slice.len all
  coordinator.run.has_name_loop { start := 0#usize, «end» := i } all «name»
    false

/-- [frazil_robust::coordinator::run::without]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.without_loop.body
  (all : Slice frazil.view.Name) (taken : Slice frazil.view.Name)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec frazil.view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.view.Name)) (alloc.vec.Vec frazil.view.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize all i
    let b ← coordinator.run.has_name taken n
    if b
    then ok (cont (iter1, out))
    else
      let n1 ← Slice.index_usize all i
      let out1 ← alloc.vec.Vec.push out n1
      ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::run::without]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.without_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice frazil.view.Name)
  (taken : Slice frazil.view.Name) (out : alloc.vec.Vec frazil.view.Name) :
  Result (alloc.vec.Vec frazil.view.Name)
  := do
  loop
    (fun (iter1, out1) => coordinator.run.without_loop.body all taken iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::run::without]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.without
  (all : Slice frazil.view.Name) (taken : Slice frazil.view.Name) :
  Result (alloc.vec.Vec frazil.view.Name)
  := do
  let i := Slice.len all
  coordinator.run.without_loop { start := 0#usize, «end» := i } all taken
    (alloc.vec.Vec.new frazil.view.Name)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::start]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.start
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize)
  (signers : Std.U32) :
  Result ((Option (coordinator.run.Run × (alloc.vec.Vec Std.U8))) ×
    coordinator.Coordinator)
  := do
  let attempts ← coordinator.Coordinator.usable self 0#usize signers
  let kits ← coordinator.Coordinator.usable self 1#usize signers
  let coins ← coordinator.Coordinator.usable self 2#usize signers
  let i := alloc.vec.Vec.len attempts
  let i1 ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize self.schedule.length i
  let i2 := alloc.vec.Vec.len kits
  let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
  if count < self.schedule.least
  then ok (none, self)
  else
    let b ← alloc.vec.Vec.is_empty Global coins
    if b
    then ok (none, self)
    else
      let coin ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          frazil.view.Name) coins 0#usize
      let s := alloc.vec.Vec.deref attempts
      let s1 := alloc.vec.Vec.deref kits
      let positions ← coordinator.run.pairs s s1 count
      let s2 := alloc.vec.Vec.deref positions
      let o ← coordinator.run.Coordinator.story self signers coin s2
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (story1, digests) := val
        let v ← Array.index_usize self.free 0#usize
        let s3 := alloc.vec.Vec.deref v
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            frazil.view.Name) attempts { «end» := count }
        let v1 ← coordinator.run.without s3 s4
        massert (0#usize < 3#usize)
        let (v2, index_mut_back) ← Array.index_mut_usize self.free 0#usize
        let a := index_mut_back v2
        let a1 ← Array.update a 0#usize v1
        let v3 ← Array.index_usize a1 1#usize
        let s5 := alloc.vec.Vec.deref v3
        let s6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            frazil.view.Name) kits { «end» := count }
        let v4 ← coordinator.run.without s5 s6
        massert (1#usize < 3#usize)
        let (v5, index_mut_back1) ← Array.index_mut_usize a1 1#usize
        let a2 := index_mut_back1 v5
        let a3 ← Array.update a2 1#usize v4
        let v6 ← Array.index_usize a3 2#usize
        let s7 := alloc.vec.Vec.deref v6
        let s8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            frazil.view.Name) coins { «end» := 1#usize }
        let v7 ← coordinator.run.without s7 s8
        massert (2#usize < 3#usize)
        let (v8, index_mut_back2) ← Array.index_mut_usize a3 2#usize
        let a4 := index_mut_back2 v8
        let a5 ← Array.update a4 2#usize v7
        let s9 := alloc.vec.Vec.deref digests
        let a6 ← frazil.view.list self.group signers mu coin s9
        let s10 := alloc.vec.Vec.deref positions
        let entry ←
          frazil.coordinator.list_entry self.group.profile signers coin s10
        let signers1 ← coordinator.run.silent self.group.profile.t
        let i3 ← self.counts.lists + 1#u64
        let s11 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) entry { start := 1#usize }
        let v9 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s11
        ok (some
          ({
             story := { story1 with first := a6 },
             mu,
             coin,
             positions,
             digests,
             picks := (alloc.vec.Vec.new frazil.view.Picked),
             signers := signers1,
             missed := 0#u32,
             shown := none,
             cut := 0#u32,
             e := (alloc.vec.Vec.new Std.U32)
           }, v9),
          { self with free := a5, counts := { self.counts with lists := i3 } })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o1 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (coordinator.run.Run × (alloc.vec.Vec Std.U8)) residual
        ok (o1, self)

/-- [frazil_robust::coordinator::run::has_set]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.has_set_loop.body
  (all : Slice Std.U32) (set : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize all i
    ok (cont (iter1, out || (i1 = set)))

/-- [frazil_robust::coordinator::run::has_set]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.has_set_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U32) (set : Std.U32)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.run.has_set_loop.body all set iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::run::has_set]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.has_set
  (all : Slice Std.U32) (set : Std.U32) : Result Bool := do
  let i := Slice.len all
  coordinator.run.has_set_loop { start := 0#usize, «end» := i } all set false

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::try_at]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.try_at
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize) (i : Std.Usize)
  (tried : alloc.vec.Vec Std.U32) :
  Result ((Option (coordinator.run.Run × (alloc.vec.Vec Std.U8))) ×
    coordinator.Coordinator × (alloc.vec.Vec Std.U32))
  := do
  let v ← Array.index_usize self.free 0#usize
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.view.Name) v i
  let among ← coordinator.Coordinator.left self n
  let s := alloc.vec.Vec.deref tried
  let b ← coordinator.run.has_set s among
  if b
  then ok (none, self, tried)
  else
    let i1 ← core.num.U32.count_ones among
    let i2 ← lift (UScalar.cast .Usize i1)
    if i2 < self.group.profile.t
    then ok (none, self, tried)
    else
      let tried1 ← alloc.vec.Vec.push tried among
      let signers ← coordinator.Coordinator.pick self among
      let (o, self1) ← coordinator.run.Coordinator.start self mu signers
      ok (o, self1, tried1)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::list]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.list_loop.body
  (mu : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) (tried : alloc.vec.Vec Std.U32)
  (found : Option (coordinator.run.Run × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (Option
    (coordinator.run.Run × (alloc.vec.Vec Std.U8)))) (coordinator.Coordinator ×
    (Option (coordinator.run.Run × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, found))
  | some i =>
    let b := core.option.Option.is_none found
    if b
    then
      let (found1, self1, tried1) ←
        coordinator.run.Coordinator.try_at self mu i tried
      ok (cont (iter1, self1, tried1, found1))
    else ok (cont (iter1, self, tried, found))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::list]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.list_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (mu : Array Std.U8 64#usize) (tried : alloc.vec.Vec Std.U32)
  (found : Option (coordinator.run.Run × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Coordinator × (Option (coordinator.run.Run ×
    (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, self1, tried1, found1) =>
      coordinator.run.Coordinator.list_loop.body mu iter1 self1 tried1 found1)
    (iter, self, tried, found)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::list]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.list
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let v ← Array.index_usize self.free 0#usize
  let i := alloc.vec.Vec.len v
  let (self1, found) ←
    coordinator.run.Coordinator.list_loop { start := 0#usize, «end» := i } self
      mu (alloc.vec.Vec.new Std.U32) none
  match found with
  | none => ok (coordinator.Turn.Empty, self1)
  | some p =>
    let (run, entry) := p
    let s ← lift (Array.to_slice (Array.make 1#usize [ entry ]))
    coordinator.Coordinator.send self1 (coordinator.Job.List run)
      run.story.signers letter.LIST s

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::next]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.next
  (self : coordinator.Coordinator) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let (o, v) ← alloc.vec.Vec.pop Global self.docket
  match o with
  | none =>
    if self.signing
    then
      match self.task with
      | none =>
        let (l, self1) ←
          coordinator.Coordinator.rest
            { self with job := coordinator.Job.None, docket := v }
        ok (coordinator.Turn.Deliver l, self1)
      | some mu =>
        coordinator.run.Coordinator.list
          { self with job := coordinator.Job.None, docket := v } mu
    else
      let (l, self1) ←
        coordinator.Coordinator.rest
          { self with job := coordinator.Job.None, docket := v }
      ok (coordinator.Turn.Deliver l, self1)
  | some exhibit =>
    let i ← frazil.profile.Profile.all self.group.profile
    let i1 ← lift (~~~ self.named)
    let «to» ← lift (i &&& i1)
    let body ← alloc.vec.CloneVec.clone core.clone.CloneU8 exhibit.body
    let s ← lift (Array.to_slice (Array.make 1#usize [ body ]))
    coordinator.Coordinator.send
      { self with job := coordinator.Job.None, docket := v }
      (coordinator.Job.Exhibit exhibit) «to» letter.SEAL s

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::erase]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.erase
  (self : coordinator.Coordinator) (run : coordinator.run.Run) :
  Result coordinator.Coordinator
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← coordinator.body run.coin s s1 s2
  let s3 := alloc.vec.Vec.deref v
  coordinator.Coordinator.owe self run.story.signers letter.DISMISS s3

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::dismiss]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.dismiss
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (blame : coordinator.Blame) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let self1 ← coordinator.run.Coordinator.erase self run
  let i ← lift (blame.named ||| run.cut)
  let self2 ← coordinator.Coordinator.settle self1 { blame with named := i }
  coordinator.Coordinator.next self2

/-- [frazil_robust::coordinator::{frazil_robust::coordinator::Coordinator}::lose]:
    Source: 'frazil-robust/src/coordinator.rs' -/
def _root_.frazil_robust.coordinator.Coordinator.lose
  (self : coordinator.Coordinator) (watch1 : watch.Watch)
  (blame : coordinator.Blame) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let i ← self.counts.lost + 1#u64
  let i1 ← items.Source.preparers watch1.source
  let self1 ←
    coordinator.Coordinator.owe_abandon
      { self with counts := { self.counts with lost := i } } i1
  let a := Array.repeat 64#usize 0#u8
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 watch1.digest a
  let self2 ←
    if b
    then
      do
      let i2 ← items.Source.preparers watch1.source
      let s ← lift (Array.to_slice (Array.make 1#usize [ 3#u8 ]))
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v ←
        coordinator.body { batch := watch1.digest, index := 0#usize } s s1 s2
      let s3 := alloc.vec.Vec.deref v
      coordinator.Coordinator.owe self1 i2 letter.SPEND s3
    else ok self1
  let self3 ← coordinator.Coordinator.settle self2 blame
  coordinator.Coordinator.next self3

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::pick_at]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.pick_at
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (shown : Slice Std.U8) (i : Std.Usize) :
  Result (Option frazil.view.Picked)
  := do
  let (n, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (frazil.view.Name × frazil.view.Name)) run.positions i
  let o ← coordinator.Coordinator.attempt self n
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val.w
    frazil.view.picked (self.group, self.table) (run.mu, shown,
      run.story.first) i s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      frazil.view.Picked residual

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::picks]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.picks_loop.body
  (self : coordinator.Coordinator) (s : story.Story)
  (a : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v2 : alloc.vec.Vec frazil.view.Picked)
  (v3 : alloc.vec.Vec coordinator.run.Signer) (i : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i1 : Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (shown : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (picks : alloc.vec.Vec frazil.view.Picked)
  (challenges : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.view.Picked) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    frazil.view.Picked) × (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (picks, challenges))
  | some i2 =>
    let o2 ←
      coordinator.run.Coordinator.pick_at self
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
        } shown i2
    match o2 with
    | none => ok (cont (iter1, picks, challenges))
    | some x =>
      let challenges1 ← frazil.view.challenge x.pick challenges
      let picks1 ← alloc.vec.Vec.push picks x
      ok (cont (iter1, picks1, challenges1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::picks]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.picks_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (s : story.Story) (a : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v2 : alloc.vec.Vec frazil.view.Picked)
  (v3 : alloc.vec.Vec coordinator.run.Signer) (i : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i1 : Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (shown : Slice Std.U8)
  (picks : alloc.vec.Vec frazil.view.Picked)
  (challenges : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec frazil.view.Picked) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, picks1, challenges1) =>
      coordinator.run.Coordinator.picks_loop.body self s a n v v1 v2 v3 i o i1
      v4 shown iter1 picks1 challenges1)
    (iter, picks, challenges)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::picks]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.picks
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (shown : Slice Std.U8) (count : Std.Usize) :
  Result ((alloc.vec.Vec frazil.view.Picked) × (alloc.vec.Vec Std.U8))
  := do
  let i ← 52#usize * count
  let challenges := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := alloc.vec.Vec.len run.picks
  let i2 := alloc.vec.Vec.len run.picks
  let i3 ← i2 + count
  coordinator.run.Coordinator.picks_loop { start := i1, «end» := i3 } self
    run.story run.mu run.coin run.positions run.digests run.picks run.signers
    run.missed run.shown run.cut run.e shown (alloc.vec.Vec.new
    frazil.view.Picked) challenges

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::spend_at]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.spend_at
  (self : coordinator.Coordinator) (run : coordinator.run.Run) (i : Std.Usize)
  (keep : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let (self1, run1) ←
    if i < keep
    then
      do
      let (n, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (frazil.view.Name × frazil.view.Name)) run.positions i
      let self2 ← coordinator.Coordinator.spend self 0#usize n
      ok (self2, run)
    else ok (self, run)
  if i < keep
  then
    let (_, n) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.view.Name × frazil.view.Name)) run1.positions i
    coordinator.Coordinator.spend self1 1#usize n
  else
    let i1 := alloc.vec.Vec.len run1.picks
    if i < i1
    then
      let (_, n) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (frazil.view.Name × frazil.view.Name)) run1.positions i
      coordinator.Coordinator.spend self1 1#usize n
    else ok self1

/-- [frazil_robust::coordinator::run::put_first]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.put_first
  (free : alloc.vec.Vec frazil.view.Name)
  (names : alloc.vec.Vec frazil.view.Name) :
  Result (alloc.vec.Vec frazil.view.Name)
  := do
  let s := alloc.vec.Vec.deref free
  alloc.vec.Vec.extend_from_slice frazil.view.Name.Insts.CoreCloneClone names s

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::end]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.end_loop0.body
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec frazil.view.Picked)
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec frazil.view.Name)
  (kits : alloc.vec.Vec frazil.view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.view.Name) × (alloc.vec.Vec frazil.view.Name)) ((alloc.vec.Vec
    frazil.view.Name) × (alloc.vec.Vec frazil.view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (attempts, kits))
  | some i =>
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.view.Name × frazil.view.Name)) v i
    let attempts1 ← alloc.vec.Vec.push attempts n
    let i1 := alloc.vec.Vec.len v1
    if i >= i1
    then
      let (_, n1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (frazil.view.Name × frazil.view.Name)) v i
      let kits1 ← alloc.vec.Vec.push kits n1
      ok (cont (iter1, attempts1, kits1))
    else ok (cont (iter1, attempts1, kits))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::end]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.end_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec frazil.view.Picked)
  (attempts : alloc.vec.Vec frazil.view.Name)
  (kits : alloc.vec.Vec frazil.view.Name) :
  Result ((alloc.vec.Vec frazil.view.Name) × (alloc.vec.Vec frazil.view.Name))
  := do
  loop
    (fun (iter1, attempts1, kits1) =>
      coordinator.run.Coordinator.end_loop0.body v v1 iter1 attempts1 kits1)
    (iter, attempts, kits)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::end]: loop body 1:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.end_loop1.body
  (s : story.Story) (a : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v2 : alloc.vec.Vec frazil.view.Picked)
  (v3 : alloc.vec.Vec coordinator.run.Signer) (i : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i1 : Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (keep : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done self)
  | some k =>
    let i2 ← count - 1#usize
    let i3 ← i2 - k
    let self1 ←
      coordinator.run.Coordinator.spend_at self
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
        } i3 keep
    ok (cont (iter1, self1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::end]: loop 1:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.end_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (s : story.Story) (a : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v1 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v2 : alloc.vec.Vec frazil.view.Picked)
  (v3 : alloc.vec.Vec coordinator.run.Signer) (i : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i1 : Std.U32)
  (v4 : alloc.vec.Vec Std.U32) (keep : Std.Usize) (count : Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.run.Coordinator.end_loop1.body s a n v
      v1 v2 v3 i o i1 v4 keep count iter1 self1)
    (iter, self)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::end]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.end
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (keep : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let count := alloc.vec.Vec.len run.positions
  let (attempts, kits) ←
    coordinator.run.Coordinator.end_loop0 { start := keep, «end» := count }
      run.positions run.picks (alloc.vec.Vec.new frazil.view.Name)
      (alloc.vec.Vec.new frazil.view.Name)
  let (v, index_mut_back) ← Array.index_mut_usize self.free 0#usize
  let v1 ← coordinator.run.put_first v attempts
  let a := index_mut_back v1
  let (v2, index_mut_back1) ← Array.index_mut_usize a 1#usize
  let v3 ← coordinator.run.put_first v2 kits
  let a1 := index_mut_back1 v3
  let self1 ←
    coordinator.run.Coordinator.end_loop1 { start := 0#usize, «end» := count }
      { self with free := a1 } run.story run.mu run.coin run.positions
      run.digests run.picks run.signers run.missed run.shown run.cut 
      run.e keep count
  coordinator.Coordinator.spend self1 2#usize run.coin

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::note]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.note_loop.body
  (picks : alloc.vec.Vec frazil.view.Picked)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.view.Picked) picks i
    let v1 ← alloc.vec.Vec.push v p.pick.ctilde
    ok (cont (iter1, v1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::note]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.note_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 48#usize))
  (picks : alloc.vec.Vec frazil.view.Picked) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, v1) => coordinator.run.Run.note_loop.body picks iter1 v1)
    (iter, v)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::note]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.note
  (self : coordinator.run.Run) (step : story.Step)
  (picks : alloc.vec.Vec frazil.view.Picked) (sums : Slice Std.U64)
  (shown : alloc.vec.Vec Std.U8) :
  Result coordinator.run.Run
  := do
  let v ← alloc.vec.Vec.push self.story.steps step
  let i := alloc.vec.Vec.len picks
  let v1 ←
    coordinator.run.Run.note_loop { start := 0#usize, «end» := i }
      self.story.hashes picks
  let (v2, _) ← alloc.vec.Vec.append Global self.picks picks
  let v3 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 self.story.numbers sums
  ok
    {
      self
        with
        story :=
          { self.story with shown, steps := v, hashes := v1, numbers := v3 },
        picks := v2
    }

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::coin]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.impl.coin_loop.body
  (v : alloc.vec.Vec coordinator.run.Signer) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K)
    seed_engine.k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v j
    let i ← lift (UScalar.cast .Usize story.COIN)
    let o1 ← Array.index_usize s.sent i
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) o1.k c
    let sum1 ← seed_engine.k.K.plus sum k
    ok (cont (iter1, sum1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::coin]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.impl.coin_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.run.Signer) (c : Std.Usize)
  (sum : seed_engine.k.K) :
  Result seed_engine.k.K
  := do
  loop
    (fun (iter1, sum1) => coordinator.run.Run.impl.coin_loop.body v c iter1
      sum1)
    (iter, sum)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::coin]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.impl.coin
  (self : coordinator.run.Run) (c : Std.Usize) : Result seed_engine.k.K := do
  let i := alloc.vec.Vec.len self.signers
  coordinator.run.Run.impl.coin_loop { start := 0#usize, «end» := i }
    self.signers c seed_engine.k.K.ZERO

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::reply]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.reply
  (self : coordinator.run.Run) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.story.steps
  let out ←
    if b
    then
      do
      let k ← coordinator.run.Run.impl.coin self 0#usize
      let out1 ← seed_engine.k.K.encode k (alloc.vec.Vec.new Std.U8)
      let k1 ← coordinator.run.Run.impl.coin self 1#usize
      seed_engine.k.K.encode k1 out1
    else ok (alloc.vec.Vec.new Std.U8)
  seed_engine.wire.put_wide out sums 49#usize

/-- [frazil_robust::coordinator::run::add_masks]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.add_masks_loop.body
  (terms : Slice seed_engine.large.Six) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let s ← Slice.index_usize terms i
    let i2 ← Array.index_usize s 0#usize
    let i3 ← seed_engine.large.add i1 i2
    let s1 ← Slice.update sums i i3
    ok (cont (iter1, s1))

/-- [frazil_robust::coordinator::run::add_masks]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.add_masks_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (terms : Slice seed_engine.large.Six) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => coordinator.run.add_masks_loop.body terms iter1
      sums1)
    (iter, sums)

/-- [frazil_robust::coordinator::run::add_masks]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.add_masks
  (sums : Slice Std.U64) (terms : Slice seed_engine.large.Six) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len sums
  coordinator.run.add_masks_loop { start := 0#usize, «end» := i } sums terms

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::numbers]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.numbers_loop.body
  (v : alloc.vec.Vec coordinator.run.Signer) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v j
    let i ← lift (UScalar.cast .Usize story.MASK)
    let o1 ← Array.index_usize s1.sent i
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        seed_engine.large.Six) o1.p { start := «from» }
    let s3 ← coordinator.run.add_masks s s2
    let sums1 := deref_mut_back s3
    ok (cont (iter1, sums1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::numbers]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.numbers_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.run.Signer) (sums : alloc.vec.Vec Std.U64)
  («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, sums1) => coordinator.run.Run.numbers_loop.body v «from» iter1
      sums1)
    (iter, sums)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::numbers]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.numbers
  (self : coordinator.run.Run) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let sums ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let i := alloc.vec.Vec.len self.picks
  let «from» ← i - count
  let i1 := alloc.vec.Vec.len self.signers
  coordinator.run.Run.numbers_loop { start := 0#usize, «end» := i1 }
    self.signers sums «from»

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::opened]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.opened
  (self : coordinator.run.Run) : Result Std.Usize := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.run.Signer) self.signers 0#usize
  ok (alloc.vec.Vec.len s.terms)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::open_bunch]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Signer.open_bunch
  (self : coordinator.run.Signer) (b : story.Bunch) («at» : Std.Usize)
  (out : story.Open) :
  Result story.Open
  := do
  if b.kind = story.BODY
  then
    let (v, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec seed_engine.k.K) × (Array Std.U8 64#usize))) 
        self.terms b.position
    let s := alloc.vec.Vec.deref v
    let v1 ←
      alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone
        out.k s
    ok { out with k := v1 }
  else
    let i ← lift (UScalar.cast .Usize b.kind)
    let o ← Array.index_usize self.sent i
    story.Open.add out o b «at»

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::open]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.open_loop.body
  (self : coordinator.run.Run) (bunches : Slice story.Bunch) (rank : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : story.Open)
  («at» : Array Std.Usize 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Open × (Array
    Std.Usize 5#usize)) story.Open)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize bunches i
    let kind ← lift (UScalar.cast .Usize b.kind)
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) self.signers rank
    let b1 ← Slice.index_usize bunches i
    let i1 ← Array.index_usize «at» kind
    let out1 ← coordinator.run.Signer.open_bunch s b1 i1 out
    let b2 ← Slice.index_usize bunches i
    let i2 ← Array.index_usize «at» kind
    let i3 ← i2 + b2.count
    let a ← Array.update «at» kind i3
    ok (cont (iter1, out1, a))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::open]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.open_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.run.Run)
  (bunches : Slice story.Bunch) (rank : Std.Usize) (out : story.Open)
  («at» : Array Std.Usize 5#usize) :
  Result story.Open
  := do
  loop
    (fun (iter1, out1, at1) => coordinator.run.Run.open_loop.body self bunches
      rank iter1 out1 at1)
    (iter, out, «at»)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::open]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.open
  (self : coordinator.run.Run) (bunches : Slice story.Bunch) (rank : Std.Usize)
  :
  Result story.Open
  := do
  let out ← story.Open.Insts.CoreDefaultDefault.default
  let «at» := Array.repeat 5#usize 0#usize
  let i := Slice.len bunches
  coordinator.run.Run.open_loop { start := 0#usize, «end» := i } self bunches
    rank out «at»

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::show]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.show_loop.body
  (n : frazil.view.Name) (v : alloc.vec.Vec coordinator.run.Signer)
  («at» : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    let i1 ← 1#u32 <<< i
    let i2 ← lift (UScalar.cast .U8 «at»)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v j
    let s2 := alloc.vec.Vec.deref s1.accept
    let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let v1 ← coordinator.body n s s2 s3
    let s4 := alloc.vec.Vec.deref v1
    let self1 ← coordinator.Coordinator.owe self i1 letter.SHOW s4
    ok (cont (iter1, self1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::show]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.show_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (n : frazil.view.Name) (v : alloc.vec.Vec coordinator.run.Signer)
  («at» : Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.run.Coordinator.show_loop.body n v «at»
      all iter1 self1)
    (iter, self)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::show]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.show
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  («at» : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let all ← seed_engine.program.members run.story.signers
  let i := alloc.vec.Vec.len all
  coordinator.run.Coordinator.show_loop { start := 0#usize, «end» := i } self
    run.coin run.signers «at» all

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::torn]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.torn_loop.body
  (v : alloc.vec.Vec coordinator.run.Signer) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v i
    let b ← alloc.vec.Vec.is_empty Global s.bundles
    let i1 ← lift (UScalar.cast_fromBool .U32 b)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let i3 ← i1 <<< i2
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::torn]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.torn_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.run.Signer) (all : alloc.vec.Vec Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => coordinator.run.Run.torn_loop.body v all iter1 out1)
    (iter, out)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::torn]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.torn
  (self : coordinator.run.Run) : Result Std.U32 := do
  let all ← seed_engine.program.members self.story.signers
  let i := alloc.vec.Vec.len all
  coordinator.run.Run.torn_loop { start := 0#usize, «end» := i } self.signers
    all 0#u32

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::signature]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.signature_loop0.body
  (v : alloc.vec.Vec Std.U32) (values : Slice Std.U32)
  (picked : frazil.view.Picked) (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) ((Array (Array Std.U32 256#usize) 5#usize) ×
    frazil.view.Picked))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, picked))
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i3 ← mldsa.ring.add i1 i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        picked.shift i
    let i5 ← mldsa.ring.add i3 i4
    let i6 ← i / 256#usize
    let i7 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize sum i6
    let a1 ← Array.update a i7 i5
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::signature]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.signature_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (values : Slice Std.U32) (sum : Array (Array Std.U32 256#usize) 5#usize)
  (picked : frazil.view.Picked) :
  Result ((Array (Array Std.U32 256#usize) 5#usize) × frazil.view.Picked)
  := do
  loop
    (fun (iter1, sum1) => coordinator.run.Coordinator.signature_loop0.body v
      values picked iter1 sum1)
    (iter, sum)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::signature]: loop body 1:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.signature_loop1.body
  (picked : frazil.view.Picked) (iter : core.ops.range.Range Std.Usize)
  (high : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) ((Array (Array Std.U32 256#usize) 6#usize) ×
    frazil.view.Picked))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, picked))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        picked.pick.w1 i
    let i2 ← i / 256#usize
    let i3 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize high i2
    let i4 ← lift (UScalar.cast .U32 i1)
    let a1 ← Array.update a i3 i4
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::signature]: loop 1:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.signature_loop1
  (iter : core.ops.range.Range Std.Usize)
  (high : Array (Array Std.U32 256#usize) 6#usize)
  (picked : frazil.view.Picked) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × frazil.view.Picked)
  := do
  loop
    (fun (iter1, high1) => coordinator.run.Coordinator.signature_loop1.body
      picked iter1 high1)
    (iter, high)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::signature]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.signature
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (values : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let a := Array.repeat 256#usize 0#u32
  let sum := Array.repeat 5#usize a
  let a1 := Array.repeat 256#usize 0#u32
  let high := Array.repeat 6#usize a1
  let i ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 ← coordinator.run.Run.opened run
  let i2 ← i1 - 1#usize
  let picked ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.view.Picked) run.picks i2
  let i3 ← Array.index_usize frazil.profile.PLACES 0#usize
  let (sum1, picked1) ←
    coordinator.run.Coordinator.signature_loop0
      { start := 0#usize, «end» := i3 } run.e values sum picked
  let i4 ← Array.index_usize frazil.profile.PLACES 1#usize
  let (high1, picked2) ←
    coordinator.run.Coordinator.signature_loop1
      { start := 0#usize, «end» := i4 } high picked1
  let s ← lift (Array.to_slice picked2.pick.ctilde)
  let s1 ← lift (Array.to_slice sum1)
  let s2 ← lift (Array.to_slice high1)
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (good, s4) ← mldsa.verify.PublicKey.assemble self.verifier s s1 s2 s3
  if good
  then
    let out1 := deref_mut_back s4
    let s5 := alloc.vec.Vec.deref out1
    let b ← mldsa.verify.PublicKey.verify_mu self.verifier run.mu s5
    if b
    then ok (some out1)
    else ok none
  else ok none

/-- [frazil_robust::coordinator::run::add_lane]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.add_lane_loop.body
  (lanes : Std.Usize) (s : Std.Usize) (weight : Std.U32)
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some t =>
    let i ← lanes * t
    let i1 ← i + s
    let i2 ← Slice.index_usize z i1
    let i3 ← Slice.index_usize values t
    let i4 ← mldsa.ring.mul weight i3
    let i5 ← mldsa.ring.add i2 i4
    let i6 ← lanes * t
    let i7 ← i6 + s
    let s1 ← Slice.update z i7 i5
    ok (cont (iter1, s1))

/-- [frazil_robust::coordinator::run::add_lane]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.add_lane_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.U32)
  (lanes : Std.Usize) (s : Std.Usize) (weight : Std.U32)
  (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, z1) => coordinator.run.add_lane_loop.body lanes s weight
      values iter1 z1)
    (iter, z)

/-- [frazil_robust::coordinator::run::add_lane]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.add_lane
  (z : Slice Std.U32) (lanes : Std.Usize) (s : Std.Usize) (weight : Std.U32)
  (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let i1 ← i - s
  let i2 ← core.num.Usize.div_ceil i1 lanes
  coordinator.run.add_lane_loop { start := 0#usize, «end» := i2 } z lanes s
    weight values

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::add_point]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.add_point_loop.body
  (self : coordinator.run.Run) (p : frazil.profile.Profile) (j : Std.Usize)
  (holder1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some s =>
    let i ← s + 1#usize
    let weight ← seed_engine.fq.lagrange_at self.story.signers holder1 i
    let i1 ← frazil.profile.Profile.lanes p
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) self.signers j
    let s2 := alloc.vec.Vec.deref s1.bundles
    let values1 ← coordinator.run.add_lane values i1 s weight s2
    ok (cont (iter1, values1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::add_point]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.add_point_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.run.Run)
  (p : frazil.profile.Profile) (j : Std.Usize) (holder1 : Std.Usize)
  (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1) => coordinator.run.Run.add_point_loop.body self p j
      holder1 iter1 values1)
    (iter, values)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::add_point]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.add_point
  (self : coordinator.run.Run) (p : frazil.profile.Profile)
  (p1 : (Std.Usize × Std.Usize)) (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (j, holder1) := p1
  let i ← frazil.profile.Profile.lanes p
  coordinator.run.Run.add_point_loop { start := 0#usize, «end» := i } self p j
    holder1 values

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::values]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.values_loop.body
  (i : Std.U32) (v : alloc.vec.Vec items.Source) (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec story.Position) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec story.Step)
  (v4 : alloc.vec.Vec (Array Std.U8 48#usize)) (v5 : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v6 : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v7 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v8 : alloc.vec.Vec frazil.view.Picked)
  (v9 : alloc.vec.Vec coordinator.run.Signer) (i1 : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i2 : Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (p1 : frazil.profile.Profile)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U32) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (values, whole))
  | some j =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v9 j
    let b ← alloc.vec.Vec.is_empty Global s.bundles
    if whole && (¬ b)
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all j
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
      let s2 ←
        coordinator.run.Run.add_point
          {
            story :=
              {
                signers := i,
                sources := v,
                coin := p,
                positions := v1,
                first := a,
                shown := v2,
                steps := v3,
                hashes := v4,
                numbers := v5
              },
            mu := a1,
            coin := n,
            positions := v6,
            digests := v7,
            picks := v8,
            signers := v9,
            missed := i1,
            shown := o,
            cut := i2,
            e := v10
          } p1 (j, i3) s1
      let values1 := deref_mut_back s2
      ok (cont (iter1, values1, true))
    else ok (cont (iter1, values, false))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::values]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.values_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec items.Source) (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec story.Position) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec story.Step)
  (v4 : alloc.vec.Vec (Array Std.U8 48#usize)) (v5 : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v6 : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v7 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v8 : alloc.vec.Vec frazil.view.Picked)
  (v9 : alloc.vec.Vec coordinator.run.Signer) (i1 : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i2 : Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (p1 : frazil.profile.Profile)
  (all : alloc.vec.Vec Std.Usize) (values : alloc.vec.Vec Std.U32)
  (whole : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, values1, whole1) => coordinator.run.Run.values_loop.body i v p
      v1 a v2 v3 v4 v5 a1 n v6 v7 v8 v9 i1 o i2 v10 p1 all iter1 values1
      whole1)
    (iter, values, whole)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::values]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.values
  (self : coordinator.run.Run) (p : frazil.profile.Profile) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let all ← seed_engine.program.members self.story.signers
  let i ← Array.index_usize frazil.profile.PLACES 0#usize
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := alloc.vec.Vec.len all
  let (values1, whole) ←
    coordinator.run.Run.values_loop { start := 0#usize, «end» := i1 }
      self.story.signers self.story.sources self.story.coin
      self.story.positions self.story.first self.story.shown self.story.steps
      self.story.hashes self.story.numbers self.mu self.coin self.positions
      self.digests self.picks self.signers self.missed self.shown self.cut
      self.e p all values true
  if whole
  then ok (some values1)
  else ok none

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::signed_by]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.signed_by
  (self : coordinator.Coordinator) (run : coordinator.run.Run) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← coordinator.run.Run.values run self.group.profile
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    coordinator.run.Coordinator.signature self run s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::sum_of]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.sum_of
  (self : coordinator.Coordinator) («name» : frazil.view.Name)
  (run : coordinator.run.Run) :
  Result coordinator.run.Run
  := do
  let o ← coordinator.Coordinator.attempt self «name»
  match o with
  | none => ok run
  | some kept =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 kept.e
    ok { run with e := v }

/-- [frazil_robust::coordinator::run::refused]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.refused («end» : coordinator.run.End) : Result Bool := do
  match «end» with
  | coordinator.run.End.Refused => ok true
  | coordinator.run.End.Missed => ok false
  | coordinator.run.End.Passed => ok false

/-- [frazil_robust::coordinator::run::cut]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.cut_loop.body
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  («at» : Std.Usize) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let s := alloc.vec.Vec.deref got
    let i ← Slice.index_usize all j
    let s1 ← coordinator.bytes s i
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s1
        { start := «at» }
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s2
        { «end» := len }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [frazil_robust::coordinator::run::cut]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.cut_loop
  (iter : core.ops.range.Range Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  («at» : Std.Usize) (len : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.run.cut_loop.body got all «at» len iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::run::cut]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.cut
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  («at» : Std.Usize) (len : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len all
  coordinator.run.cut_loop { start := 0#usize, «end» := i } got all «at» len
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::key]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Signer.key
  (self : coordinator.run.Signer)
  (t : ((Array Std.U8 64#usize) × Std.Usize × Std.Usize))
  (key : seed_engine.k.K) (tags : Slice Std.U8) :
  Result ((Bool × Bool) × coordinator.run.Signer)
  := do
  let (d, i, j) := t
  let v ← alloc.vec.Vec.clear Global self.accept
  let v1 ← seed_engine.k.K.encode key v
  let s := alloc.vec.Vec.deref v1
  let a ← story.tag d i j 0#u8 s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) tags { «end» := story.TAG }
  let zero ← Array.Insts.CoreCmpPartialEqSlice.eq core.cmp.PartialEqU8 a s1
  let s2 := alloc.vec.Vec.deref v1
  let a1 ← story.tag d i j 1#u8 s2
  let i1 ← 2#usize * story.TAG
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) tags { start := story.TAG, «end» := i1 }
  let one ← Array.Insts.CoreCmpPartialEqSlice.eq core.cmp.PartialEqU8 a1 s3
  let (_, a2) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((alloc.vec.Vec
      seed_engine.k.K) × (Array Std.U8 64#usize))) self.terms i
  let s4 := alloc.vec.Vec.deref v1
  let a3 ← frazil.view.rejected a2 s4
  ok ((zero, one), { self with chain := (some a3), accept := v1 })

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::tags]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.tags_loop.body
  (i : Std.Usize) (all : Slice Std.Usize) (keys : Slice seed_engine.k.K)
  (parts : Slice (alloc.vec.Vec Std.U8)) (d : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.run.Run)
  (zero : Std.U32) (one : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.run.Run ×
    Std.U32 × Std.U32) (coordinator.run.Run × Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, zero, one))
  | some j =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) self.signers j
    let i1 ← Slice.index_usize all j
    let k ← Slice.index_usize keys j
    let v ← Slice.index_usize parts j
    let s1 := alloc.vec.Vec.deref v
    let ((b, b1), s2) ← coordinator.run.Signer.key s (d, i, i1) k s1
    let i2 ← lift (UScalar.cast_fromBool .U32 b)
    let i3 ← Slice.index_usize all j
    let i4 ← i2 <<< i3
    let zero1 ← lift (zero ||| i4)
    let i5 ← lift (UScalar.cast_fromBool .U32 b1)
    let i6 ← Slice.index_usize all j
    let i7 ← i5 <<< i6
    let one1 ← lift (one ||| i7)
    let v1 := index_mut_back s2
    ok (cont (iter1, { self with signers := v1 }, zero1, one1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::tags]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.tags_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.run.Run)
  (i : Std.Usize) (all : Slice Std.Usize) (keys : Slice seed_engine.k.K)
  (parts : Slice (alloc.vec.Vec Std.U8)) (d : Array Std.U8 64#usize)
  (zero : Std.U32) (one : Std.U32) :
  Result (coordinator.run.Run × Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, self1, zero1, one1) => coordinator.run.Run.tags_loop.body i
      all keys parts d iter1 self1 zero1 one1)
    (iter, self, zero, one)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::tags]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.tags
  (self : coordinator.run.Run) (p : ((Array Std.U8 64#usize) × Std.Usize))
  (all : Slice Std.Usize) (keys : Slice seed_engine.k.K)
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Array Std.U32 2#usize) × coordinator.run.Run)
  := do
  let (d, i) := p
  let i1 := Slice.len all
  let (self1, zero, one) ←
    coordinator.run.Run.tags_loop { start := 0#usize, «end» := i1 } self i all
      keys parts d 0#u32 0#u32
  ok (Array.make 2#usize [ zero, one ], self1)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::unwrap]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.unwrap_loop.body
  (terms : alloc.vec.Vec seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize) (keys : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some l =>
    let k ← Slice.index_usize keys l
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) terms l
    let k2 ← seed_engine.k.K.plus k k1
    let s ← Slice.update keys l k2
    ok (cont (iter1, s))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::unwrap]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.unwrap_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice seed_engine.k.K)
  (terms : alloc.vec.Vec seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, keys1) => coordinator.run.Run.unwrap_loop.body terms iter1
      keys1)
    (iter, keys)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::unwrap]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.unwrap
  (self : coordinator.run.Run)
  (t : ((Array Std.U8 64#usize) × Std.Usize × Std.Usize)) (part : Slice Std.U8)
  (keys : Slice seed_engine.k.K) :
  Result (coordinator.run.Run × (Slice Std.U8) × (Slice seed_engine.k.K))
  := do
  let (d, i, j) := t
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.run.Signer) self.signers j
  let a := Array.repeat 64#usize 0#u8
  let chain ← lift (core.option.Option.unwrap_or s.chain a)
  let i1 ← 2#usize * story.TAG
  let (s1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
      { start := i1 }
  let s2 ← frazil.view.wrap d i chain s1
  let part1 := index_mut_back s2
  let i2 ← 2#usize * story.TAG
  let i3 ← 2#usize * story.TAG
  let i4 := Slice.len keys
  let i5 ← 32#usize * i4
  let i6 ← i3 + i5
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) part1 { start := i2, «end» := i6 }
  let terms ← audit.elements s3
  let i7 := Slice.len keys
  let keys1 ←
    coordinator.run.Run.unwrap_loop { start := 0#usize, «end» := i7 } keys
      terms
  let (s4, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      coordinator.run.Signer) self.signers j
  let v ← alloc.vec.Vec.push s4.terms (terms, chain)
  let v1 := index_mut_back1 { s4 with terms := v }
  ok ({ self with signers := v1 }, part1, keys1)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::unlock]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Signer.unlock
  (self : coordinator.run.Signer) (p : frazil.profile.Profile)
  (t : ((Array Std.U8 64#usize) × Std.Usize × Std.Usize)) (z : Slice Std.U8) :
  Result (coordinator.run.Signer × (Slice Std.U8))
  := do
  let (d, i, j) := t
  let s := alloc.vec.Vec.deref self.accept
  let z1 ← frazil.view.lock d i j s z
  let i1 ← frazil.profile.Profile.bundles p
  let r ← seed_engine.wire.take_residues z1 i1
  match r with
  | core.result.Result.Ok values => ok ({ self with bundles := values }, z1)
  | core.result.Result.Err _ =>
    ok ({ self with bundles := (alloc.vec.Vec.new Std.U32) }, z1)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::position]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.position_loop0.body
  (i : Std.Usize) (d : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.run.Run)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (keys : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.run.Run ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec seed_engine.k.K))
    (coordinator.run.Run × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, parts, keys))
  | some j =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) parts j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut keys)
    let (self1, s2, s3) ← coordinator.run.Run.unwrap self (d, i, j) s s1
    let keys1 := deref_mut_back1 s3
    let v1 := deref_mut_back s2
    let parts1 := index_mut_back v1
    ok (cont (iter1, self1, parts1, keys1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::position]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.position_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.run.Run)
  (i : Std.Usize) (d : Array Std.U8 64#usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (keys : alloc.vec.Vec seed_engine.k.K) :
  Result (coordinator.run.Run × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, self1, parts1, keys1) =>
      coordinator.run.Run.position_loop0.body i d iter1 self1 parts1 keys1)
    (iter, self, parts, keys)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::position]: loop body 1:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.position_loop1.body
  (f : frazil.profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : frazil.profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : frazil.profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : frazil.sealed.Guards) (i9 : Std.U8) (i10 : Std.Usize)
  (d : Array Std.U8 64#usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.run.Signer)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.run.Signer) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (alloc.vec.Vec coordinator.run.Signer))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v j
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    let (v1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) parts j
    let i12 ← 2#usize * story.TAG
    let i13 ← 32#usize * i
    let i14 ← i12 + i13
    let (s2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := i14 }
    let (s3, s4) ←
      coordinator.run.Signer.unlock s1
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } (d, i10, i11) s2
    let v2 := index_mut_back2 s4
    let parts1 := index_mut_back1 v2
    let v3 := index_mut_back s3
    ok (cont (iter1, v3, parts1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::position]: loop 1:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.position_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.run.Signer) (f : frazil.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : frazil.profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : frazil.profile.Seeds)
  (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool) (g : frazil.sealed.Guards)
  (i9 : Std.U8) (i10 : Std.Usize) (d : Array Std.U8 64#usize)
  (all : alloc.vec.Vec Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec coordinator.run.Signer)
  := do
  loop
    (fun (iter1, v1, parts1) => coordinator.run.Run.position_loop1.body f i i1
      i2 i3 a i4 r i5 i6 b s i7 i8 b1 g i9 i10 d all iter1 v1 parts1)
    (iter, v, parts)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::position]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.position
  (self : coordinator.run.Run) (p : frazil.profile.Profile)
  (p1 : ((Array Std.U8 64#usize) × Std.Usize))
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) («at» : Std.Usize) :
  Result (coordinator.run.End × coordinator.run.Run)
  := do
  let (d, i) := p1
  let all ← seed_engine.program.members self.story.signers
  let i1 ← 2#usize * story.TAG
  let i2 ← frazil.view.body_bytes p
  let each ← i1 + i2
  let s := alloc.vec.Vec.deref all
  let parts ← coordinator.run.cut got s «at» each
  let keys ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO p.t
  let i3 := alloc.vec.Vec.len all
  let (self1, parts1, keys1) ←
    coordinator.run.Run.position_loop0 { start := 0#usize, «end» := i3 } self i
      d parts keys
  let s1 := alloc.vec.Vec.deref all
  let s2 := alloc.vec.Vec.deref keys1
  let s3 := alloc.vec.Vec.deref parts1
  let (shown, self2) ← coordinator.run.Run.tags self1 p1 s1 s2 s3
  let i4 ← Array.index_usize shown 1#usize
  if i4 = self2.story.signers
  then
    let i5 := alloc.vec.Vec.len all
    let v ←
      coordinator.run.Run.position_loop1 { start := 0#usize, «end» := i5 }
        self2.signers p.form p.t p.n p.f p.slots p.panels p.digits p.row 
        p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards
        p.levers i d all parts1
    ok (coordinator.run.End.Passed, { self2 with signers := v })
  else
    let i5 ← Array.index_usize shown 0#usize
    if i5 != self2.story.signers
    then ok (coordinator.run.End.Missed, { self2 with shown := (some shown) })
    else ok (coordinator.run.End.Refused, self2)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::keeper_key]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.keeper_key_loop.body
  (v : alloc.vec.Vec coordinator.run.Signer) (l : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (key : seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.large.Six) seed_engine.large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key)
  | some j =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v j
    let i ← lift (UScalar.cast .Usize story.KEEPERS)
    let o1 ← Array.index_usize s.sent i
    let i1 := alloc.vec.Vec.len o1.p
    let i2 ← i1 - count
    let i3 ← i2 + l
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) o1.p i3
    let key1 ← seed_engine.large.Six.plus key s1
    ok (cont (iter1, key1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::keeper_key]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.keeper_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.run.Signer) (l : Std.Usize)
  (count : Std.Usize) (key : seed_engine.large.Six) :
  Result seed_engine.large.Six
  := do
  loop
    (fun (iter1, key1) => coordinator.run.Run.keeper_key_loop.body v l count
      iter1 key1)
    (iter, key)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::keeper_key]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.keeper_key
  (self : coordinator.run.Run) (l : Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let key ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len self.signers
  let key1 ←
    coordinator.run.Run.keeper_key_loop { start := 0#usize, «end» := i }
      self.signers l count key
  seed_engine.large.Six.encode key1 (alloc.vec.Vec.new Std.U8)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::coin_key]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.coin_key_loop.body
  (v : alloc.vec.Vec coordinator.run.Signer) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (key : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K)
    seed_engine.k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key)
  | some j =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v j
    let i ← lift (UScalar.cast .Usize story.KEYS)
    let o1 ← Array.index_usize s.sent i
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) o1.k l
    let key1 ← seed_engine.k.K.plus key k
    ok (cont (iter1, key1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::coin_key]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.coin_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.run.Signer) (l : Std.Usize)
  (key : seed_engine.k.K) :
  Result seed_engine.k.K
  := do
  loop
    (fun (iter1, key1) => coordinator.run.Run.coin_key_loop.body v l iter1
      key1)
    (iter, key)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::coin_key]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.coin_key
  (self : coordinator.run.Run) (l : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.signers
  let key ←
    coordinator.run.Run.coin_key_loop { start := 0#usize, «end» := i }
      self.signers l seed_engine.k.K.ZERO
  seed_engine.k.K.encode key (alloc.vec.Vec.new Std.U8)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::chain]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.chain
  (self : coordinator.run.Run) (f : Std.Usize) (p : (Std.Usize × Std.Usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let (l, j) := p
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.run.Signer) self.signers l
  let v ← coordinator.run.Run.coin_key self l
  let s1 := alloc.vec.Vec.deref v
  let a ← frazil.view.chain self.story.first j s1
  let chain ← lift (core.option.Option.unwrap_or s.chain a)
  if l <= f
  then
    let i ← f + 1#usize
    let v1 ← coordinator.run.Run.keeper_key self l i
    let s2 := alloc.vec.Vec.deref v1
    frazil.view.kept chain s2
  else ok chain

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::chains]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.chains_loop.body
  (i : Std.U32) (v : alloc.vec.Vec items.Source) (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec story.Position) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec story.Step)
  (v4 : alloc.vec.Vec (Array Std.U8 48#usize)) (v5 : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v6 : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v7 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v8 : alloc.vec.Vec frazil.view.Picked) (o : Option (Array Std.U32 2#usize))
  (i1 : Std.U32) (v9 : alloc.vec.Vec Std.U32) (f : Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) («at» : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (d : Array Std.U8 64#usize)
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v10 : alloc.vec.Vec coordinator.run.Signer) (i2 : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.run.Signer) × Std.U32) ((alloc.vec.Vec coordinator.run.Signer)
    × Std.U32))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (v10, i2))
  | some l =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        l
    let chain ←
      coordinator.run.Run.chain
        {
          story :=
            {
              signers := i,
              sources := v,
              coin := p,
              positions := v1,
              first := a,
              shown := v2,
              steps := v3,
              hashes := v4,
              numbers := v5
            },
          mu := a1,
          coin := n,
          positions := v6,
          digests := v7,
          picks := v8,
          signers := v10,
          missed := i2,
          shown := o,
          cut := i1,
          e := v9
        } f (l, i3)
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        l
    let s ← lift (Array.to_slice chain)
    let tag ← story.tag d «from» i4 story.CHAIN s
    let s1 := alloc.vec.Vec.deref got
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        l
    let s2 ← coordinator.bytes s1 i5
    let i6 ← «at» + story.TAG
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) s2 { start := «at», «end» := i6 }
    let b ← Array.Insts.CoreCmpPartialEqSlice.ne core.cmp.PartialEqU8 tag s3
    let i7 ← lift (UScalar.cast_fromBool .U32 b)
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        l
    let i9 ← i7 <<< i8
    let i10 ← lift (i2 ||| i9)
    let (s4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v10 l
    let v11 := index_mut_back { s4 with chain := (some chain) }
    ok (cont (iter1, v11, i10))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::chains]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.chains_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec items.Source) (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec story.Position) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec Std.U8) (v3 : alloc.vec.Vec story.Step)
  (v4 : alloc.vec.Vec (Array Std.U8 48#usize)) (v5 : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (n : frazil.view.Name)
  (v6 : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (v7 : alloc.vec.Vec ((Array Std.U8 64#usize) × frazil.view.Name))
  (v8 : alloc.vec.Vec frazil.view.Picked)
  (v9 : alloc.vec.Vec coordinator.run.Signer) (i1 : Std.U32)
  (o : Option (Array Std.U32 2#usize)) (i2 : Std.U32)
  (v10 : alloc.vec.Vec Std.U32) (f : Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) («at» : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (d : Array Std.U8 64#usize)
  («from» : Std.Usize) :
  Result ((alloc.vec.Vec coordinator.run.Signer) × Std.U32)
  := do
  loop
    (fun (iter1, v11, i3) => coordinator.run.Run.chains_loop.body i v p v1 a v2
      v3 v4 v5 a1 n v6 v7 v8 o i2 v10 f got «at» all d «from» iter1 v11 i3)
    (iter, v9, i1)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::chains]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.chains
  (self : coordinator.run.Run) (f : Std.Usize)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) («at» : Std.Usize) :
  Result coordinator.run.Run
  := do
  let all ← seed_engine.program.members self.story.signers
  let d ← story.Story.d self.story
  let «from» ← coordinator.run.Run.opened self
  let i := alloc.vec.Vec.len all
  let (v, i1) ←
    coordinator.run.Run.chains_loop { start := 0#usize, «end» := i }
      self.story.signers self.story.sources self.story.coin
      self.story.positions self.story.first self.story.shown self.story.steps
      self.story.hashes self.story.numbers self.mu self.coin self.positions
      self.digests self.picks self.signers self.missed self.shown self.cut
      self.e f got «at» all d «from»
  ok { self with signers := v, missed := i1 }

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::open]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Coordinator.open_loop.body
  (f : frazil.profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : frazil.profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : frazil.profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : frazil.sealed.Guards) (i9 : Std.U8)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) («at» : Std.Usize)
  (d : Array Std.U8 64#usize) («from» : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : coordinator.Counts)
  (run : coordinator.run.Run) («end» : coordinator.run.End) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Counts ×
    coordinator.run.Run × coordinator.run.End) (coordinator.Counts ×
    coordinator.run.Run × coordinator.run.End))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, run, «end»))
  | some i10 =>
    let b2 ← coordinator.run.refused «end»
    if b2
    then
      let i11 ← c.tested + 1#u64
      let i12 ← «at» + story.TAG
      let i13 ← i10 - «from»
      let i14 ← each * i13
      let i15 ← i12 + i14
      let (end1, run1) ←
        coordinator.run.Run.position run
          {
            form := f,
            t := i,
            n := i1,
            f := i2,
            slots := i3,
            panels := a,
            digits := i4,
            row := r,
            last := i5,
            level := i6,
            late := b,
            seeds := s,
            cheaters := i7,
            signers := i8,
            firm := b1,
            guards := g,
            levers := i9
          } (d, i10) got i15
      ok (cont (iter1, { c with tested := i11 }, run1, end1))
    else ok (cont (iter1, c, run, «end»))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::open]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Coordinator.open_loop
  (iter : core.ops.range.Range Std.Usize) (f : frazil.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : frazil.profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : frazil.profile.Seeds)
  (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool) (g : frazil.sealed.Guards)
  (i9 : Std.U8) (c : coordinator.Counts) (run : coordinator.run.Run)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) («at» : Std.Usize)
  (d : Array Std.U8 64#usize) («from» : Std.Usize)
  («end» : coordinator.run.End) (each : Std.Usize) :
  Result (coordinator.Counts × coordinator.run.Run × coordinator.run.End)
  := do
  loop
    (fun (iter1, c1, run1, end1) => coordinator.run.Coordinator.open_loop.body
      f i i1 i2 i3 a i4 r i5 i6 b s i7 i8 b1 g i9 got «at» d «from» each iter1
      c1 run1 end1)
    (iter, c, run, «end»)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::Coordinator}::open]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Coordinator.open
  (self : coordinator.Coordinator) (run : coordinator.run.Run)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) («at» : Std.Usize) :
  Result (coordinator.run.End × coordinator.Coordinator × coordinator.run.Run)
  := do
  let d ← story.Story.d run.story
  let «from» ← coordinator.run.Run.opened run
  let i ← 2#usize * story.TAG
  let i1 ← frazil.view.body_bytes self.group.profile
  let each ← i + i1
  let run1 ← coordinator.run.Run.chains run self.group.profile.f got «at»
  if run1.missed != 0#u32
  then ok (coordinator.run.End.Missed, self, run1)
  else
    let i2 := alloc.vec.Vec.len run1.story.numbers
    let (c, run2, «end») ←
      coordinator.run.Coordinator.open_loop { start := «from», «end» := i2 }
        self.group.profile.form self.group.profile.t self.group.profile.n
        self.group.profile.f self.group.profile.slots self.group.profile.panels
        self.group.profile.digits self.group.profile.row
        self.group.profile.last self.group.profile.level
        self.group.profile.late self.group.profile.seeds
        self.group.profile.cheaters self.group.profile.signers
        self.group.profile.firm self.group.profile.guards
        self.group.profile.levers self.counts run1 got «at» d «from»
        coordinator.run.End.Refused each
    ok («end», { self with counts := c }, run2)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::last]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.last
  (self : coordinator.run.Run) : Result (Std.Usize × Std.Usize) := do
  let s := alloc.vec.Vec.deref self.story.steps
  let o ← core.slice.Slice.last s
  match o with
  | none => ok (0#usize, 0#usize)
  | some s1 => ok (s1.masked, s1.released)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::parts]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.parts
  (self : coordinator.run.Run) (p : frazil.profile.Profile) :
  Result coordinator.run.Parts
  := do
  let p1 ← coordinator.run.Run.last self
  let first ← alloc.vec.Vec.is_empty Global self.story.steps
  let (masks, bodies) := p1
  let i ← 32#usize * p.t
  let b : Bool ←
    if bodies > 0#usize
    then let i1 := alloc.vec.Vec.len self.story.numbers
         ok (bodies = i1)
    else ok false
  let i1 ← lift (UScalar.cast_fromBool .Usize b)
  let keys ← i * i1
  let i2 ← p.f + 1#usize
  let i3 ← lift (UScalar.cast_fromBool .Usize (bodies > 0#usize))
  let keepers ← i2 * i3
  let i4 ← 2#usize * story.TAG
  let i5 ← frazil.view.body_bytes p
  let each ← i4 + i5
  let i6 ← seed_engine.large.Six.BYTES * keepers
  let «at» ← keys + i6
  let i7 ← lift (UScalar.cast_fromBool .Usize (bodies > 0#usize))
  let i8 ← story.TAG * i7
  let i9 ← «at» + i8
  let i10 ← each * bodies
  let «end» ← i9 + i10
  if first
  then ok { first := true, keys, keepers, masks, «at», «end», len := 64#usize }
  else
    let i11 ← seed_engine.wire.bytes masks 49#usize
    let len ← «end» + i11
    ok { first := false, keys, keepers, masks, «at», «end», len }

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::take_masks]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Signer.take_masks_loop.body
  (terms : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.run.Signer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.run.Signer) coordinator.run.Signer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ← lift (UScalar.cast .Usize story.MASK)
    let (o1, index_mut_back) ← Array.index_mut_usize self.sent i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) terms
        k
    let s ← seed_engine.large.Six.embed i1
    let v ← alloc.vec.Vec.push o1.p s
    let a := index_mut_back { o1 with p := v }
    ok (cont (iter1, { self with sent := a }))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::take_masks]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Signer.take_masks_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.run.Signer)
  (terms : alloc.vec.Vec Std.U64) :
  Result coordinator.run.Signer
  := do
  loop
    (fun (iter1, self1) => coordinator.run.Signer.take_masks_loop.body terms
      iter1 self1)
    (iter, self)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::take_masks]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Signer.take_masks
  (self : coordinator.run.Signer) (x : Slice Std.U8) (count : Std.Usize) :
  Result (Bool × coordinator.run.Signer)
  := do
  let r ← seed_engine.large.take x count
  match r with
  | core.result.Result.Ok terms =>
    let i := alloc.vec.Vec.len terms
    let self1 ←
      coordinator.run.Signer.take_masks_loop { start := 0#usize, «end» := i }
        self terms
    ok (true, self1)
  | core.result.Result.Err _ => ok (false, self)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::take_keepers]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Signer.take_keepers_loop.body
  (x : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.run.Signer) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.run.Signer × Bool) (Bool × coordinator.run.Signer))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, self))
  | some g =>
    let i ← seed_engine.large.Six.BYTES * g
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x
        { start := i }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := seed_engine.large.Six.BYTES }
    let r ← seed_engine.large.Six.decode s1
    match r with
    | core.result.Result.Ok term =>
      let i1 ← lift (UScalar.cast .Usize story.KEEPERS)
      let (o1, index_mut_back) ← Array.index_mut_usize self.sent i1
      let v ← alloc.vec.Vec.push o1.p term
      let a := index_mut_back { o1 with p := v }
      ok (cont (iter1, { self with sent := a }, good))
    | core.result.Result.Err _ => ok (cont (iter1, self, false))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::take_keepers]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Signer.take_keepers_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.run.Signer)
  (x : Slice Std.U8) (good : Bool) :
  Result (Bool × coordinator.run.Signer)
  := do
  loop
    (fun (iter1, self1, good1) => coordinator.run.Signer.take_keepers_loop.body
      x iter1 self1 good1)
    (iter, self, good)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::take_keepers]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[reducible]
def _root_.frazil_robust.coordinator.run.Signer.take_keepers
  (self : coordinator.run.Signer) (x : Slice Std.U8) (count : Std.Usize) :
  Result (Bool × coordinator.run.Signer)
  := do
  coordinator.run.Signer.take_keepers_loop { start := 0#usize, «end» := count }
    self x true

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::take]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Signer.take
  (self : coordinator.run.Signer) (x : Slice Std.U8)
  (parts : coordinator.run.Parts) :
  Result (Bool × coordinator.run.Signer)
  := do
  let i := Slice.len x
  if i != parts.len
  then ok (false, self)
  else
    if parts.first
    then
      let v ← audit.elements x
      let i1 ← lift (UScalar.cast .Usize story.COIN)
      massert (i1 < 5#usize)
      let (o, index_mut_back) ← Array.index_mut_usize self.sent i1
      let a := index_mut_back o
      let (o1, index_mut_back1) ← Array.index_mut_usize a i1
      let a1 := index_mut_back1 { o1 with k := v }
      ok (true, { self with sent := a1 })
    else
      let i1 ← lift (UScalar.cast .Usize story.KEYS)
      let (o, index_mut_back) ← Array.index_mut_usize self.sent i1
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) x
          { «end» := parts.keys }
      let v ← audit.elements s
      let s1 := alloc.vec.Vec.deref v
      let v1 ←
        alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone
          o.k s1
      let a := index_mut_back { o with k := v1 }
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x
          { start := parts.keys }
      let (keepers, self1) ←
        coordinator.run.Signer.take_keepers { self with sent := a } s2
          parts.keepers
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x
          { start := parts.end }
      let (b, self2) ← coordinator.run.Signer.take_masks self1 s3 parts.masks
      ok (b && keepers, self2)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Signer}::hear]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Signer.hear
  (self : coordinator.run.Signer) (answer : Option (alloc.vec.Vec Std.U8))
  (parts : coordinator.run.Parts) :
  Result (Bool × coordinator.run.Signer)
  := do
  match answer with
  | none => ok (false, self)
  | some x =>
    let s := alloc.vec.Vec.deref x
    coordinator.run.Signer.take self s parts

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::read]: loop body 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.run.Run.read_loop.body
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (all : alloc.vec.Vec Std.Usize) (parts : coordinator.run.Parts)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.run.Signer) (blame : coordinator.Blame) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.run.Signer) × coordinator.Blame) ((alloc.vec.Vec
    coordinator.run.Signer) × coordinator.Blame))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, blame))
  | some i =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.run.Signer) v i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) got i1
    let (b, s1) ← coordinator.run.Signer.hear s o1 parts
    if b
    then let v1 := index_mut_back s1
         ok (cont (iter1, v1, blame))
    else
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all i
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (alloc.vec.Vec Std.U8))) got i3
      let b1 := core.option.Option.is_some o2
      let blame1 ← coordinator.Blame.fault blame i2 b1
      let v1 := index_mut_back s1
      ok (cont (iter1, v1, blame1))

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::read]: loop 0:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.run.Run.read_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.run.Signer)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (all : alloc.vec.Vec Std.Usize) (parts : coordinator.run.Parts)
  (blame : coordinator.Blame) :
  Result ((alloc.vec.Vec coordinator.run.Signer) × coordinator.Blame)
  := do
  loop
    (fun (iter1, v1, blame1) => coordinator.run.Run.read_loop.body got all
      parts iter1 v1 blame1)
    (iter, v, blame)

/-- [frazil_robust::coordinator::run::{frazil_robust::coordinator::run::Run}::read]:
    Source: 'frazil-robust/src/coordinator/run.rs' -/
def _root_.frazil_robust.coordinator.run.Run.read
  (self : coordinator.run.Run) (p : frazil.profile.Profile)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result Std.Usize coordinator.Blame) ×
    coordinator.run.Run)
  := do
  let all ← seed_engine.program.members self.story.signers
  let parts ← coordinator.run.Run.parts self p
  let blame ← coordinator.Blame.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len all
  let (v, blame1) ←
    coordinator.run.Run.read_loop { start := 0#usize, «end» := i } self.signers
      got all parts blame
  let i1 ← coordinator.Blame.any blame1
  if i1 = 0#u32
  then ok (core.result.Result.Ok parts.at, { self with signers := v })
  else ok (core.result.Result.Err blame1, { self with signers := v })

end frazil_robust
