-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.Channel
import Rust.MoulinMajority.Funs.Committee
import Rust.MoulinMajority.Funs.Coordinator
import Rust.MoulinMajority.Funs.CoreSrcSliceCmp
import Rust.MoulinMajority.Funs.Group
import Rust.MoulinMajority.Funs.Prepare
import Rust.MoulinMajority.Funs.Rounding
import Rust.MoulinMajority.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::seed_bytes]:
    Source: 'moulin/majority/src/identify.rs' -/
def _root_.moulin_majority.identify.Preparing.seed_bytes
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) (i : Std.Usize) :
  Result Std.Usize
  := do
  let v ← group.Group.rounders self.task.group
  let s := alloc.vec.Vec.deref v
  let b ← group.has s i
  if b
  then let i1 ← rounding.candidates self.task
       committee.KEY * i1
  else ok 0#usize

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::seeds_hold]: loop body 0:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.identify.Preparing.seeds_hold_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (seeds : Slice Std.U8) (number : Array Std.U8 2#usize)
  (iter : core.ops.range.Range Std.Usize) (bound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bound)
  | some c =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v1 i
    let i1 ← channel.COMMITMENT * c
    let i2 ← c + 1#usize
    let i3 ← channel.COMMITMENT * i2
    let due ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v2 { start := i1, «end» := i3 }
    if bound
    then
      let i4 ← committee.KEY * c
      let i5 ← c + 1#usize
      let i6 ← committee.KEY * i5
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) seeds
          { start := i4, «end» := i6 }
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v i
      let s1 := alloc.vec.Vec.deref v3
      let a ← rounding.seed_commitment s s1 number c
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      let bound1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 due
      ok (cont (iter1, bound1))
    else ok (cont (iter1, false))

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::seeds_hold]: loop 0:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority.identify.Preparing.seeds_hold_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (seeds : Slice Std.U8) (number : Array Std.U8 2#usize) (bound : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, bound1) => identify.Preparing.seeds_hold_loop.body v v1 i
      seeds number iter1 bound1)
    (iter, bound)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::seeds_hold]:
    Source: 'moulin/majority/src/identify.rs' -/
def _root_.moulin_majority.identify.Preparing.seeds_hold
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) (i : Std.Usize) (seeds : Slice Std.U8) :
  Result Bool
  := do
  let number ← group.Group.number self.task.group i
  let i1 := Slice.len seeds
  let i2 ← i1 / committee.KEY
  identify.Preparing.seeds_hold_loop { start := 0#usize, «end» := i2 }
    self.nonces self.seeds i seeds number true

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::bound]:
    Source: 'moulin/majority/src/identify.rs' -/
def _root_.moulin_majority.identify.Preparing.bound
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) (i : Std.Usize) (shown : Slice Std.U8) :
  Result Bool
  := do
  let i1 ← identify.Preparing.seed_bytes prepareProgramInst self i
  let (seeds, keys) ← core.slice.Slice.split_at shown i1
  let c ← coordinator.Preparing.channel prepareProgramInst self
  let v ← channel.key_commitments self.task.group c.session i keys
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.commitments i
  let b ← alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v v1
  if b
  then identify.Preparing.seeds_hold prepareProgramInst self i seeds
  else ok false

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::key]:
    Source: 'moulin/majority/src/identify.rs' -/
def _root_.moulin_majority.identify.Preparing.key
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) (shown : Slice Std.U8) (i : Std.Usize)
  (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i1 ← identify.Preparing.seed_bytes prepareProgramInst self i
  let v ← group.Group.partners self.task.group i
  let s := alloc.vec.Vec.deref v
  let i2 ← group.position s j
  let i3 ← committee.KEY * i2
  let «at» ← i1 + i3
  let i4 ← «at» + committee.KEY
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) shown { start := «at», «end» := i4 }

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::repeats]:
    Source: 'moulin/majority/src/identify.rs' -/
def _root_.moulin_majority.identify.Preparing.repeats
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) (party : prepare.Prepare P) (i : Std.Usize)
  (n : Std.Usize) :
  Result (Bool × (prepare.Prepare P))
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Reply)
      self.replies n
  let v ← wire.Reply.to r i
  let s := alloc.vec.Vec.deref v
  let (r1, party1) ← prepare.Prepare.round prepareProgramInst party s
  match r1 with
  | core.result.Result.Ok s1 =>
    match s1 with
    | Step.Send message =>
      let e ← prepare.Prepare.impl.early prepareProgramInst party1
      let fields ← channel.Channel.impl.fields e.ch
      let s2 := alloc.vec.Vec.deref message
      let o ← wire.Cut.message fields i s2
      match o with
      | none => ok (false, party1)
      | some cut =>
        let i1 := Slice.len fields
        let a ← coordinator.digest cut i1
        let i2 ← n + 1#usize
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (Array Std.U8 64#usize))) self.digests i2
        let a1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) v1 i
        let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
        ok (b, party1)
    | Step.Done _ _ => ok (false, party1)
  | core.result.Result.Err _ => ok (false, party1)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::replay]: loop body 1:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.identify.Preparing.replay_loop0_loop0.body
  {P : Type} (prepareProgramInst : prepare.Program P) (t : committee.Task)
  (s : committee.Shared) (p : prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec wire.Reply) (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v6 : alloc.vec.Vec Std.U8) (b : Bool)
  (first : Std.Usize) (i : Std.Usize) (party : prepare.Prepare P)
  (n : Std.Usize) :
  Result (ControlFlow ((prepare.Prepare P) × Std.Usize) Std.Usize)
  := do
  let i1 := alloc.vec.Vec.len v4
  if n < i1
  then
    if n <= first
    then
      let (b1, party1) ←
        identify.Preparing.repeats prepareProgramInst
          {
            task := t,
            on := s,
            follower := p,
            strings := a,
            nonces := v,
            seeds := v1,
            commitments := v2,
            digests := v3,
            replies := v4,
            rounded := v5,
            desk := d,
            due := v6,
            ended := b
          } party i n
      if b1
      then let n1 ← n + 1#usize
           ok (cont (party1, n1))
      else ok (done n)
    else ok (done n)
  else ok (done n)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::replay]: loop 1:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority.identify.Preparing.replay_loop0_loop0
  {P : Type} (prepareProgramInst : prepare.Program P) (t : committee.Task)
  (s : committee.Shared) (p : prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec wire.Reply) (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v6 : alloc.vec.Vec Std.U8) (b : Bool)
  (first : Std.Usize) (party : prepare.Prepare P) (i : Std.Usize)
  (n : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (party1, n1) => identify.Preparing.replay_loop0_loop0.body
      prepareProgramInst t s p a v v1 v2 v3 v4 v5 d v6 b first i party1 n1)
    (party, n)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::replay]: loop body 0:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.identify.Preparing.replay_loop0.body
  {P : Type} (prepareProgramInst : prepare.Program P) (t : committee.Task)
  (s : committee.Shared) (p : prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec wire.Reply) (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v6 : alloc.vec.Vec Std.U8) (b : Bool)
  (parties : alloc.vec.Vec (prepare.Prepare P)) (named : alloc.vec.Vec Std.U8)
  (first : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (prepare.Prepare P)) × (alloc.vec.Vec
    Std.U8) × Std.Usize) (alloc.vec.Vec Std.U8))
  := do
  let (o, parties1) ← alloc.vec.Vec.pop Global parties
  match o with
  | none => ok (done named)
  | some party =>
    let i := alloc.vec.Vec.len parties1
    let n ←
      identify.Preparing.replay_loop0_loop0 prepareProgramInst t s p a v v1 v2
        v3 v4 v5 d v6 b first party i 0#usize
    let (named1, first1) ←
      if n < first
      then ok (alloc.vec.Vec.new Std.U8, n)
      else ok (named, first)
    if n = first1
    then
      let i1 := alloc.vec.Vec.len v4
      if n < i1
      then
        let i2 ← group.Group.point t.group i
        let named2 ← alloc.vec.Vec.push named1 i2
        ok (cont (parties1, named2, first1))
      else ok (cont (parties1, named1, first1))
    else ok (cont (parties1, named1, first1))

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::replay]: loop 0:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority.identify.Preparing.replay_loop0
  {P : Type} (prepareProgramInst : prepare.Program P)
  (parties : alloc.vec.Vec (prepare.Prepare P)) (t : committee.Task)
  (s : committee.Shared) (p : prepare.Prepare P)
  (a : Array (Array Std.U8 64#usize) 2#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v4 : alloc.vec.Vec wire.Reply) (v5 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v6 : alloc.vec.Vec Std.U8) (b : Bool)
  (named : alloc.vec.Vec Std.U8) (first : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (parties1, named1, first1) => identify.Preparing.replay_loop0.body
      prepareProgramInst t s p a v v1 v2 v3 v4 v5 d v6 b parties1 named1
      first1)
    (parties, named, first)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::replay]:
    Source: 'moulin/majority/src/identify.rs' -/
def _root_.moulin_majority.identify.Preparing.replay
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P)
  (parties : alloc.vec.Vec (prepare.Prepare P)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let first := alloc.vec.Vec.len self.replies
  let named ←
    identify.Preparing.replay_loop0 prepareProgramInst parties self.task
      self.on self.follower self.strings self.nonces self.seeds
      self.commitments self.digests self.replies self.rounded self.desk
      self.due self.ended (alloc.vec.Vec.new Std.U8) first
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut named)
  let s1 ← lift (core.slice.Slice.reverse s)
  ok (deref_mut_back s1)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::failed_early]:
    Source: 'moulin/majority/src/identify.rs' -/
def _root_.moulin_majority.identify.Preparing.failed_early
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.digests
  let i1 := alloc.vec.Vec.len self.replies
  let i2 ← i1 + 1#usize
  ok (i = i2)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::identify]: loop body 0:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.identify.Preparing.identify_loop0.body
  {P : Type} (prepareProgramInst : prepare.Program P) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (disclosures : Slice (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (found : select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × select.Findings) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × select.Findings))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (shown, found))
  | some i6 =>
    let (bytes, came) ← coordinator.heard disclosures i6
    if came
    then
      let i7 := alloc.vec.Vec.len bytes
      let i8 ←
        identify.Preparing.seed_bytes prepareProgramInst
          {
            task :=
              {
                group :=
                  {
                    kind := k,
                    old := v,
                    new := i,
                    f := i1,
                    new_f := i2,
                    k := i3,
                    holders := v1,
                    joining := v2
                  },
                attempts := i4,
                extra := a,
                audits := i5,
                params := p,
                sealed := b,
                parts := v3
              },
            on := s,
            follower := p1,
            strings := a1,
            nonces := v4,
            seeds := v5,
            commitments := v6,
            digests := v7,
            replies := v8,
            rounded := v9,
            desk := d,
            due := v10,
            ended := b1
          } i6
      let v11 ←
        group.Group.partners
          {
            kind := k,
            old := v,
            new := i,
            f := i1,
            new_f := i2,
            k := i3,
            holders := v1,
            joining := v2
          } i6
      let i9 := alloc.vec.Vec.len v11
      let i10 ← committee.KEY * i9
      let i11 ← i8 + i10
      if i7 = i11
      then
        let shown1 ← alloc.vec.Vec.push shown bytes
        ok (cont (iter1, shown1, found))
      else
        let s1 := alloc.vec.Vec.deref v
        let i12 ←
          group.Group.point
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            } i6
        let s2 := alloc.vec.Vec.deref bytes
        let b2 ← coordinator.blames s1 i12 s2
        if b2
        then ok (cont (iter1, shown, found))
        else
          let i13 ←
            group.Group.point
              {
                kind := k,
                old := v,
                new := i,
                f := i1,
                new_f := i2,
                k := i3,
                holders := v1,
                joining := v2
              } i6
          let v12 ← alloc.vec.Vec.push found.cheaters i13
          ok (cont (iter1, shown, { found with cheaters := v12 }))
    else
      let i7 ←
        group.Group.point
          {
            kind := k,
            old := v,
            new := i,
            f := i1,
            new_f := i2,
            k := i3,
            holders := v1,
            joining := v2
          } i6
      let v11 ← alloc.vec.Vec.push found.silent i7
      ok (cont (iter1, shown, { found with silent := v11 }))

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::identify]: loop 0:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority.identify.Preparing.identify_loop0
  {P : Type} (prepareProgramInst : prepare.Program P)
  (iter : core.ops.range.Range Std.Usize) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (disclosures : Slice (Option (alloc.vec.Vec Std.U8)))
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (found : select.Findings) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × select.Findings)
  := do
  loop
    (fun (iter1, shown1, found1) => identify.Preparing.identify_loop0.body
      prepareProgramInst k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s p1 a1 v4 v5 v6
      v7 v8 v9 d v10 b1 disclosures iter1 shown1 found1)
    (iter, shown, found)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::identify]: loop body 2:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.identify.Preparing.identify_loop1_loop0.body
  {P : Type} (prepareProgramInst : prepare.Program P) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i6 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × select.Findings)
    select.Findings)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let v11 ←
      group.Group.partners
        {
          kind := k,
          old := v,
          new := i,
          f := i1,
          new_f := i2,
          k := i3,
          holders := v1,
          joining := v2
        } i6
    let s1 := alloc.vec.Vec.deref v11
    let b2 ← group.has s1 j
    if b2
    then
      let v12 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) shown i6
      let s2 := alloc.vec.Vec.deref v12
      let s3 ←
        identify.Preparing.key prepareProgramInst
          {
            task :=
              {
                group :=
                  {
                    kind := k,
                    old := v,
                    new := i,
                    f := i1,
                    new_f := i2,
                    k := i3,
                    holders := v1,
                    joining := v2
                  },
                attempts := i4,
                extra := a,
                audits := i5,
                params := p,
                sealed := b,
                parts := v3
              },
            on := s,
            follower := p1,
            strings := a1,
            nonces := v4,
            seeds := v5,
            commitments := v6,
            digests := v7,
            replies := v8,
            rounded := v9,
            desk := d,
            due := v10,
            ended := b1
          } s2 i6 j
      let v13 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) shown j
      let s4 := alloc.vec.Vec.deref v13
      let s5 ←
        identify.Preparing.key prepareProgramInst
          {
            task :=
              {
                group :=
                  {
                    kind := k,
                    old := v,
                    new := i,
                    f := i1,
                    new_f := i2,
                    k := i3,
                    holders := v1,
                    joining := v2
                  },
                attempts := i4,
                extra := a,
                audits := i5,
                params := p,
                sealed := b,
                parts := v3
              },
            on := s,
            follower := p1,
            strings := a1,
            nonces := v4,
            seeds := v5,
            commitments := v6,
            digests := v7,
            replies := v8,
            rounded := v9,
            desk := d,
            due := v10,
            ended := b1
          } s4 j i6
      let b3 ←
        core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s3 s5
      if b3
      then
        let i7 ←
          group.Group.point
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            } i6
        let i8 ←
          group.Group.point
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            } j
        let v14 ← alloc.vec.Vec.push found.disputes (i7, i8)
        ok (cont (iter1, { found with disputes := v14 }))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::identify]: loop 2:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority.identify.Preparing.identify_loop1_loop0
  {P : Type} (prepareProgramInst : prepare.Program P)
  (iter : core.ops.range.Range Std.Usize) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (found : select.Findings)
  (i6 : Std.Usize) :
  Result select.Findings
  := do
  loop
    (fun (iter1, found1) => identify.Preparing.identify_loop1_loop0.body
      prepareProgramInst k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s p1 a1 v4 v5 v6
      v7 v8 v9 d v10 b1 shown i6 iter1 found1)
    (iter, found)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::identify]: loop body 1:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.identify.Preparing.identify_loop1.body
  {P : Type} (prepareProgramInst : prepare.Program P) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (found : select.Findings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × select.Findings)
    select.Findings)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some i6 =>
    let v11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) shown i6
    let s1 := alloc.vec.Vec.deref v11
    let b2 ←
      identify.Preparing.bound prepareProgramInst
        {
          task :=
            {
              group :=
                {
                  kind := k,
                  old := v,
                  new := i,
                  f := i1,
                  new_f := i2,
                  k := i3,
                  holders := v1,
                  joining := v2
                },
              attempts := i4,
              extra := a,
              audits := i5,
              params := p,
              sealed := b,
              parts := v3
            },
          on := s,
          follower := p1,
          strings := a1,
          nonces := v4,
          seeds := v5,
          commitments := v6,
          digests := v7,
          replies := v8,
          rounded := v9,
          desk := d,
          due := v10,
          ended := b1
        } i6 s1
    let found1 ←
      if b2
      then ok found
      else
        do
        let i7 ←
          group.Group.point
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            } i6
        let v12 ← alloc.vec.Vec.push found.cheaters i7
        ok { found with cheaters := v12 }
    let i7 ← i6 + 1#usize
    let i8 ←
      group.Group.size
        {
          kind := k,
          old := v,
          new := i,
          f := i1,
          new_f := i2,
          k := i3,
          holders := v1,
          joining := v2
        }
    let found2 ←
      identify.Preparing.identify_loop1_loop0 prepareProgramInst
        { start := i7, «end» := i8 } k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s p1
        a1 v4 v5 v6 v7 v8 v9 d v10 b1 shown found1 i6
    ok (cont (iter1, found2))

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::identify]: loop 1:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority.identify.Preparing.identify_loop1
  {P : Type} (prepareProgramInst : prepare.Program P)
  (iter : core.ops.range.Range Std.Usize) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (found : select.Findings) :
  Result select.Findings
  := do
  loop
    (fun (iter1, found1) => identify.Preparing.identify_loop1.body
      prepareProgramInst k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s p1 a1 v4 v5 v6
      v7 v8 v9 d v10 b1 shown iter1 found1)
    (iter, found)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::identify]: loop body 3:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.identify.Preparing.identify_loop2.body
  {P : Type} (prepareProgramInst : prepare.Program P) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (parties : alloc.vec.Vec (prepare.Prepare P)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (prepare.Prepare P))) (committee.Shared × (alloc.vec.Vec (prepare.Prepare
    P))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, parties))
  | some i6 =>
    let v11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) shown i6
    let s1 := alloc.vec.Vec.deref v11
    let i7 ←
      identify.Preparing.seed_bytes prepareProgramInst
        {
          task :=
            {
              group :=
                {
                  kind := k,
                  old := v,
                  new := i,
                  f := i1,
                  new_f := i2,
                  k := i3,
                  holders := v1,
                  joining := v2
                },
              attempts := i4,
              extra := a,
              audits := i5,
              params := p,
              sealed := b,
              parts := v3
            },
          on := s,
          follower := p1,
          strings := a1,
          nonces := v4,
          seeds := v5,
          commitments := v6,
          digests := v7,
          replies := v8,
          rounded := v9,
          desk := d,
          due := v10,
          ended := b1
        } i6
    let (seeds, keys) ← core.slice.Slice.split_at s1 i7
    let v12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v4 i6
    let s2 := alloc.vec.Vec.deref v12
    let p2 ←
      prepare.Prepare.replay prepareProgramInst
        {
          group :=
            {
              kind := k,
              old := v,
              new := i,
              f := i1,
              new_f := i2,
              k := i3,
              holders := v1,
              joining := v2
            },
          attempts := i4,
          extra := a,
          audits := i5,
          params := p,
          sealed := b,
          parts := v3
        } s.key i6 s2 seeds keys
    let parties1 ← alloc.vec.Vec.push parties p2
    ok (cont (iter1, parties1))

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::identify]: loop 3:
    Source: 'moulin/majority/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority.identify.Preparing.identify_loop2
  {P : Type} (prepareProgramInst : prepare.Program P)
  (iter : core.ops.range.Range Std.Usize) (k : group.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.U8)
  (i4 : Std.Usize) (a : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (p : moulin_core.params.Params) (b : Bool)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : committee.Shared)
  (p1 : prepare.Prepare P) (a1 : Array (Array Std.U8 64#usize) 2#usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)))
  (v8 : alloc.vec.Vec wire.Reply) (v9 : alloc.vec.Vec moulin_core.field.Fq)
  (d : packed.desk.Desk) (v10 : alloc.vec.Vec Std.U8) (b1 : Bool)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (parties : alloc.vec.Vec (prepare.Prepare P)) :
  Result (committee.Shared × (alloc.vec.Vec (prepare.Prepare P)))
  := do
  loop
    (fun (iter1, parties1) => identify.Preparing.identify_loop2.body
      prepareProgramInst k v i i1 i2 i3 v1 v2 i4 a i5 p b v3 s p1 a1 v4 v5 v6
      v7 v8 v9 d v10 b1 shown iter1 parties1)
    (iter, parties)

/-- [moulin_majority::identify::{moulin_majority::coordinator::Preparing<P>}::identify]:
    Source: 'moulin/majority/src/identify.rs' -/
def _root_.moulin_majority.identify.Preparing.identify
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P)
  (disclosures : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result select.Findings
  := do
  let s := alloc.vec.Vec.deref self.task.group.old
  let found ← coordinator.complaints self.task.group s disclosures
  let i ← group.Group.size self.task.group
  let (shown, found1) ←
    identify.Preparing.identify_loop0 prepareProgramInst
      { start := 0#usize, «end» := i } self.task.group.kind self.task.group.old
      self.task.group.new self.task.group.f self.task.group.new_f
      self.task.group.k self.task.group.holders self.task.group.joining
      self.task.attempts self.task.extra self.task.audits self.task.params
      self.task.sealed self.task.parts self.on self.follower self.strings
      self.nonces self.seeds self.commitments self.digests self.replies
      self.rounded self.desk self.due self.ended disclosures (alloc.vec.Vec.new
      (alloc.vec.Vec Std.U8)) found
  let i1 := alloc.vec.Vec.len shown
  let i2 ← group.Group.size self.task.group
  if i1 < i2
  then ok found1
  else
    let i3 := alloc.vec.Vec.len self.commitments
    let i4 ← group.Group.size self.task.group
    if i3 < i4
    then ok found1
    else
      let b ← identify.Preparing.failed_early prepareProgramInst self
      if b
      then
        let i5 ← group.Group.size self.task.group
        let found2 ←
          identify.Preparing.identify_loop1 prepareProgramInst
            { start := 0#usize, «end» := i5 } self.task.group.kind
            self.task.group.old self.task.group.new self.task.group.f
            self.task.group.new_f self.task.group.k self.task.group.holders
            self.task.group.joining self.task.attempts self.task.extra
            self.task.audits self.task.params self.task.sealed self.task.parts
            self.on self.follower self.strings self.nonces self.seeds
            self.commitments self.digests self.replies self.rounded self.desk
            self.due self.ended shown found1
        let b1 ← alloc.vec.Vec.is_empty Global found2.cheaters
        if b1
        then
          let b2 ← alloc.vec.Vec.is_empty Global found2.disputes
          if b2
          then
            let i6 := alloc.vec.Vec.len shown
            let (s1, parties) ←
              identify.Preparing.identify_loop2 prepareProgramInst
                { start := 0#usize, «end» := i6 } self.task.group.kind
                self.task.group.old self.task.group.new self.task.group.f
                self.task.group.new_f self.task.group.k self.task.group.holders
                self.task.group.joining self.task.attempts self.task.extra
                self.task.audits self.task.params self.task.sealed
                self.task.parts self.on self.follower self.strings self.nonces
                self.seeds self.commitments self.digests self.replies
                self.rounded self.desk self.due self.ended shown
                (alloc.vec.Vec.new (prepare.Prepare P))
            let v ←
              identify.Preparing.replay prepareProgramInst
                { self with on := s1 } parties
            ok { found2 with cheaters := v }
          else ok found2
        else ok found2
      else ok found1

end moulin_majority
