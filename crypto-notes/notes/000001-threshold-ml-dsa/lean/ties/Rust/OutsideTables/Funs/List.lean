-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.Forms
import Rust.OutsideTables.Funs.Hand
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.Rule
import Rust.OutsideTables.Funs.Streams
import Rust.OutsideTables.Funs.View
import Rust.OutsideTables.Funs.ZeroizeSrcLib
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::list::{impl core::clone::Clone for outside_tables::list::Step}::clone]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.Step.Insts.CoreCloneClone.clone
  (self : list.Step) : Result list.Step := do
  ok self

/-- Trait implementation: [outside_tables::list::{impl core::clone::Clone for outside_tables::list::Step}]
    Source: 'outside-tables/src/list.rs' -/
@[reducible]
def _root_.outside_tables.list.Step.Insts.CoreCloneClone : core.clone.Clone list.Step := {
  clone := list.Step.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [outside_tables::list::{impl core::marker::Copy for outside_tables::list::Step}]
    Source: 'outside-tables/src/list.rs' -/
@[reducible]
def _root_.outside_tables.list.Step.Insts.CoreMarkerCopy : core.marker.Copy list.Step := {
  cloneInst := list.Step.Insts.CoreCloneClone
}

/-- Trait implementation: [outside_tables::list::{impl core::marker::StructuralPartialEq for outside_tables::list::Step}]
    Source: 'outside-tables/src/list.rs' -/
@[reducible]
def _root_.outside_tables.list.Step.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq list.Step := {
}

/-- [outside_tables::list::{impl core::cmp::PartialEq<outside_tables::list::Step> for outside_tables::list::Step}::eq]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.Step.Insts.CoreCmpPartialEqStep.eq
  (self : list.Step) (other : list.Step) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [outside_tables::list::{impl core::cmp::PartialEq<outside_tables::list::Step> for outside_tables::list::Step}]
    Source: 'outside-tables/src/list.rs' -/
@[reducible]
impl_def list.Step.Insts.CoreCmpPartialEqStep : core.cmp.PartialEq list.Step
  list.Step := {
  eq := list.Step.Insts.CoreCmpPartialEqStep.eq
  ne := core.cmp.PartialEq.ne.trait_default
    list.Step.Insts.CoreCmpPartialEqStep
}

/-- [outside_tables::list::{impl core::cmp::Eq for outside_tables::list::Step}::assert_fields_are_eq]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.Step.Insts.CoreCmpEq.assert_fields_are_eq
  (self : list.Step) : Result Unit := do
  ok ()

/-- Trait implementation: [outside_tables::list::{impl core::cmp::Eq for outside_tables::list::Step}]
    Source: 'outside-tables/src/list.rs' -/
@[reducible]
def _root_.outside_tables.list.Step.Insts.CoreCmpEq : core.cmp.Eq list.Step := {
  partialEqInst := list.Step.Insts.CoreCmpPartialEqStep
  assert_fields_are_eq := list.Step.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [outside_tables::list::{outside_tables::list::Position}::new]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.Position.new
  (names : Array view.Name 2#usize) (turns : Array Std.Usize 2#usize)
  (attempt : list.Attempt) :
  Result list.Position
  := do
  let b ← forms.Both.Insts.CoreDefaultDefault.default
  let b1 ← forms.Both.Insts.CoreDefaultDefault.default
  let a := Array.repeat 64#usize 0#u8
  ok
    {
      names,
      turns,
      attempt,
      step := list.Step.Listed,
      shown := none,
      pick := none,
      view := a,
      kit := (Array.make 2#usize [ b, b1 ])
    }

/-- [outside_tables::list::{outside_tables::list::Lasting}::holds]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.Lasting.holds
  (self : list.Lasting) (rule1 : Std.U64) : Result Bool := do
  rule.holds self.without rule1

/-- [outside_tables::list::{outside_tables::list::Lasting}::kept]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.Lasting.kept
  (self : list.Lasting) («name» : view.Name) (k : Std.Usize) (a : Std.Usize)
  (x : forms.Both) :
  Result forms.Both
  := do
  let i ← 6#usize * k
  let i1 ← 6#usize * k
  let i2 ← i1 + 6#usize
  let (long, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) x.p { start := i, «end» := i2 }
  let i3 ← 2#usize * k
  let i4 ← 2#usize * k
  let i5 ← i4 + 2#usize
  let (short, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      seed_engine.k.K) x.k { start := i3, «end» := i5 }
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) v a
  let (long1, short1) ←
    streams.tokens a1 «name» (a, self.me) self.without long short
  let i6 ← rule.WRAPS
  let b ← list.Lasting.holds self i6
  if b
  then
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.layer
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v1 a
    let s ←
      streams.stream a2 (streams.Label.Hand «name») streams.WRAP a self.me
    let v2 := index_mut_back1 short1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
    let (_, s2) ← streams.mix_k s s1
    let v3 := index_mut_back long1
    let v4 := deref_mut_back s2
    ok { p := v3, k := v4 }
  else
    let v1 := index_mut_back long1
    let v2 := index_mut_back1 short1
    ok { p := v1, k := v2 }

/-- [outside_tables::list::{outside_tables::list::Lasting}::responds]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.Lasting.responds
  (self : list.Lasting) (step : list.Step) : Result Bool := do
  let b ← list.Step.Insts.CoreCmpPartialEqStep.eq step list.Step.Answered
  if b
  then ok true
  else
    let b1 ← list.Step.Insts.CoreCmpPartialEqStep.eq step list.Step.Opened
    if b1
    then
      let i ← rule.RESPOND_AFTER
      let b2 ← list.Lasting.holds self i
      ok (¬ b2)
    else ok false

/-- [outside_tables::list::{outside_tables::list::Lasting}::kit]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.Lasting.kit
  (self : list.Lasting) (kit : view.Name) (turn : Std.Usize) (side : Std.Usize)
  :
  Result forms.Both
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice (Array
      Std.U8 32#usize)) v ()
  let i ← profile.Profile.slots self.record.profile
  let i1 ← kit.index / i
  let i2 ← profile.Profile.slots self.record.profile
  let slot ← kit.index % i2
  if side = 0#usize
  then
    let i3 ← profile.Profile.slots self.record.profile
    let i4 ← kit.index / i3
    let senders ← profile.Profile.senders self.record.profile turn i4
    let s1 := alloc.vec.Vec.deref senders
    let a ← profile.Profile.wires self.record.profile
    hand.shares self.record.profile (s, self.me) (streams.Label.Hand
      { kit with index := i1 }, streams.WIRES) s1 slot a
  else
    let v1 ←
      profile.Profile.arc self.record.profile 0#usize self.record.profile.m
    let s1 := alloc.vec.Vec.deref v1
    let a ← profile.Profile.products self.record.profile
    hand.shares self.record.profile (s, self.me) (streams.Label.Hand
      { kit with index := i1 }, streams.PRODUCTS) s1 slot a

/-- [outside_tables::list::{outside_tables::list::List}::pad]: loop body 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop_body]
def _root_.outside_tables.list.List.pad_loop.body
  (v : alloc.vec.Vec Std.Usize) (s : list.Lasting) (step : Std.U8)
  (i : Std.Usize) (d : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (x : forms.Both)
  (long : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both × (Slice
    Std.U32)) (forms.Both × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, long))
  | some k =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    if l != s.me
    then
      let (low, ends) ←
        if s.me < i1
        then
          do
          let i2 ← lift (UScalar.cast .U8 s.me)
          let i3 ← lift (UScalar.cast .U8 l)
          ok (true, (Array.make 2#usize [ i2, i3 ] : Array Std.U8 2#usize))
        else
          do
          let i2 ← lift (UScalar.cast .U8 l)
          let i3 ← lift (UScalar.cast .U8 s.me)
          ok (false, (Array.make 2#usize [ i2, i3 ] : Array Std.U8 2#usize))
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          s.layer
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 l
      let s1 ← lift (Array.to_slice d)
      let i2 ← lift (UScalar.cast .U8 i)
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ step, i2 ]))
      let s3 ← lift (Array.to_slice ends)
      let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
      let pad ← seed_engine.hash.prf a (Rust.toStr "frazil-outside/pad") s4
      let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x.p)
      let (pad1, s6) ← streams.mix_p pad s5 low
      let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut x.k)
      let (pad2, s8) ← streams.mix_k pad1 s7
      let (_, long1) ← streams.mix_q pad2 long low
      let v2 := deref_mut_back1 s8
      let v3 := deref_mut_back s6
      ok (cont (iter1, { p := v3, k := v2 }, long1))
    else ok (cont (iter1, x, long))

/-- [outside_tables::list::{outside_tables::list::List}::pad]: loop 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop]
def _root_.outside_tables.list.List.pad_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (s : list.Lasting) (step : Std.U8) (i : Std.Usize) (x : forms.Both)
  (long : Slice Std.U32) (d : Array Std.U8 64#usize) :
  Result (forms.Both × (Slice Std.U32))
  := do
  loop
    (fun (iter1, x1, long1) => list.List.pad_loop.body v s step i d iter1 x1
      long1)
    (iter, x, long)

/-- [outside_tables::list::{outside_tables::list::List}::pad]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.pad
  (self : list.List) (s : list.Lasting)
  (t : ((Array Std.U8 64#usize) × Std.U8 × Std.Usize)) (x : forms.Both)
  (long : Slice Std.U32) :
  Result (forms.Both × (Slice Std.U32))
  := do
  let (d, step, i) := t
  let i1 ← rule.DIGEST
  let b ← list.Lasting.holds s i1
  let d1 ← if b
           then ok d
           else ok (Array.repeat 64#usize 0#u8)
  let i2 := alloc.vec.Vec.len self.signers
  list.List.pad_loop { start := 0#usize, «end» := i2 } self.signers s step i x
    long d1

/-- [outside_tables::list::{outside_tables::list::List}::start]: loop body 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop_body]
def _root_.outside_tables.list.List.start_loop.body
  (self : list.List)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (keepers : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i1 =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers i1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers i1
    let part ←
      streams.stream a (streams.Label.Hand self.coin) streams.SEED i3 i
    let i4 ← i1 + 1#usize
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.k.K) x.k { start := i1, «end» := i4 }
    let (_, s1) ← streams.mix_k part s
    let v1 := index_mut_back s1
    ok (cont (iter1, { x with k := v1 }))

/-- [outside_tables::list::{outside_tables::list::List}::start]: loop 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop]
def _root_.outside_tables.list.List.start_loop
  (self : list.List) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (keepers : alloc.vec.Vec Std.Usize) (x : forms.Both) :
  Result forms.Both
  := do
  loop
    (fun (iter1, x1) => list.List.start_loop.body self z i keepers iter1 x1)
    (iter, x)

/-- [outside_tables::list::{outside_tables::list::List}::start]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.start
  (self : list.List) (s : list.Lasting) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let keepers ←
    profile.Profile.keepers_of s.record.profile self.turn self.coin.index
  let i := alloc.vec.Vec.len keepers
  let x ← forms.Both.zeros (Array.make 2#usize [ 0#usize, i ])
  let i1 := alloc.vec.Vec.len keepers
  let x1 ←
    list.List.start_loop self { start := 0#usize, «end» := i1 } s.layer 
      s.me keepers x
  let (s1, _) ← lift (Array.to_slice_mut (Std.Array.empty Std.U32))
  let (x2, _) ← list.List.pad self s (self.first, view.LIST, 0#usize) x1 s1
  hand.put x2 out

/-- [outside_tables::list::{outside_tables::list::List}::seeds]: loop body 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop_body]
def _root_.outside_tables.list.List.impl.seeds_loop.body
  (a : Array Std.U8 64#usize) (i : Std.U8) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (a1 : Array Std.U8 64#usize) (told : Slice Std.U8)
  (keepers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i2 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers i2
    let i4 ← 32#usize * i2
    let i5 ← i2 + 1#usize
    let i6 ← 32#usize * i5
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) told { start := i4, «end» := i6 }
    let want ← streams.commit a1 { rid := a, kind := i, index := i1 } i3 s
    let i7 ← 64#usize * i2
    let i8 ← i2 + 1#usize
    let i9 ← 64#usize * i8
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i7, «end» := i9 }
    let b ← Array.Insts.CoreCmpPartialEqSlice.eq core.cmp.PartialEqU8 want s1
    ok (cont (iter1, good && b))

/-- [outside_tables::list::{outside_tables::list::List}::seeds]: loop 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop]
def _root_.outside_tables.list.List.impl.seeds_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.U8) (i1 : Std.Usize) (v : alloc.vec.Vec Std.U8)
  (a1 : Array Std.U8 64#usize) (told : Slice Std.U8)
  (keepers : alloc.vec.Vec Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => list.List.impl.seeds_loop.body a i i1 v a1 told
      keepers iter1 good1)
    (iter, good)

/-- [outside_tables::list::{outside_tables::list::List}::seeds]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.impl.seeds
  (self : list.List) (s : list.Lasting) (told : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List)
  := do
  let keepers ←
    profile.Profile.keepers_of s.record.profile self.turn self.coin.index
  let b := core.option.Option.is_some self.seeds
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let i := alloc.vec.Vec.len keepers
    let good ←
      list.List.impl.seeds_loop { start := 0#usize, «end» := i } self.coin.rid
        self.coin.kind self.coin.index self.commitments s.record.kid told
        keepers true
    let b1 ← list.Lasting.holds s rule.COIN_TEST
    let (o, good1) ←
      if good || (¬ b1)
      then do
           let v ← view.coin s.record self.coin told
           ok (some v, true)
      else
        do
        let i1 ← rule.PASSED
        let b2 ← list.Lasting.holds s i1
        let o1 ←
          if b2
          then ok self.seeds
          else do
               let v ← view.coin s.record self.coin told
               ok (some v)
        ok (o1, false)
    if good1
    then ok (core.result.Result.Ok (), { self with seeds := o })
    else
      ok (core.result.Result.Err seed_engine.Abort.Test,
        { self with seeds := o })

/-- [outside_tables::list::{outside_tables::list::List}::masks]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.masks (self : list.List) (i : Std.Usize) : Result Bool := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
      self.positions i
  let b ← list.Step.Insts.CoreCmpPartialEqStep.eq p.step list.Step.Listed
  if b
  then
    if i = 0#usize
    then ok true
    else
      let i1 ← i - 1#usize
      let p1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          list.Position) self.positions i1
      core.cmp.PartialEq.ne.trait_default list.Step.Insts.CoreCmpPartialEqStep
        p1.step list.Step.Listed
  else ok false

/-- [outside_tables::list::{outside_tables::list::List}::mask]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.mask
  (self : list.List) (s : list.Lasting) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let «at» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
      self.positions i
  match self.seeds with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
  | some seeds =>
    let b ← list.List.masks self i
    if b
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          seeds ()
      let s2 := alloc.vec.Vec.deref «at».attempt.w
      let o ←
        frazil.view.picked (s.record.group, s.table) (self.mu, s1, self.first)
          i s2
      match o with
      | none => ok (core.result.Result.Err seed_engine.Abort.Test, self, out)
      | some picked =>
        let n ← Array.index_usize «at».names 1#usize
        let i1 ← Array.index_usize «at».turns 1#usize
        let wires ← list.Lasting.kit s n i1 0#usize
        let i2 ← Array.index_usize «at».turns 0#usize
        let n1 ← Array.index_usize «at».names 0#usize
        let senders ← profile.Profile.senders s.record.profile i2 n1.index
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) s.layer
        let s3 := alloc.vec.Vec.deref v
        let n2 ← Array.index_usize «at».names 0#usize
        let s4 := alloc.vec.Vec.deref senders
        let u ← hand.round s.record.profile (s3, s.me) n2 s4 1#usize
        let x ← forms.Both.zeros (Array.make 2#usize [ 1#usize, 0#usize ])
        let d ← view.masked self.first i picked.pick
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) u
        let s5 := alloc.vec.Vec.deref v1
        let i3 ← forms.mask picked.pick s5 self.key wires
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.U64) x.p 0#usize
        let v2 := index_mut_back i3
        let (s6, _) ← lift (Array.to_slice_mut (Std.Array.empty Std.U32))
        let (x1, _) ←
          list.List.pad self s (d, view.MASK, i) { x with p := v2 } s6
        let (at1, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            list.Position) self.positions i
        massert (0#usize < 2#usize)
        let (b1, index_mut_back2) ← Array.index_mut_usize at1.kit 0#usize
        let a := index_mut_back2 b1
        let a1 ← Array.update a 0#usize wires
        let out1 ← hand.put x1 out
        let v3 :=
          index_mut_back1
            {
              at1
                with
                step := list.Step.Masked,
                pick := (some picked.pick),
                view := d,
                kit := a1
            }
        ok (core.result.Result.Ok (), { self with positions := v3 }, out1)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self, out)

/-- [outside_tables::list::{outside_tables::list::List}::open]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.open
  (self : list.List) (s : list.Lasting) (i : Std.Usize) (told : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let r ← seed_engine.large.take told 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) val
        0#usize
    let («at», index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        list.Position) self.positions i
    match «at».pick with
    | none =>
      let v := index_mut_back «at»
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with positions := v }, out)
    | some pick =>
      match «at».step with
      | list.Step.Listed =>
        let v := index_mut_back «at»
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with positions := v }, out)
      | list.Step.Masked =>
        let n ← Array.index_usize «at».names 1#usize
        let i1 ← Array.index_usize «at».turns 1#usize
        let b ← list.Lasting.kit s n i1 1#usize
        massert (1#usize < 2#usize)
        let (b1, index_mut_back1) ← Array.index_mut_usize «at».kit 1#usize
        let a := index_mut_back1 b1
        let a1 ← Array.update a 1#usize b
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) s.layer
        let s1 := alloc.vec.Vec.deref v
        let n1 ← Array.index_usize «at».names 0#usize
        let v1 ←
          profile.Profile.arc s.record.profile 0#usize s.record.profile.m
        let s2 := alloc.vec.Vec.deref v1
        let u ← hand.round s.record.profile (s1, s.me) n1 s2 4#usize
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes)) u
        let s3 := alloc.vec.Vec.deref v2
        let x ← forms.open s.record.profile pick d s3 self.key a1
        let a2 ← view.told view.OPEN «at».view told
        let v3 :=
          index_mut_back
            { «at» with step := list.Step.Opened, view := a2, kit := a1 }
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            list.Position) v3 i
        let (s4, _) ← lift (Array.to_slice_mut (Std.Array.empty Std.U32))
        let (x1, _) ←
          list.List.pad { self with positions := v3 } s (p.view, view.OPEN, i)
            x s4
        let out1 ← hand.put x1 out
        ok (core.result.Result.Ok (), { self with positions := v3 }, out1)
      | list.Step.Opened =>
        let v := index_mut_back «at»
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with positions := v }, out)
      | list.Step.Answered =>
        let v := index_mut_back «at»
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with positions := v }, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self, out)

/-- [outside_tables::list::{outside_tables::list::List}::answers]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.answers
  (self : list.List) (s : list.Lasting) (i : Std.Usize) : Result Bool := do
  let (self1, after) ←
    if i = 0#usize
    then ok (self, true)
    else
      do
      let i1 ← i - 1#usize
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          list.Position) self.positions i1
      let b ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
          p.shown (some 0#u8)
      let b1 : Bool ←
        if b
        then ok true
        else do
             let i2 ← rule.ORDER
             let b2 ← list.Lasting.holds s i2
             ok (¬ b2)
      ok (self, b1)
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
      self1.positions i
  let b ← list.Step.Insts.CoreCmpPartialEqStep.eq p.step list.Step.Opened
  if b
  then ok after
  else ok false

/-- [outside_tables::list::{outside_tables::list::List}::answer]: loop body 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop_body]
def _root_.outside_tables.list.List.answer_loop.body
  (p : profile.Profile) (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (ot : moulin_core.pick.OffsetTable)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (i1 : Std.U64) (a3 : Array Std.U8 64#usize) (i2 : Std.U8)
  (i3 : Std.Usize) (keepers : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : forms.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × forms.Both)
    forms.Both)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some k =>
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers k
    let x1 ←
      list.Lasting.kept
        {
          record :=
            { profile := p, group := g, tie := a, kid := a1, «name» := a2 },
          table := ot,
          layer := z,
          me := i,
          without := i1
        } { rid := a3, kind := i2, index := i3 } k i4 x
    ok (cont (iter1, x1))

/-- [outside_tables::list::{outside_tables::list::List}::answer]: loop 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop]
def _root_.outside_tables.list.List.answer_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (ot : moulin_core.pick.OffsetTable)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (i1 : Std.U64) (a3 : Array Std.U8 64#usize) (i2 : Std.U8)
  (i3 : Std.Usize) (x : forms.Both) (keepers : alloc.vec.Vec Std.Usize) :
  Result forms.Both
  := do
  loop
    (fun (iter1, x1) => list.List.answer_loop.body p g a a1 a2 ot z i i1 a3 i2
      i3 keepers iter1 x1)
    (iter, x)

/-- [outside_tables::list::{outside_tables::list::List}::answer]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.answer
  (self : list.List) (s : list.Lasting) (i : Std.Usize) (told : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let r ← hand.take told (Array.make 2#usize [ 4#usize, 1#usize ])
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let «at» ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
        self.positions i
    let b ← list.List.answers self s i
    if b
    then
      let «name» ← Array.index_usize «at».names 0#usize
      let x ← forms.answer s.record.profile val «at».kit
      let i1 ← Array.index_usize «at».turns 0#usize
      let keepers ← profile.Profile.keepers_of s.record.profile i1 «name».index
      let i2 := alloc.vec.Vec.len keepers
      let x1 ←
        list.List.answer_loop { start := 0#usize, «end» := i2 }
          s.record.profile s.record.group s.record.tie s.record.kid
          s.record.name s.table s.layer s.me s.without «name».rid «name».kind
          «name».index x keepers
      let a ← view.told view.ANSWER «at».view told
      let (s1, _) ← lift (Array.to_slice_mut (Std.Array.empty Std.U32))
      let (x2, _) ← list.List.pad self s (a, view.ANSWER, i) x1 s1
      let (at1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          list.Position) self.positions i
      let b1 ← forms.Both.Insts.CoreDefaultDefault.default
      let b2 ← forms.Both.Insts.CoreDefaultDefault.default
      let out1 ← hand.put x2 out
      let v :=
        index_mut_back
          {
            at1
              with
              step := list.Step.Answered,
              kit := (Array.make 2#usize [ b1, b2 ])
          }
      ok (core.result.Result.Ok (), { self with positions := v }, out1)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self, out)

/-- [outside_tables::list::{outside_tables::list::List}::respond]: loop body 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop_body]
def _root_.outside_tables.list.List.respond_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (keepers : alloc.vec.Vec Std.Usize) (n : view.Name)
  (iter : core.ops.range.Range Std.Usize)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z1)
  | some k =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers k
    let mask ← streams.stream a (streams.Label.Hand n) streams.LONG i2 i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let (_, s1) ← streams.mix_q mask s true
    let v2 := deref_mut_back1 s1
    let z2 := deref_mut_back v2
    ok (cont (iter1, z2))

/-- [outside_tables::list::{outside_tables::list::List}::respond]: loop 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop]
def _root_.outside_tables.list.List.respond_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (keepers : alloc.vec.Vec Std.Usize)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (n : view.Name) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, z2) => list.List.respond_loop.body z i keepers n iter1 z2)
    (iter, z1)

/-- [outside_tables::list::{outside_tables::list::List}::respond]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.respond
  (self : list.List) (s : list.Lasting) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec Std.U8))
  := do
  let «at» ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
      self.positions i
  match «at».pick with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, out)
  | some pick =>
    let b ← list.Lasting.responds s «at».step
    if b
    then
      let i1 ← Array.index_usize «at».turns 0#usize
      let n ← Array.index_usize «at».names 0#usize
      let keepers ← profile.Profile.keepers_of s.record.profile i1 n.index
      let i2 ← Array.index_usize frazil.profile.PLACES 0#usize
      let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
      let z ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
      let n1 ← Array.index_usize «at».names 0#usize
      let s1 := alloc.vec.Vec.deref self.key.s1
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s3 ← forms.respond pick s1 s2
      let i3 := alloc.vec.Vec.len keepers
      let v2 := deref_mut_back1 s3
      let z1 := deref_mut_back v2
      let z2 ←
        list.List.respond_loop { start := 0#usize, «end» := i3 } s.layer 
          s.me keepers z1 n1
      let b1 ← forms.Both.Insts.CoreDefaultDefault.default
      let (v3, deref_mut_back2) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z2
      let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
      let (_, s5) ← list.List.pad self s («at».view, view.RESPOND, i) b1 s4
      let v4 := deref_mut_back3 s5
      let z3 := deref_mut_back2 v4
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z3
      let s6 := alloc.vec.Vec.deref v5
      ct.open_slice core.marker.CopyU32 s6
      let v6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z3
      let s7 := alloc.vec.Vec.deref v6
      let out1 ← seed_engine.wire.put_values out s7 23#usize
      ok (core.result.Result.Ok (), out1)
    else ok (core.result.Result.Err seed_engine.Abort.Order, out)

/-- [outside_tables::list::{outside_tables::list::List}::show]: loop body 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop_body]
def _root_.outside_tables.list.List.show_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array view.Name 2#usize)
  (a2 : list.Attempt) (b : Std.Usize) (keepers : alloc.vec.Vec Std.Usize)
  (tokens : forms.Both) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (list.Attempt ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a2, good))
  | some k =>
    let n ← Array.index_usize a1 0#usize
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        keepers k
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) tokens.k k
    let want ← streams.show a n i b k1
    let s ← lift (Array.to_slice want)
    let i1 ← 64#usize * k
    let i2 ← 32#usize * b
    let i3 ← i1 + i2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) a2.shown { start := i3 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s1
        { «end» := 32#usize }
    let b1 ← seed_engine.hash.same s s2
    ok (cont (iter1, good && b1))

/-- [outside_tables::list::{outside_tables::list::List}::show]: loop 0:
    Source: 'outside-tables/src/list.rs' -/
@[rust_loop]
def _root_.outside_tables.list.List.show_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array view.Name 2#usize) (a2 : list.Attempt) (b : Std.Usize)
  (good : Bool) (keepers : alloc.vec.Vec Std.Usize) (tokens : forms.Both) :
  Result (list.Attempt × Bool)
  := do
  loop
    (fun (iter1, good1) => list.List.show_loop.body a a1 a2 b keepers tokens
      iter1 good1)
    (iter, good)

/-- [outside_tables::list::{outside_tables::list::List}::show]:
    Source: 'outside-tables/src/list.rs' -/
def _root_.outside_tables.list.List.show
  (self : list.List) (s : list.Lasting) (i : Std.Usize) (told : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List)
  := do
  let («at», index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      list.Position) self.positions i
  let i1 ← Slice.index_usize told 0#usize
  let b ← lift (UScalar.cast .Usize i1)
  let b1 ←
    core.cmp.PartialEq.ne.trait_default list.Step.Insts.CoreCmpPartialEqStep
      «at».step list.Step.Answered
  if b1
  then
    let v := index_mut_back «at»
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with positions := v })
  else
    let b2 := core.option.Option.is_some «at».shown
    if b2
    then
      let v := index_mut_back «at»
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with positions := v })
    else
      if b > 1#usize
      then
        let v := index_mut_back «at»
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with positions := v })
      else
        let i2 ← Array.index_usize «at».turns 0#usize
        let n ← Array.index_usize «at».names 0#usize
        let keepers ← profile.Profile.keepers_of s.record.profile i2 n.index
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) told
            { start := 1#usize }
        let i3 := alloc.vec.Vec.len keepers
        let r ← hand.take s1 (Array.make 2#usize [ 0#usize, i3 ])
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i4 := alloc.vec.Vec.len keepers
          let (a, good) ←
            list.List.show_loop { start := 0#usize, «end» := i4 } s.record.kid
              «at».names «at».attempt b true keepers val
          if good
          then
            let i5 ← lift (UScalar.cast .U8 b)
            let v :=
              index_mut_back { «at» with attempt := a, shown := (some i5) }
            ok (core.result.Result.Ok (), { self with positions := v })
          else
            let i5 ← rule.SHOWING
            let b3 ← list.Lasting.holds s i5
            if b3
            then
              let v := index_mut_back { «at» with attempt := a }
              ok (core.result.Result.Err seed_engine.Abort.Test,
                { self with positions := v })
            else
              let i6 ← lift (UScalar.cast .U8 b)
              let v :=
                index_mut_back { «at» with attempt := a, shown := (some i6) }
              ok (core.result.Result.Ok (), { self with positions := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame seed_engine.Abort) residual
          let v := index_mut_back «at»
          ok (r1, { self with positions := v })

end outside_tables
