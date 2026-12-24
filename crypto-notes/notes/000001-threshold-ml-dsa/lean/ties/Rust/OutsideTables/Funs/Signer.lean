-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.Hand
import Rust.OutsideTables.Funs.Key
import Rust.OutsideTables.Funs.List
import Rust.OutsideTables.Funs.Order
import Rust.OutsideTables.Funs.Pairs
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.Rule
import Rust.OutsideTables.Funs.View
import Rust.OutsideTables.Funs.ZeroizeSrcLib
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::signer::told_bytes]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.told_bytes
  (p : profile.Profile) (kind : Std.U8) : Result Std.Usize := do
  match kind with
  | 1#uscalar => let i ← profile.Profile.keepers p
                 32#usize * i
  | 3#uscalar => ok 7#usize
  | 4#uscalar => ok 57#usize
  | 6#uscalar =>
    let i ← profile.Profile.keepers p
    let i1 ← 32#usize * i
    1#usize + i1
  | _ => ok 0#usize

/-- [outside_tables::signer::MOST_ENTRIES]
    Source: 'outside-tables/src/signer.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.signer.MOST_ENTRIES : Std.Usize := 256#usize

/-- [outside_tables::signer::STACK]
    Source: 'outside-tables/src/signer.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.signer.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [outside_tables::signer::MOST_HELD]
    Source: 'outside-tables/src/signer.rs' -/
@[global_simps, irreducible] def _root_.outside_tables.signer.MOST_HELD : Std.Usize := 64#usize

/-- [outside_tables::signer::{outside_tables::signer::Approval}::new]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Approval.new
  (record : key.Record) (signers : Std.U64) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (Option signer.Approval)
  := do
  let a ← frazil.key.Group.impl.tr record.group
  let o ← mldsa.hash.mu a ctx message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (some { record := record.name, signers, mu := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      signer.Approval residual

/-- [outside_tables::signer::{outside_tables::signer::Held}::free]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Held.free
  (self : signer.Held) (kind : Std.U8) (index : Std.Usize) : Result Bool := do
  match kind with
  | 0#uscalar =>
    let i := alloc.vec.Vec.len self.attempts
    if index < i
    then
      let o ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          list.Attempt)) self.attempts index
      ok (core.option.Option.is_some o)
    else ok false
  | 1#uscalar =>
    let i := alloc.vec.Vec.len self.kits
    if index < i
    then
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.kits index
    else ok false
  | _ =>
    let i := alloc.vec.Vec.len self.coins
    if index < i
    then
      let o ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (alloc.vec.Vec Std.U8))) self.coins index
      ok (core.option.Option.is_some o)
    else ok false

/-- [outside_tables::signer::{outside_tables::signer::Held}::add]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Held.add_loop.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values k
    let i1 ← lift (UScalar.cast .U16 i)
    let w1 ← alloc.vec.Vec.push w i1
    ok (cont (iter1, w1))

/-- [outside_tables::signer::{outside_tables::signer::Held}::add]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Held.add_loop
  (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec Std.U16)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, w1) => signer.Held.add_loop.body values iter1 w1)
    (iter, w)

/-- [outside_tables::signer::{outside_tables::signer::Held}::add]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Held.add
  (self : signer.Held) (before : core.result.Result Unit seed_engine.Abort)
  (each : Std.Usize) (i : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × signer.Held)
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← view.COMMITMENT + each
    let i2 ← i * i1
    let «at» ← i2 + view.COMMITMENT
    let i3 ← «at» - view.COMMITMENT
    let bytes ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := i3, «end» := «at» }
    let w := alloc.vec.Vec.with_capacity Std.U16 1536#usize
    let r ← seed_engine.wire.take_values bytes 1536#usize 14#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let w1 ←
        signer.Held.add_loop { start := 0#usize, «end» := 1536#usize } w val
      let d ←
        view.attempt { rid := self.rid, kind := view.ATTEMPT, index := i }
          bytes
      let i4 ← «at» + each
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
          { start := «at», «end» := i4 }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let v1 ←
        alloc.vec.Vec.push self.attempts (some ({ w := w1, d, shown := v } :
          list.Attempt))
      ok (core.result.Result.Ok (), { self with attempts := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, self)

/-- [outside_tables::signer::{outside_tables::signer::Held}::free_attempt]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Held.free_attempt
  (self : signer.Held) («name» : view.Name) (attempt : Option list.Attempt) :
  Result ((Option list.Attempt) × signer.Held)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.rid
      «name».rid
  if b
  then
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        list.Attempt)) self.attempts «name».index
    let v := index_mut_back attempt
    ok (none, { self with attempts := v })
  else ok (attempt, self)

/-- [outside_tables::signer::{outside_tables::signer::Held}::free_kit]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Held.free_kit
  (self : signer.Held) («name» : view.Name) : Result signer.Held := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.rid
      «name».rid
  if b
  then
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        self.kits «name».index
    let v := index_mut_back true
    ok { self with kits := v }
  else ok self

/-- [outside_tables::signer::sort]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.sort_loop.body
  (keepers : Slice Std.Usize) (shown : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («by» : Slice (alloc.vec.Vec Std.U8))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «by»)
  | some k =>
    let i ← Slice.index_usize keepers k
    let (v, index_mut_back) ← Slice.index_mut_usize «by» i
    let i1 ← 64#usize * k
    let i2 ← k + 1#usize
    let i3 ← 64#usize * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) shown { start := i1, «end» := i3 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let s1 := index_mut_back v1
    ok (cont (iter1, s1))

/-- [outside_tables::signer::sort]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.sort_loop
  (iter : core.ops.range.Range Std.Usize) (keepers : Slice Std.Usize)
  (shown : Slice Std.U8) («by» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, by1) => signer.sort_loop.body keepers shown iter1 by1)
    (iter, «by»)

/-- [outside_tables::signer::sort]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.sort
  (keepers : Slice Std.Usize) (shown : Slice Std.U8)
  («by» : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len keepers
  signer.sort_loop { start := 0#usize, «end» := i } keepers shown «by»

/-- [outside_tables::signer::taken]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.taken_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (message : Slice Std.U8) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («by» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (held : signer.Held)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × signer.Held × (core.result.Result Unit
    seed_engine.Abort)) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × signer.Held ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («by», held, result))
  | some i6 =>
    let v ←
      profile.Profile.keepers_of
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        } i5 i6
    let s := alloc.vec.Vec.deref v
    let i7 ← view.COMMITMENT + each
    let i8 ← i6 * i7
    let i9 ← i8 + view.COMMITMENT
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
        { start := i9 }
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «by»)
    let s3 ← signer.sort s s1 s2
    let (result1, held1) ← signer.Held.add held result each i6 message
    let by1 := deref_mut_back s3
    ok (cont (iter1, by1, held1, result1))

/-- [outside_tables::signer::taken]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.taken_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (message : Slice Std.U8) (each : Std.Usize)
  («by» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (held : signer.Held)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × signer.Held ×
    (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, by1, held1, result1) => signer.taken_loop0.body i i1 i2 i3 p a
      i4 i5 message each iter1 by1 held1 result1)
    (iter, «by», held, result)

/-- [outside_tables::signer::taken]: loop body 1:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.taken_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (p : frazil.profile.Profile) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (message : Slice Std.U8) (attempts : Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («by» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (held : signer.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × signer.Held) ((alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × signer.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («by», held))
  | some i6 =>
    let i7 ← attempts * view.COMMITMENT
    let i8 ← attempts + i6
    let i9 ← i8 * each
    let «at» ← i7 + i9
    let v ←
      profile.Profile.keepers_of
        {
          m := i,
          h := i1,
          n := i2,
          t := i3,
          inner := p,
          makers := a,
          digits := i4
        } i5 i6
    let s := alloc.vec.Vec.deref v
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
        { start := «at» }
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «by»)
    let s3 ← signer.sort s s1 s2
    let i10 ← «at» + each
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := «at», «end» := i10 }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
    let v2 ← alloc.vec.Vec.push held.coins (some v1)
    let by1 := deref_mut_back s3
    ok (cont (iter1, by1, { held with coins := v2 }))

/-- [outside_tables::signer::taken]: loop 1:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.taken_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (p : frazil.profile.Profile)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (message : Slice Std.U8) (attempts : Std.Usize) (each : Std.Usize)
  («by» : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (held : signer.Held) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × signer.Held)
  := do
  loop
    (fun (iter1, by1, held1) => signer.taken_loop1.body i i1 i2 i3 p a i4 i5
      message attempts each iter1 by1 held1)
    (iter, «by», held)

/-- [outside_tables::signer::taken]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.taken
  (p : profile.Profile) (p1 : ((Array Std.U8 64#usize) × order.Order))
  (message : Slice Std.U8) :
  Result (core.result.Result (signer.Held × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))) seed_engine.Abort)
  := do
  let (rid, order1) := p1
  let i ← profile.Profile.keepers p
  let each ← 64#usize * i
  let «by» ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) p.m
  let attempts ← Array.index_usize order1.counts 0#usize
  let kits ← Array.index_usize order1.counts 1#usize
  let coins ← Array.index_usize order1.counts 2#usize
  let first := alloc.vec.Vec.with_capacity (Option list.Attempt) attempts
  let second :=
    alloc.vec.Vec.with_capacity (Option (alloc.vec.Vec Std.U8)) coins
  let v ← alloc.vec.from_elem core.clone.CloneBool true kits
  let (by1, held, result) ←
    signer.taken_loop0 { start := 0#usize, «end» := attempts } p.m p.h 
      p.n p.t p.inner p.makers p.digits order1.turn message each «by»
      { rid, order := order1, attempts := first, kits := v, coins := second }
      (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (by2, held1) ←
      signer.taken_loop1 { start := 0#usize, «end» := coins } p.m p.h 
        p.n p.t p.inner p.makers p.digits order1.turn message attempts each by1
        held
    ok (core.result.Result.Ok (held1, by2))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (signer.Held × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame seed_engine.Abort) residual

/-- [outside_tables::signer::take_bytes]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.take_bytes
  (p : profile.Profile) (order1 : order.Order) : Result Std.Usize := do
  let i ← Array.index_usize order1.counts 0#usize
  let i1 ← profile.Profile.keepers p
  let i2 ← 64#usize * i1
  let i3 ← view.COMMITMENT + i2
  let i4 ← i * i3
  let i5 ← Array.index_usize order1.counts 2#usize
  let i6 ← i5 * 64#usize
  let i7 ← profile.Profile.keepers p
  let i8 ← i6 * i7
  let i9 ← i4 + i8
  i9 + 32#usize

/-- [outside_tables::signer::index]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.index (b : Slice Std.U8) : Result Std.Usize := do
  let i ← Slice.index_usize b 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize b 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← 256#usize * i3
  i1 + i4

/-- [outside_tables::signer::frees_attempt]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.frees_attempt
  (s : list.Lasting) (step : list.Step) : Result Bool := do
  let b ← list.Step.Insts.CoreCmpPartialEqStep.eq step list.Step.Listed
  if b
  then ok true
  else
    let b1 ← list.Step.Insts.CoreCmpPartialEqStep.eq step list.Step.Masked
    if b1
    then ok true
    else
      let b2 ← list.Step.Insts.CoreCmpPartialEqStep.eq step list.Step.Opened
      if b2
      then ok true
      else let i ← rule.FINAL
           let b3 ← list.Lasting.holds s i
           ok (¬ b3)

/-- [outside_tables::signer::frees_kit]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.frees_kit (s : list.Lasting) (step : list.Step) : Result Bool := do
  let b ← list.Step.Insts.CoreCmpPartialEqStep.eq step list.Step.Listed
  if b
  then ok true
  else let i ← rule.KIT_MARK
       let b1 ← list.Lasting.holds s i
       ok (¬ b1)

/-- [outside_tables::signer::step]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.step
  (list1 : list.List) (s : list.Lasting) (b : Slice Std.U8) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let kind ← Slice.index_usize b 0#usize
  let i ← Slice.index_usize b 11#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 := Slice.len b
  if i2 < len
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, list1, out)
  else
    let i3 := alloc.vec.Vec.len list1.positions
    if i1 >= i3
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, list1, out)
    else
      match kind with
      | 1#uscalar =>
        if i1 = 0#usize
        then
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 12#usize, «end» := len }
          let (r, list2) ← list.List.impl.seeds list1 s s1
          ok (r, list2, out)
        else
          ok (core.result.Result.Err seed_engine.Abort.Malformed, list1, out)
      | 2#uscalar => list.List.mask list1 s i1 out
      | 3#uscalar =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 12#usize, «end» := len }
        list.List.open list1 s i1 s1 out
      | 4#uscalar =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 12#usize, «end» := len }
        list.List.answer list1 s i1 s1 out
      | 5#uscalar =>
        let (r, out1) ← list.List.respond list1 s i1 out
        ok (r, list1, out1)
      | 6#uscalar =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 12#usize, «end» := len }
        let (r, list2) ← list.List.show list1 s i1 s1
        ok (r, list2, out)
      | 7#uscalar =>
        if i1 = 0#usize
        then ok (core.result.Result.Ok (), list1, out)
        else
          ok (core.result.Result.Err seed_engine.Abort.Malformed, list1, out)
      | _ =>
        ok (core.result.Result.Err seed_engine.Abort.Malformed, list1, out)

/-- [outside_tables::signer::names]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.names_loop.body
  (v : alloc.vec.Vec list.Position) (short : Slice Std.U8) (kind : Std.U8)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 2#usize
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
        v i1
    let i2 ← i % 2#usize
    let «name» ← Array.index_usize p.names i2
    let (iter2, b) ←
      if kind = 3#u8
      then
        do
        let a ← view.Name.short «name»
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
            { «end» := len }
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) short
            { «end» := len }
        let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
        ok (iter1, b1)
      else
        do
        let b1 : Bool ←
          if kind = «name».kind
          then
            do
            let a ← view.Name.short «name»
            let s ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
                { «end» := len }
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) short
                { «end» := len }
            core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
          else ok false
        ok (iter1, b1)
    ok (cont (iter2, out || b))

/-- [outside_tables::signer::names]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.names_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.Position)
  (short : Slice Std.U8) (kind : Std.U8) (len : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => signer.names_loop.body v short kind len iter1 out1)
    (iter, out)

/-- [outside_tables::signer::names]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.names
  (list1 : list.List) (short : Slice Std.U8) (kind : Std.U8) :
  Result Bool
  := do
  let len ← if kind = 3#u8
            then ok 8#usize
            else ok 10#usize
  let (list2, out) ←
    if kind >= view.COIN
    then
      do
      let a ← view.Name.short list1.coin
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
          { «end» := len }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) short
          { «end» := len }
      let out1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
      ok (list1, out1)
    else ok (list1, false)
  let i := alloc.vec.Vec.len list2.positions
  let i1 ← 2#usize * i
  signer.names_loop { start := 0#usize, «end» := i1 } list2.positions short
    kind len out

/-- [outside_tables::signer::{outside_tables::signer::Signer}::new]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.new
  (pairs1 : pairs.Pairs) (told : Slice Std.U8) :
  Result (core.result.Result signer.Signer seed_engine.Abort)
  := do
  let r ← key.Record.admit pairs1 told
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let layer ← pairs.Pairs.layer pairs1 val.kid
    let table ← frazil.view.offsets val.group
    ok (core.result.Result.Ok
      {
        s := { record := val, table, layer, me := pairs1.me, without := 0#u64 },
        salt := none,
        drawn := (alloc.vec.Vec.new Std.U8),
        live := none,
        stock := (alloc.vec.Vec.new signer.Held),
        lists := (alloc.vec.Vec.new list.List)
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame seed_engine.Abort) residual

/-- [outside_tables::signer::{outside_tables::signer::Signer}::record]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.record (self : signer.Signer) : Result key.Record := do
  ok self.s.record

/-- [outside_tables::signer::{outside_tables::signer::Signer}::held]: loop body 2:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.held_loop0_loop0_loop0.body
  (v : alloc.vec.Vec signer.Held) (b : Std.Usize) (kind : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Held) v
        b
    let i1 ← lift (UScalar.cast .U8 kind)
    let b1 ← signer.Held.free h i1 i
    let i2 ← lift (UScalar.cast_fromBool .Usize b1)
    let i3 ← Array.index_usize out kind
    let i4 ← i3 + i2
    let a ← Array.update out kind i4
    ok (cont (iter1, a))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::held]: loop 2:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.held_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec signer.Held)
  (out : Array Std.Usize 4#usize) (b : Std.Usize) (kind : Std.Usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => signer.Signer.held_loop0_loop0_loop0.body v b kind
      iter1 out1)
    (iter, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::held]: loop body 1:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.held_loop0_loop0.body
  (v : alloc.vec.Vec signer.Held) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some kind =>
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Held) v
        b
    let i ← Array.index_usize h.order.counts kind
    let out1 ←
      signer.Signer.held_loop0_loop0_loop0 { start := 0#usize, «end» := i } v
        out b kind
    ok (cont (iter1, out1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::held]: loop 1:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.held_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec signer.Held)
  (out : Array Std.Usize 4#usize) (b : Std.Usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => signer.Signer.held_loop0_loop0.body v b iter1 out1)
    (iter, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::held]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.held_loop0.body
  (v : alloc.vec.Vec signer.Held) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let out1 ←
      signer.Signer.held_loop0_loop0 { start := 0#usize, «end» := 3#usize } v
        out b
    ok (cont (iter1, out1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::held]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.held_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec signer.Held)
  (out : Array Std.Usize 4#usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => signer.Signer.held_loop0.body v iter1 out1)
    (iter, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::held]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.held
  (self : signer.Signer) : Result (Array Std.Usize 4#usize) := do
  let i := alloc.vec.Vec.len self.lists
  let i1 := alloc.vec.Vec.len self.stock
  signer.Signer.held_loop0 { start := 0#usize, «end» := i1 } self.stock
    (Array.make 4#usize [ 0#usize, 0#usize, 0#usize, i ])

/-- [outside_tables::signer::{outside_tables::signer::Signer}::salt]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.impl.salt
  (self : signer.Signer) (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    signer.Signer)
  := do
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice self.s.record.name)
  let i ← lift (UScalar.cast .U8 self.s.me)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil-outside/salt") s3
  let salt ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
  let s4 ← lift (Array.to_slice salt)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 out self.drawn
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Used, self)
  else
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 out
    ok (core.result.Result.Ok out,
      { self with salt := (some salt), drawn := v })

/-- [outside_tables::signer::{outside_tables::signer::Signer}::join]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.join
  (self : signer.Signer) (request : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × signer.Signer)
  := do
  match self.salt with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some salt =>
    let r ← seed_engine.name.Request.decode request
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val.body
      let r1 ← order.Order.decode self.s.record.profile s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let me ← self.s.me - self.s.record.profile.m
        let i ← 1#u64 <<< me
        let i1 ← i - 1#u64
        let i2 ← lift (val1.signers &&& i1)
        let i3 ← core.num.U64.count_ones i2
        let i4 ← lift (UScalar.cast .Usize i3)
        let i5 ← 64#usize * i4
        let «at» ← 16#usize + i5
        let b ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
            val.kid self.s.record.kid
        let (group, names) ←
          if b
          then
            do
            let names1 ←
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                val.setup self.s.record.group.setup
            ok (self.s.record.group, names1)
          else ok (self.s.record.group, false)
        let i6 ← frazil.profile.Profile.all self.s.record.profile.inner
        let sets : Bool ←
          if val.preparers = i6
          then
            if val.outsiders = 0#u32
            then
              do
              let i7 ← val1.signers >>> me
              let i8 ← lift (i7 &&& 1#u64)
              ok (i8 = 1#u64)
            else ok false
          else ok false
        if names
        then
          if sets
          then
            let i7 ← «at» + 64#usize
            let s1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                Std.U8) val.body { start := «at», «end» := i7 }
            let b1 ←
              Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s1 salt
            if b1
            then
              ok (core.result.Result.Err seed_engine.Abort.Order,
                {
                  self
                    with
                    s := { self.s with record := { self.s.record with group } }
                })
            else
              let i8 := alloc.vec.Vec.len self.stock
              if i8 >= signer.MOST_HELD
              then
                ok (core.result.Result.Err seed_engine.Abort.Order,
                  {
                    self
                      with
                      s :=
                        { self.s with record := { self.s.record with group } }
                  })
              else
                let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                let a ← seed_engine.name.Request.name val s2
                ok (core.result.Result.Ok (),
                  {
                    self
                      with
                      s :=
                        { self.s with record := { self.s.record with group } },
                      salt := none,
                      live := (some (a, val1))
                  })
          else
            ok (core.result.Result.Err seed_engine.Abort.Order,
              {
                self
                  with
                  s := { self.s with record := { self.s.record with group } }
              })
        else
          ok (core.result.Result.Err seed_engine.Abort.Order,
            {
              self
                with
                s := { self.s with record := { self.s.record with group } }
            })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::batch]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.batch_loop.body
  (v : alloc.vec.Vec signer.Held) (short : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let b1 := core.option.Option.is_none out
    if b1
    then
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Held)
          v b
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) h.rid
          { «end» := 8#usize }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) short
          { «end» := 8#usize }
      let b2 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
      if b2
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::batch]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.batch_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec signer.Held)
  (short : Slice Std.U8) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => signer.Signer.batch_loop.body v short iter1 out1)
    (iter, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::batch]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.batch
  (self : signer.Signer) (short : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.stock
  signer.Signer.batch_loop { start := 0#usize, «end» := i } self.stock short
    none

/-- [outside_tables::signer::{outside_tables::signer::Signer}::take]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.take_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (i1 : Std.U64) (rid : Array Std.U8 64#usize)
  («by» : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done want)
  | some a =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v a
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) «by» a
    let s := alloc.vec.Vec.deref v1
    let mac ← hand.verdict a1 rid s (a, i) i1
    let (a2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) want
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let s2 ← lift (Array.to_slice mac)
    let s3 ← key.xor s1 s2
    let a3 := index_mut_back s3
    let want1 := deref_mut_back a3
    ok (cont (iter1, want1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::take]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.take_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (i1 : Std.U64) (rid : Array Std.U8 64#usize)
  («by» : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, want1) => signer.Signer.take_loop.body z i i1 rid «by» iter1
      want1)
    (iter, want)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::take]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.take
  (self : signer.Signer) (message : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × signer.Signer)
  := do
  let i ← rule.LIVE
  let b ← list.Lasting.holds self.s i
  let (o, live) ←
    if b
    then
      let (live1, live2) := core.option.Option.take self.live
      ok (live2, live1)
    else ok (self.live, self.live)
  match live with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with live := o })
  | some p =>
    let (rid, order1) := p
    let s ← lift (Array.to_slice rid)
    let o1 ← signer.Signer.batch { self with live := o } s
    let b1 := core.option.Option.is_some o1
    if b1
    then
      ok (core.result.Result.Err seed_engine.Abort.Used,
        { self with live := o })
    else
      let i1 := Slice.len message
      let i2 ← signer.take_bytes self.s.record.profile order1
      if i1 != i2
      then
        ok (core.result.Result.Err seed_engine.Abort.Malformed,
          { self with live := o })
      else
        let r ← signer.taken self.s.record.profile p message
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (held, «by») := val
          let a := Array.repeat 32#usize 0#u8
          let want ←
            zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
          let want1 ←
            signer.Signer.take_loop
              { start := 0#usize, «end» := self.s.record.profile.m }
              self.s.layer self.s.me self.s.without rid «by» want
          let a1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) want1
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
          let i3 := Slice.len message
          let i4 ← i3 - 32#usize
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
              { start := i4 }
          let b2 ← seed_engine.hash.same s1 s2
          if b2
          then
            let v ← alloc.vec.Vec.push self.stock held
            ok (core.result.Result.Ok (), { self with live := o, stock := v })
          else
            ok (core.result.Result.Err seed_engine.Abort.Test,
              { self with live := o })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame seed_engine.Abort) residual
          ok (r1, { self with live := o })

/-- [outside_tables::signer::{outside_tables::signer::Signer}::abandon]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.abandon (self : signer.Signer) : Result signer.Signer := do
  ok { self with salt := none, live := none }

/-- [outside_tables::signer::{outside_tables::signer::Signer}::release]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.release_loop0.body
  (names : Array view.Name 2#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec signer.Held) (attempt : Option list.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    signer.Held) × (Option list.Attempt)) (alloc.vec.Vec signer.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        signer.Held) v b
    let n ← Array.index_usize names 0#usize
    let (attempt1, h1) ← signer.Held.free_attempt h n attempt
    let v1 := index_mut_back h1
    ok (cont (iter1, v1, attempt1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::release]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.release_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec signer.Held)
  (names : Array view.Name 2#usize) (attempt : Option list.Attempt) :
  Result (alloc.vec.Vec signer.Held)
  := do
  loop
    (fun (iter1, v1, attempt1) => signer.Signer.release_loop0.body names iter1
      v1 attempt1)
    (iter, v, attempt)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::release]: loop body 1:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.release_loop1.body
  (names : Array view.Name 2#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec signer.Held) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    signer.Held)) (alloc.vec.Vec signer.Held))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        signer.Held) v b
    let n ← Array.index_usize names 1#usize
    let h1 ← signer.Held.free_kit h n
    let v1 := index_mut_back h1
    ok (cont (iter1, v1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::release]: loop 1:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.release_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec signer.Held)
  (names : Array view.Name 2#usize) :
  Result (alloc.vec.Vec signer.Held)
  := do
  loop
    (fun (iter1, v1) => signer.Signer.release_loop1.body names iter1 v1)
    (iter, v)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::release]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.release
  (self : signer.Signer) («at» : list.Position) : Result signer.Signer := do
  let first ← signer.frees_attempt self.s «at».step
  let second ← signer.frees_kit self.s «at».step
  let count := alloc.vec.Vec.len self.stock
  let i ← if first
          then ok count
          else ok 0#usize
  let v ←
    signer.Signer.release_loop0 { start := 0#usize, «end» := i } self.stock
      «at».names (some «at».attempt)
  let i1 ← if second
           then ok count
           else ok 0#usize
  let v1 ←
    signer.Signer.release_loop1 { start := 0#usize, «end» := i1 } v «at».names
  ok { self with stock := v1 }

/-- [outside_tables::signer::{outside_tables::signer::Signer}::close]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.close_loop.body
  («from» : Std.Usize) (self : signer.Signer) (list1 : list.List) :
  Result (ControlFlow (signer.Signer × list.List) signer.Signer)
  := do
  let i := alloc.vec.Vec.len list1.positions
  if i > «from»
  then
    let (o, v) ← alloc.vec.Vec.pop Global list1.positions
    match o with
    | none => ok (done self)
    | some «at» =>
      let self1 ← signer.Signer.release self «at»
      ok (cont (self1, { list1 with positions := v }))
  else ok (done self)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::close]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.close_loop
  (self : signer.Signer) (list1 : list.List) («from» : Std.Usize) :
  Result signer.Signer
  := do
  loop
    (fun (self1, list2) => signer.Signer.close_loop.body «from» self1 list2)
    (self, list1)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::close]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.close
  (self : signer.Signer) (l : Std.Usize) («from» : Std.Usize) :
  Result signer.Signer
  := do
  let (list1, v) ← alloc.vec.Vec.remove Global self.lists l
  let i ← rule.CLOSING
  let b ← list.Lasting.holds self.s i
  let from1 ← if b
              then ok «from»
              else ok 0#usize
  signer.Signer.close_loop { self with lists := v } list1 from1

/-- [outside_tables::signer::{outside_tables::signer::Signer}::withdraw]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.withdraw_loop.body
  (self : signer.Signer) :
  Result (ControlFlow signer.Signer (list.Lasting × (Option (Array Std.U8
    64#usize)) × (alloc.vec.Vec Std.U8) × (Option ((Array Std.U8 64#usize) ×
    order.Order)) × (alloc.vec.Vec signer.Held) × (alloc.vec.Vec list.List)))
  := do
  let b ← alloc.vec.Vec.is_empty Global self.lists
  if b
  then
    ok (done (self.s, self.salt, self.drawn, self.live, self.stock,
      self.lists))
  else
    let self1 ← signer.Signer.close self 0#usize profile.LONGEST
    ok (cont self1)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::withdraw]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.withdraw_loop
  (self : signer.Signer) :
  Result (list.Lasting × (Option (Array Std.U8 64#usize)) × (alloc.vec.Vec
    Std.U8) × (Option ((Array Std.U8 64#usize) × order.Order)) × (alloc.vec.Vec
    signer.Held) × (alloc.vec.Vec list.List))
  := do
  loop
    (fun self1 => signer.Signer.withdraw_loop.body self1)
    self

/-- [outside_tables::signer::{outside_tables::signer::Signer}::withdraw]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.withdraw (self : signer.Signer) : Result signer.Signer := do
  let (l, o, v, o1, v1, v2) ← signer.Signer.withdraw_loop self
  ok { s := l, salt := o, drawn := v, live := o1, stock := v1, lists := v2 }

/-- [outside_tables::signer::{outside_tables::signer::Signer}::used]: loop body 1:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.used_loop0_loop0.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.Usize 3#usize) (b : Bool)
  (i : Std.Usize) (i1 : Std.U64) (v : alloc.vec.Vec (Option list.Attempt))
  (v1 : alloc.vec.Vec Bool)
  (v2 : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (kind : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let i3 ← lift (UScalar.cast .U8 kind)
    let b1 ←
      signer.Held.free
        {
          rid := a,
          order := { counts := a1, short := b, turn := i, signers := i1 },
          attempts := v,
          kits := v1,
          coins := v2
        } i3 i2
    ok (cont (iter1, out || b1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::used]: loop 1:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.used_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.Usize 3#usize) (b : Bool) (i : Std.Usize) (i1 : Std.U64)
  (v : alloc.vec.Vec (Option list.Attempt)) (v1 : alloc.vec.Vec Bool)
  (v2 : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) (out : Bool)
  (kind : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => signer.Signer.used_loop0_loop0.body a a1 b i i1 v v1
      v2 kind iter1 out1)
    (iter, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::used]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.used_loop0.body
  (held : signer.Held) (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (signer.Held ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, out))
  | some kind =>
    let i ← Array.index_usize held.order.counts kind
    let out1 ←
      signer.Signer.used_loop0_loop0 { start := 0#usize, «end» := i } 
        held.rid held.order.counts held.order.short held.order.turn
        held.order.signers held.attempts held.kits held.coins out kind
    ok (cont (iter1, out1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::used]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.used_loop0
  (iter : core.ops.range.Range Std.Usize) (held : signer.Held) (out : Bool) :
  Result (signer.Held × Bool)
  := do
  loop
    (fun (iter1, out1) => signer.Signer.used_loop0.body held iter1 out1)
    (iter, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::used]: loop body 3:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.used_loop1_loop0.body
  (v : alloc.vec.Vec list.List) (held : signer.Held) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (signer.Held ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, out))
  | some i =>
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v l
    let i1 ← i / 2#usize
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
        l1.positions i1
    let i2 ← i % 2#usize
    let n ← Array.index_usize p.names i2
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n.rid held.rid
    ok (cont (iter1, out || b))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::used]: loop 3:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.used_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (held : signer.Held) (out : Bool) (l : Std.Usize) :
  Result (signer.Held × Bool)
  := do
  loop
    (fun (iter1, out1) => signer.Signer.used_loop1_loop0.body v held l iter1
      out1)
    (iter, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::used]: loop body 2:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.used_loop1.body
  (v : alloc.vec.Vec list.List) (iter : core.ops.range.Range Std.Usize)
  (held : signer.Held) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × signer.Held × Bool)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v l
    let i := alloc.vec.Vec.len l1.positions
    let i1 ← 2#usize * i
    let (held1, out1) ←
      signer.Signer.used_loop1_loop0 { start := 0#usize, «end» := i1 } v held
        out l
    ok (cont (iter1, held1, out1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::used]: loop 2:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.used_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (held : signer.Held) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, held1, out1) => signer.Signer.used_loop1.body v iter1 held1
      out1)
    (iter, held, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::used]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.used
  (self : signer.Signer) (b : Std.Usize) : Result Bool := do
  let held ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Held)
      self.stock b
  let (held1, out) ←
    signer.Signer.used_loop0 { start := 0#usize, «end» := 3#usize } held false
  let i := alloc.vec.Vec.len self.lists
  signer.Signer.used_loop1 { start := 0#usize, «end» := i } self.lists held1
    out

/-- [outside_tables::signer::{outside_tables::signer::Signer}::sweep]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.sweep_loop.body
  (self : signer.Signer) (b : Std.Usize) :
  Result (ControlFlow (signer.Signer × Std.Usize) (list.Lasting × (Option
    (Array Std.U8 64#usize)) × (alloc.vec.Vec Std.U8) × (Option ((Array Std.U8
    64#usize) × order.Order)) × (alloc.vec.Vec signer.Held) × (alloc.vec.Vec
    list.List)))
  := do
  let i := alloc.vec.Vec.len self.stock
  if b < i
  then
    let b1 ← signer.Signer.used self b
    if b1
    then let b2 ← b + 1#usize
         ok (cont (self, b2))
    else
      let (_, v) ← alloc.vec.Vec.remove Global self.stock b
      ok (cont ({ self with stock := v }, b))
  else
    ok (done (self.s, self.salt, self.drawn, self.live, self.stock,
      self.lists))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::sweep]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.sweep_loop
  (self : signer.Signer) (b : Std.Usize) :
  Result (list.Lasting × (Option (Array Std.U8 64#usize)) × (alloc.vec.Vec
    Std.U8) × (Option ((Array Std.U8 64#usize) × order.Order)) × (alloc.vec.Vec
    signer.Held) × (alloc.vec.Vec list.List))
  := do
  loop
    (fun (self1, b1) => signer.Signer.sweep_loop.body self1 b1)
    (self, b)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::sweep]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.sweep (self : signer.Signer) : Result signer.Signer := do
  let (l, o, v, o1, v1, v2) ← signer.Signer.sweep_loop self 0#usize
  ok { s := l, salt := o, drawn := v, live := o1, stock := v1, lists := v2 }

/-- [outside_tables::signer::{outside_tables::signer::Signer}::withdraw_from]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.withdraw_from_loop.body
  (numbers : alloc.vec.Vec Std.Usize) (self : signer.Signer) (l : Std.Usize) :
  Result (ControlFlow (signer.Signer × Std.Usize) (list.Lasting × (Option
    (Array Std.U8 64#usize)) × (alloc.vec.Vec Std.U8) × (Option ((Array Std.U8
    64#usize) × order.Order)) × (alloc.vec.Vec signer.Held) × (alloc.vec.Vec
    list.List)))
  := do
  let i := alloc.vec.Vec.len self.lists
  if l < i
  then
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists l
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize l1.signers
        numbers
    if b
    then
      let self1 ← signer.Signer.close self l profile.LONGEST
      ok (cont (self1, l))
    else let l2 ← l + 1#usize
         ok (cont (self, l2))
  else
    ok (done (self.s, self.salt, self.drawn, self.live, self.stock,
      self.lists))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::withdraw_from]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.withdraw_from_loop
  (self : signer.Signer) (numbers : alloc.vec.Vec Std.Usize) (l : Std.Usize) :
  Result (list.Lasting × (Option (Array Std.U8 64#usize)) × (alloc.vec.Vec
    Std.U8) × (Option ((Array Std.U8 64#usize) × order.Order)) × (alloc.vec.Vec
    signer.Held) × (alloc.vec.Vec list.List))
  := do
  loop
    (fun (self1, l1) => signer.Signer.withdraw_from_loop.body numbers self1 l1)
    (self, l)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::withdraw_from]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.withdraw_from
  (self : signer.Signer) (signers : Std.U64) : Result signer.Signer := do
  let numbers ← profile.Profile.numbers self.s.record.profile signers
  let (l, o, v, o1, v1, v2) ←
    signer.Signer.withdraw_from_loop self numbers 0#usize
  signer.Signer.sweep
    { s := l, salt := o, drawn := v, live := o1, stock := v1, lists := v2 }

/-- [outside_tables::signer::{outside_tables::signer::Signer}::discard]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.discard (self : signer.Signer) : Result signer.Signer := do
  let self1 ← signer.Signer.withdraw self
  let v ← alloc.vec.Vec.clear Global self1.stock
  ok { self1 with stock := v }

/-- [outside_tables::signer::{outside_tables::signer::Signer}::hold]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.hold
  (self : signer.Signer) (before : core.result.Result Unit seed_engine.Abort)
  (p : ((Array view.Name 2#usize) × (Array Std.Usize 2#usize)))
  (positions : alloc.vec.Vec list.Position)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) :
  Result ((core.result.Result Unit seed_engine.Abort) × signer.Signer ×
    (alloc.vec.Vec list.Position) × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    view.Name)))
  := do
  let (names, «from») := p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← Array.index_usize «from» 0#usize
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        signer.Held) self.stock i
    let n ← Array.index_usize names 0#usize
    let (o, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        list.Attempt)) h.attempts n.index
    let (o1, o2) := core.option.Option.take o
    match o1 with
    | none =>
      let v := index_mut_back1 o2
      let v1 := index_mut_back { h with attempts := v }
      ok (core.result.Result.Err seed_engine.Abort.Used,
        { self with stock := v1 }, positions, digests)
    | some attempt =>
      let v := index_mut_back1 o2
      let v1 := index_mut_back { h with attempts := v }
      let i1 ← Array.index_usize «from» 1#usize
      let (h1, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          signer.Held) v1 i1
      let n1 ← Array.index_usize names 1#usize
      let (_, index_mut_back3) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          h1.kits n1.index
      let n2 ← Array.index_usize names 1#usize
      let digests1 ← alloc.vec.Vec.push digests (attempt.d, n2)
      let v2 := index_mut_back3 false
      let v3 := index_mut_back2 { h1 with kits := v2 }
      let i2 ← Array.index_usize «from» 0#usize
      let h2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Held)
          v3 i2
      let i3 ← Array.index_usize «from» 1#usize
      let h3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Held)
          v3 i3
      let p1 ←
        list.Position.new names
          (Array.make 2#usize [ h2.order.turn, h3.order.turn ]) attempt
      let positions1 ← alloc.vec.Vec.push positions p1
      ok (core.result.Result.Ok (), { self with stock := v3 }, positions1,
        digests1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, self, positions, digests)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::open]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.open_loop.body
  (names : Slice view.Name) («from» : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : signer.Signer)
  (result : core.result.Result Unit seed_engine.Abort)
  (positions : alloc.vec.Vec list.Position)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × signer.Signer ×
    (core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec list.Position)
    × (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name))) (signer.Signer ×
    (core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec list.Position)
    × (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, result, positions, digests))
  | some i =>
    let i1 ← 2#usize * i
    let a ← i1 + 1#usize
    let i2 ← 2#usize * i
    let k ← i2 + 2#usize
    let n ← Slice.index_usize names a
    let n1 ← Slice.index_usize names k
    let i3 ← Slice.index_usize «from» a
    let i4 ← Slice.index_usize «from» k
    let (result1, self1, positions1, digests1) ←
      signer.Signer.hold self result (Array.make 2#usize [ n, n1 ],
        Array.make 2#usize [ i3, i4 ]) positions digests
    ok (cont (iter1, self1, result1, positions1, digests1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::open]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.open_loop
  (iter : core.ops.range.Range Std.Usize) (self : signer.Signer)
  (names : Slice view.Name) («from» : Slice Std.Usize)
  (result : core.result.Result Unit seed_engine.Abort)
  (positions : alloc.vec.Vec list.Position)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) :
  Result (signer.Signer × (core.result.Result Unit seed_engine.Abort) ×
    (alloc.vec.Vec list.Position) × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    view.Name)))
  := do
  loop
    (fun (iter1, self1, result1, positions1, digests1) =>
      signer.Signer.open_loop.body names «from» iter1 self1 result1 positions1
      digests1)
    (iter, self, result, positions, digests)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::open]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.open
  (self : signer.Signer) (approval : signer.Approval) (names : Slice view.Name)
  («from» : Slice Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × signer.Signer ×
    (alloc.vec.Vec Std.U8))
  := do
  let i ← Slice.index_usize «from» 0#usize
  let (h, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice signer.Held)
      self.stock i
  let n ← Slice.index_usize names 0#usize
  let (o, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      (alloc.vec.Vec Std.U8))) h.coins n.index
  let (o1, o2) := core.option.Option.take o
  match o1 with
  | none =>
    let v := index_mut_back1 o2
    let v1 := index_mut_back { h with coins := v }
    ok (core.result.Result.Err seed_engine.Abort.Used,
      { self with stock := v1 }, out)
  | some commitments =>
    let i1 := Slice.len names
    let count ← i1 / 2#usize
    let positions := alloc.vec.Vec.with_capacity list.Position count
    let digests :=
      alloc.vec.Vec.with_capacity ((Array Std.U8 64#usize) × view.Name) count
    let v := index_mut_back1 o2
    let v1 := index_mut_back { h with coins := v }
    let (self1, result, positions1, digests1) ←
      signer.Signer.open_loop { start := 0#usize, «end» := count }
        { self with stock := v1 } names «from» (core.result.Result.Ok ())
        positions digests
    let cf ← core.result.Result.Insts.CoreOpsTry.branch result
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let n1 ← Slice.index_usize names 0#usize
      let i2 ← Slice.index_usize «from» 0#usize
      let h1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Held)
          self1.stock i2
      let v2 ← profile.Profile.numbers self1.s.record.profile approval.signers
      let n2 ← Slice.index_usize names 0#usize
      let s := alloc.vec.Vec.deref commitments
      let s1 := alloc.vec.Vec.deref digests1
      let a ←
        view.list self1.s.record (approval.signers, approval.mu) (n2, s) s1
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          self1.s.layer
      let s2 := alloc.vec.Vec.deref v3
      let e ←
        hand.keyed self1.s.record.profile (s2, self1.s.me) self1.s.record.kid
          approval.signers
      let out1 ←
        list.List.start
          {
            coin := n1,
            turn := h1.order.turn,
            commitments,
            signers := v2,
            mu := approval.mu,
            first := a,
            seeds := none,
            key := e,
            positions := positions1
          } self1.s out
      let v4 ←
        alloc.vec.Vec.push self1.lists
          ({
             coin := n1,
             turn := h1.order.turn,
             commitments,
             signers := v2,
             mu := approval.mu,
             first := a,
             seeds := none,
             key := e,
             positions := positions1
           } : list.List)
      ok (core.result.Result.Ok (), { self1 with lists := v4 }, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r, self1, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::item]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.item
  (self : signer.Signer) (before : core.result.Result Unit seed_engine.Abort)
  (t : (Std.U64 × Std.Usize × (Slice Std.U8)))
  (names : alloc.vec.Vec view.Name) («from» : alloc.vec.Vec Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec
    view.Name) × (alloc.vec.Vec Std.Usize))
  := do
  let (signers, i, short) := t
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let kind ←
      if i = 0#usize
      then ok view.COIN
      else do
           let i1 ← lift (UScalar.cast .U8 i)
           let i2 ← i1 % 2#u8
           1#u8 - i2
    let o ← signer.Signer.batch self short
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used, names, «from»)
    | some «at» =>
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Held)
          self.stock «at»
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) short
          { start := 8#usize }
      let i1 ← signer.index s
      let s1 := alloc.vec.Vec.deref names
      let b ←
        core.slice.Slice.contains view.Name.Insts.CoreCmpPartialEqName s1
          { rid := h.rid, kind, index := i1 }
      let twice : Bool ←
        if b
        then do
             let i2 ← rule.DISTINCT
             list.Lasting.holds self.s i2
        else ok false
      let h1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Held)
          self.stock «at»
      let b1 ← signer.Held.free h1 kind i1
      if b1
      then
        if twice
        then ok (core.result.Result.Err seed_engine.Abort.Used, names, «from»)
        else
          let h2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              signer.Held) self.stock «at»
          if h2.order.signers != signers
          then
            ok (core.result.Result.Err seed_engine.Abort.Order, names, «from»)
          else
            let names1 ←
              alloc.vec.Vec.push names ({ rid := h.rid, kind, index := i1 } :
                view.Name)
            let from1 ← alloc.vec.Vec.push «from» «at»
            ok (core.result.Result.Ok (), names1, from1)
      else ok (core.result.Result.Err seed_engine.Abort.Used, names, «from»)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, names, «from»)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::start]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.start_loop.body
  (p : profile.Profile) (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (ot : moulin_core.pick.OffsetTable)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (i1 : Std.U64) (o : Option (Array Std.U8 64#usize))
  (v : alloc.vec.Vec Std.U8)
  (o1 : Option ((Array Std.U8 64#usize) × order.Order))
  (v1 : alloc.vec.Vec signer.Held) (v2 : alloc.vec.Vec list.List)
  (b : Slice Std.U8) (i2 : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (names : alloc.vec.Vec view.Name) («from» : alloc.vec.Vec Std.Usize)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    view.Name) × (alloc.vec.Vec Std.Usize) × (core.result.Result Unit
    seed_engine.Abort)) ((alloc.vec.Vec view.Name) × (alloc.vec.Vec Std.Usize)
    × (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (names, «from», result))
  | some i3 =>
    let i4 ← 10#usize * i3
    let i5 ← 2#usize + i4
    let i6 ← 10#usize * i3
    let i7 ← 12#usize + i6
    let short ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i5, «end» := i7 }
    let (result1, names1, from1) ←
      signer.Signer.item
        {
          s :=
            {
              record :=
                { profile := p, group := g, tie := a, kid := a1, «name» := a2 },
              table := ot,
              layer := z,
              me := i,
              without := i1
            },
          salt := o,
          drawn := v,
          live := o1,
          stock := v1,
          lists := v2
        } result (i2, i3, short) names «from»
    ok (cont (iter1, names1, from1, result1))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::start]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.start_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (g : frazil.key.Group) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (ot : moulin_core.pick.OffsetTable)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (i : Std.Usize) (i1 : Std.U64) (o : Option (Array Std.U8 64#usize))
  (v : alloc.vec.Vec Std.U8)
  (o1 : Option ((Array Std.U8 64#usize) × order.Order))
  (v1 : alloc.vec.Vec signer.Held) (v2 : alloc.vec.Vec list.List)
  (b : Slice Std.U8) (i2 : Std.U64) (names : alloc.vec.Vec view.Name)
  («from» : alloc.vec.Vec Std.Usize)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec view.Name) × (alloc.vec.Vec Std.Usize) ×
    (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, names1, from1, result1) => signer.Signer.start_loop.body p g a
      a1 a2 ot z i i1 o v o1 v1 v2 b i2 iter1 names1 from1 result1)
    (iter, names, «from», result)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::start]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.start
  (self : signer.Signer) (approval : Option signer.Approval) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × signer.Signer ×
    (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len b
  if i < 2#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let i1 ← Slice.index_usize b 1#usize
    if i1 = 0#u8
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
    else
      let i2 ← Slice.index_usize b 1#usize
      let i3 ← lift (UScalar.cast .Usize i2)
      if i3 > profile.LONGEST
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
      else
        let i4 := Slice.len b
        let i5 ← Slice.index_usize b 1#usize
        let i6 ← lift (UScalar.cast .Usize i5)
        let i7 ← 20#usize * i6
        let i8 ← 12#usize + i7
        if i4 < i8
        then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
        else
          match approval with
          | none =>
            ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
          | some approval1 =>
            let b1 ←
              core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                approval1.record self.s.record.name
            if b1
            then ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
            else
              let i9 := alloc.vec.Vec.len self.lists
              if i9 >= signer.MOST_HELD
              then
                ok (core.result.Result.Err seed_engine.Abort.Order, self, out)
              else
                let i10 ← Slice.index_usize b 1#usize
                let count ← lift (UScalar.cast .Usize i10)
                let i11 ← 2#usize * count
                let i12 ← i11 + 1#usize
                let (names, «from», result) ←
                  signer.Signer.start_loop { start := 0#usize, «end» := i12 }
                    self.s.record.profile self.s.record.group self.s.record.tie
                    self.s.record.kid self.s.record.name self.s.table
                    self.s.layer self.s.me self.s.without self.salt self.drawn
                    self.live self.stock self.lists b approval1.signers
                    (alloc.vec.Vec.new view.Name) (alloc.vec.Vec.new Std.Usize)
                    (core.result.Result.Ok ())
                let cf ← core.result.Result.Insts.CoreOpsTry.branch result
                match cf with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let s := alloc.vec.Vec.deref names
                  let s1 := alloc.vec.Vec.deref «from»
                  let (r, self1, out1) ←
                    signer.Signer.open self approval1 s s1 out
                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
                  match cf1 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let i13 ← 20#usize * count
                    let i14 ← 12#usize + i13
                    ok (core.result.Result.Ok i14, self1, out1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r1 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Std.Usize (core.convert.FromSame seed_engine.Abort)
                        residual
                    ok (r1, self1, out1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Std.Usize (core.convert.FromSame seed_engine.Abort)
                      residual
                  ok (r, self, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::spend]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.spend_loop.body
  (short : Slice Std.U8) (kind : Std.U8) (self : signer.Signer) (l : Std.Usize)
  :
  Result (ControlFlow (signer.Signer × Std.Usize) (list.Lasting × (Option
    (Array Std.U8 64#usize)) × (alloc.vec.Vec Std.U8) × (Option ((Array Std.U8
    64#usize) × order.Order)) × (alloc.vec.Vec signer.Held) × (alloc.vec.Vec
    list.List)))
  := do
  let i := alloc.vec.Vec.len self.lists
  if l < i
  then
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists l
    let b ← signer.names l1 short kind
    if b
    then
      let self1 ← signer.Signer.close self l profile.LONGEST
      ok (cont (self1, l))
    else let l2 ← l + 1#usize
         ok (cont (self, l2))
  else
    ok (done (self.s, self.salt, self.drawn, self.live, self.stock,
      self.lists))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::spend]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.spend_loop
  (self : signer.Signer) (short : Slice Std.U8) (kind : Std.U8) (l : Std.Usize)
  :
  Result (list.Lasting × (Option (Array Std.U8 64#usize)) × (alloc.vec.Vec
    Std.U8) × (Option ((Array Std.U8 64#usize) × order.Order)) × (alloc.vec.Vec
    signer.Held) × (alloc.vec.Vec list.List))
  := do
  loop
    (fun (self1, l1) => signer.Signer.spend_loop.body short kind self1 l1)
    (self, l)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::spend]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.spend
  (self : signer.Signer) (short : Slice Std.U8) (kind : Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × signer.Signer)
  := do
  if kind > 3#u8
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let (l, o, v, o1, v1, v2) ←
      signer.Signer.spend_loop self short kind 0#usize
    let o2 ←
      signer.Signer.batch
        { s := l, salt := o, drawn := v, live := o1, stock := v1, lists := v2 }
        short
    match o2 with
    | none =>
      ok (core.result.Result.Ok 12#usize,
        { s := l, salt := o, drawn := v, live := o1, stock := v1, lists := v2 })
    | some b =>
      let (held, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          signer.Held) v1 b
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) short
          { start := 8#usize }
      let i ← signer.index s
      if kind = 3#u8
      then
        let v3 := index_mut_back held
        let (_, v4) ← alloc.vec.Vec.remove Global v3 b
        ok (core.result.Result.Ok 12#usize,
          { s := l, salt := o, drawn := v, live := o1, stock := v4, lists := v2
          })
      else
        let b1 ← signer.Held.free held kind i
        if b1
        then
          match kind with
          | 0#uscalar =>
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option list.Attempt)) held.attempts i
            let v3 := index_mut_back1 none
            let v4 := index_mut_back { held with attempts := v3 }
            ok (core.result.Result.Ok 12#usize,
              {
                s := l,
                salt := o,
                drawn := v,
                live := o1,
                stock := v4,
                lists := v2
              })
          | 1#uscalar =>
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                Bool) held.kits i
            let v3 := index_mut_back1 false
            let v4 := index_mut_back { held with kits := v3 }
            ok (core.result.Result.Ok 12#usize,
              {
                s := l,
                salt := o,
                drawn := v,
                live := o1,
                stock := v4,
                lists := v2
              })
          | _ =>
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option (alloc.vec.Vec Std.U8))) held.coins i
            let v3 := index_mut_back1 none
            let v4 := index_mut_back { held with coins := v3 }
            ok (core.result.Result.Ok 12#usize,
              {
                s := l,
                salt := o,
                drawn := v,
                live := o1,
                stock := v4,
                lists := v2
              })
        else
          let v3 := index_mut_back held
          ok (core.result.Result.Ok 12#usize,
            {
              s := l,
              salt := o,
              drawn := v,
              live := o1,
              stock := v3,
              lists := v2
            })

/-- [outside_tables::signer::{outside_tables::signer::Signer}::find]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.find_loop.body
  (v : alloc.vec.Vec list.List) (short : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let b := core.option.Option.is_none out
    if b
    then
      let l1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v
          l
      let a ← view.Name.short l1.coin
      let b1 ←
        Array.Insts.CoreCmpPartialEqSlice.eq core.cmp.PartialEqU8 a short
      if b1
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::find]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.find_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (short : Slice Std.U8) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => signer.Signer.find_loop.body v short iter1 out1)
    (iter, out)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::find]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.find
  (self : signer.Signer) (short : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.lists
  signer.Signer.find_loop { start := 0#usize, «end» := i } self.lists short
    none

/-- [outside_tables::signer::{outside_tables::signer::Signer}::entry]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.entry
  (self : signer.Signer) (approval : Option signer.Approval) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × signer.Signer ×
    (Option signer.Approval) × (alloc.vec.Vec Std.U8))
  := do
  let i ← Slice.index_usize b 0#usize
  if i = view.LIST
  then
    let (o, approval1) := core.option.Option.take approval
    let (r, self1, out1) ← signer.Signer.start self o b out
    ok (r, self1, approval1, out1)
  else
    let i1 := Slice.len b
    if i1 < 12#usize
    then
      ok (core.result.Result.Err seed_engine.Abort.Malformed, self, approval,
        out)
    else
      let i2 ← Slice.index_usize b 0#usize
      if i2 > view.SPEND
      then
        ok (core.result.Result.Err seed_engine.Abort.Malformed, self, approval,
          out)
      else
        let i3 ← Slice.index_usize b 0#usize
        if i3 = view.SPEND
        then
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 1#usize, «end» := 11#usize }
          let i4 ← Slice.index_usize b 11#usize
          let (r, self1) ← signer.Signer.spend self s i4
          ok (r, self1, approval, out)
        else
          let i4 ← Slice.index_usize b 0#usize
          let i5 ← signer.told_bytes self.s.record.profile i4
          let len ← 12#usize + i5
          let i6 ← Slice.index_usize b 11#usize
          let i7 ← lift (UScalar.cast .Usize i6)
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 1#usize, «end» := 11#usize }
          let o ← signer.Signer.find self s
          match o with
          | none =>
            let i8 ← Slice.index_usize b 0#usize
            let idle : Bool ←
              if i8 = view.SHOW
              then let i9 := Slice.len b
                   ok (i9 >= len)
              else
                do
                let i9 ← Slice.index_usize b 0#usize
                if i9 = view.CLOSE
                then let i10 := Slice.len b
                     ok (i10 >= len)
                else ok false
            if idle
            then ok (core.result.Result.Ok len, self, approval, out)
            else
              ok (core.result.Result.Err seed_engine.Abort.Order, self,
                approval, out)
          | some l =>
            let (l1, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                list.List) self.lists l
            let («end», l2, out1) ← signer.step l1 self.s b len out
            let b1 ← core.result.Result.is_err «end»
            let (self1, out2) ←
              if b1
              then
                do
                let i8 ← rule.PASSED
                let b2 ← list.Lasting.holds self.s i8
                if b2
                then
                  let v := index_mut_back l2
                  let self2 ←
                    signer.Signer.close { self with lists := v } l
                      profile.LONGEST
                  ok (self2, out1)
                else
                  let i9 ← Slice.index_usize b 0#usize
                  if i9 = view.CLOSE
                  then
                    let v := index_mut_back l2
                    let self2 ←
                      signer.Signer.close { self with lists := v } l
                        profile.LONGEST
                    ok (self2, out1)
                  else
                    let i10 ← Slice.index_usize b 0#usize
                    if i10 = view.SHOW
                    then
                      let i11 ← Slice.index_usize b 12#usize
                      let s1 ←
                        if i11 = 1#u8
                        then
                          do
                          let v := index_mut_back l2
                          let i12 ← i7 + 1#usize
                          signer.Signer.close { self with lists := v } l i12
                        else
                          let v := index_mut_back l2
                          ok { self with lists := v }
                      ok (s1, out1)
                    else
                      let v := index_mut_back l2
                      ok ({ self with lists := v }, out1)
              else
                do
                let i8 ← Slice.index_usize b 0#usize
                if i8 = view.CLOSE
                then
                  let v := index_mut_back l2
                  let self2 ←
                    signer.Signer.close { self with lists := v } l
                      profile.LONGEST
                  ok (self2, out1)
                else
                  let i9 ← Slice.index_usize b 0#usize
                  if i9 = view.SHOW
                  then
                    let i10 ← Slice.index_usize b 12#usize
                    let s1 ←
                      if i10 = 1#u8
                      then
                        do
                        let v := index_mut_back l2
                        let i11 ← i7 + 1#usize
                        signer.Signer.close { self with lists := v } l i11
                      else
                        let v := index_mut_back l2
                        ok { self with lists := v }
                    ok (s1, out1)
                  else
                    let v := index_mut_back l2
                    ok ({ self with lists := v }, out1)
            let cf ← core.result.Result.Insts.CoreOpsTry.branch «end»
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok len, self1, approval, out2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Std.Usize (core.convert.FromSame seed_engine.Abort) residual
              ok (r, self1, approval, out2)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::sign]: loop body 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop_body]
def _root_.outside_tables.signer.Signer.sign_loop.body
  (message : Slice Std.U8) (self : signer.Signer)
  (approval : Option signer.Approval)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) («end» : core.result.Result Std.Usize seed_engine.Abort)
  (opened : Option view.Name) :
  Result (ControlFlow (signer.Signer × (Option signer.Approval) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × Std.Usize × Std.Usize ×
    (core.result.Result Std.Usize seed_engine.Abort) × (Option view.Name))
    (signer.Signer × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    (core.result.Result Std.Usize seed_engine.Abort) × (Option view.Name)))
  := do
  let b ← core.result.Result.is_ok «end»
  if b
  then
    let i := Slice.len message
    if «at» < i
    then
      let count1 ← count + 1#usize
      let (self1, approval1, out1, end1) ←
        if count1 > signer.MOST_ENTRIES
        then
          ok (self, approval, out, core.result.Result.Err
            seed_engine.Abort.Malformed)
        else
          do
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
              { start := «at» }
          let (v, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) out
          let (end2, self2, approval2, v1) ←
            signer.Signer.entry self approval s v
          let out2 := deref_mut_back v1
          ok (self2, approval2, out2, end2)
      let b1 ← core.result.Result.is_ok end1
      let (self2, opened1) ←
        if b1
        then
          do
          let i1 ← Slice.index_usize message «at»
          if i1 = view.LIST
          then
            let i2 := alloc.vec.Vec.len self1.lists
            let i3 ← i2 - 1#usize
            let l ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                list.List) self1.lists i3
            ok (self1, some l.coin)
          else ok (self1, opened)
        else ok (self1, opened)
      let i1 ← core.result.Result.unwrap_or end1 0#usize
      let at1 ← «at» + i1
      ok (cont (self2, approval1, out1, at1, count1, end1, opened1))
    else ok (done (self, out, «end», opened))
  else ok (done (self, out, «end», opened))

/-- [outside_tables::signer::{outside_tables::signer::Signer}::sign]: loop 0:
    Source: 'outside-tables/src/signer.rs' -/
@[rust_loop]
def _root_.outside_tables.signer.Signer.sign_loop
  (self : signer.Signer) (approval : Option signer.Approval)
  (message : Slice Std.U8) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) (count : Std.Usize)
  («end» : core.result.Result Std.Usize seed_engine.Abort)
  (opened : Option view.Name) :
  Result (signer.Signer × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    (core.result.Result Std.Usize seed_engine.Abort) × (Option view.Name))
  := do
  loop
    (fun (self1, approval1, out1, at1, count1, end1, opened1) =>
      signer.Signer.sign_loop.body message self1 approval1 out1 at1 count1 end1
      opened1)
    (self, approval, out, «at», count, «end», opened)

/-- [outside_tables::signer::{outside_tables::signer::Signer}::sign]:
    Source: 'outside-tables/src/signer.rs' -/
def _root_.outside_tables.signer.Signer.sign
  (self : signer.Signer) (approval : Option signer.Approval)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    signer.Signer)
  := do
  let i ← seed_engine.wire.bytes 1280#usize 23#usize
  let i1 ← i + 20#usize
  let i2 := Slice.len message
  let i3 ← i2 / 12#usize
  let i4 ← i3 + 1#usize
  let i5 ←
    core.cmp.Ord.min.trait_default core.cmp.OrdUsize signer.MOST_ENTRIES i4
  let room ← i1 * i5
  let v := alloc.vec.Vec.with_capacity Std.U8 room
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (self1, out1, «end», opened) ←
    signer.Signer.sign_loop self approval message out 0#usize 0#usize
      (core.result.Result.Ok 0#usize) none
  let i6 := alloc.vec.Vec.len self1.lists
  let last ← lift (core.num.Usize.wrapping_sub i6 1#usize)
  let b ← core.result.Result.is_err «end»
  let self2 ←
    if b
    then
      let b1 := core.option.Option.is_some opened
      if b1
      then
        if last < signer.MOST_HELD
        then
          do
          let l ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              list.List) self1.lists last
          let b2 ←
            core.option.Option.Insts.CoreCmpPartialEqOption.eq
              view.Name.Insts.CoreCmpPartialEqName (some l.coin) opened
          if b2
          then signer.Signer.close self1 last profile.LONGEST
          else ok self1
        else ok self1
      else ok self1
    else ok self1
  let self3 ← signer.Signer.sweep self2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch «end»
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let s := alloc.vec.Vec.deref v1
    ct.open_slice core.marker.CopyU8 s
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    ok (core.result.Result.Ok v3, self3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r, self3)

end outside_tables
