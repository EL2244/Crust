-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineSupply.Types
import Rust.LargeEngineSupply.Funs.Supply
import Rust.LargeEngineSupply.Funs.Wedge
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::supply::on_groups]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.on_groups_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (me : Std.Usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cover : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Clause0_Word)) (base.Planes B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cover)
  | some c =>
    let i ← me * w
    let i1 ← i + c
    let (s, plane_mut_back) ←
      base.Planes.plane_mut baseHeldInst.BaseInst cover i1
    let t ←
      baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let s1 ←
      core.slice.Slice.fill
        baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
        s t
    let cover1 := plane_mut_back s1
    ok (cont (iter1, cover1))

/-- [large_engine::supply::on_groups]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.on_groups_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (w : Std.Usize) (cover : base.Planes B Clause0_Clause0_Word)
  :
  Result (base.Planes B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, cover1) => supply.on_groups_loop0.body baseHeldInst me w iter1
      cover1)
    (iter, cover)

/-- [large_engine::supply::on_groups]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.on_groups_loop1.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (me : Std.Usize) (terms : points.Terms)
  (unknowns : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (drafts : supply.Dealt B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (supply.Dealt B
    Clause0_Clause0_Word)) (supply.Dealt B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done drafts)
  | some c =>
    let s ← base.Planes.plane baseHeldInst.BaseInst unknowns c
    let drafts1 ← supply.Dealt.add baseHeldInst.BaseInst drafts terms me c s
    ok (cont (iter1, drafts1))

/-- [large_engine::supply::on_groups]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.on_groups_loop1
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (terms : points.Terms)
  (unknowns : base.Planes B Clause0_Clause0_Word)
  (drafts : supply.Dealt B Clause0_Clause0_Word) :
  Result (supply.Dealt B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, drafts1) => supply.on_groups_loop1.body baseHeldInst me terms
      unknowns iter1 drafts1)
    (iter, drafts)

/-- [large_engine::supply::on_groups]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.on_groups
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (p : (points.Terms × Std.Usize))
  (streams : supply.Streams) (p1 : (program.Code × (Std.Usize × Std.Usize)))
  (p2 : (supply.Kind × (supply.Dealt B Clause0_Clause0_Word)))
  (out : text.Text) (without : Std.U64) :
  Result ((alloc.vec.Vec base.Data) × supply.Streams × text.Text)
  := do
  let (terms, me) := p
  let (code, count) := p1
  let (kind, _) := p2
  let r ← baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut streams.groups)
  let (slots, s1, wire, out1) ← wedge.deal baseHeldInst.BaseInst p s p2 out
  let r1 ← baseHeldInst.BaseInst.RING
  let i ← points.Terms.values terms r1
  let i1 ← supply.Dealt.words baseHeldInst.BaseInst wire
  let unknowns ← base.Planes.new baseHeldInst.BaseInst i i1
  let all := alloc.vec.Vec.with_capacity base.Data 2#usize
  let p3 ← supply.Dealt.mix baseHeldInst.BaseInst wire terms without
  let d ← baseHeldInst.hold p3
  let all1 ← alloc.vec.Vec.push all d
  match code with
  | program.Code.Source _ _ =>
    let (v, out2) ←
      match slots with
      | none => let v1 := deref_mut_back s1
                ok (v1, out1)
      | some slots1 =>
        do
        let (_, out3) ←
          wedge.list baseHeldInst.BaseInst p (kind, slots1) none out1
        let v1 := deref_mut_back s1
        ok (v1, out3)
    ok (all1, { streams with groups := v }, out2)
  | program.Code.Gate _ =>
    let v := deref_mut_back s1
    let ((cover, drafts), streams1) ←
      supply.Streams.read baseHeldInst.BaseInst { streams with groups := v }
        terms me count
    match slots with
    | none =>
      let p4 ← supply.Dealt.mix baseHeldInst.BaseInst drafts terms without
      let d1 ← baseHeldInst.hold p4
      let all2 ← alloc.vec.Vec.push all1 d1
      ok (all2, streams1, out1)
    | some slots1 =>
      let i2 ← me * w
      let own ← base.Planes.rows baseHeldInst.BaseInst cover i2 w
      let cover1 ←
        supply.on_groups_loop0 baseHeldInst { start := 0#usize, «end» := w } me
          w cover
      let v1 ← supply.all_weights baseHeldInst.BaseInst terms
      let s2 := alloc.vec.Vec.deref v1
      let m ← supply.reader baseHeldInst.BaseInst terms s2
      let values ← base.Matrix.times baseHeldInst.BaseInst m cover1
      let (unknowns1, out2) ←
        wedge.list baseHeldInst.BaseInst p (kind, slots1) (some (values, own))
          out1
      let drafts1 ←
        supply.on_groups_loop1 baseHeldInst { start := 0#usize, «end» := w } me
          terms unknowns1 drafts
      let p4 ← supply.Dealt.mix baseHeldInst.BaseInst drafts1 terms without
      let d1 ← baseHeldInst.hold p4
      let all2 ← alloc.vec.Vec.push all1 d1
      ok (all2, streams1, out2)
  | program.Code.Zero _ _ =>
    let (v, out2) ←
      match slots with
      | none => let v1 := deref_mut_back s1
                ok (v1, out1)
      | some slots1 =>
        do
        let (_, out3) ←
          wedge.list baseHeldInst.BaseInst p (kind, slots1) none out1
        let v1 := deref_mut_back s1
        ok (v1, out3)
    ok (all1, { streams with groups := v }, out2)
  | program.Code.Lift _ =>
    let (v, out2, unknowns1) ←
      match slots with
      | none => let v1 := deref_mut_back s1
                ok (v1, out1, unknowns)
      | some slots1 =>
        do
        let (unknowns2, out3) ←
          wedge.list baseHeldInst.BaseInst p (kind, slots1) none out1
        let v1 := deref_mut_back s1
        ok (v1, out3, unknowns2)
    let (second, streams1) ←
      supply.Streams.read base.Bit.Insts.Large_engineBaseBaseU64
        { streams with groups := v } terms me count
    let values ← supply.parity baseHeldInst.BaseInst unknowns1
    let ((p4, _), out3) ←
      supply.list base.Bit.Insts.Large_engineBaseBaseU64 terms me second
        (supply.Kind.Zero false, some values) out2 without
    let all2 ← alloc.vec.Vec.push all1 (base.Data.Bit p4)
    ok (all2, streams1, out3)

/-- [large_engine::supply::on_pairs]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.on_pairs_loop0.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (me : Std.Usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (first : ((base.Planes B Clause0_Clause0_Word) × (supply.Dealt B
  Clause0_Clause0_Word))) (cover : base.Planes B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ((base.Planes B
    Clause0_Clause0_Word) × (supply.Dealt B Clause0_Clause0_Word)) ×
    (base.Planes B Clause0_Clause0_Word)) (((base.Planes B
    Clause0_Clause0_Word) × (supply.Dealt B Clause0_Clause0_Word)) ×
    (base.Planes B Clause0_Clause0_Word)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, cover))
  | some c =>
    let (p, d) := first
    let i ← me * w
    let i1 ← i + c
    let (s, plane_mut_back) ← base.Planes.plane_mut baseHeldInst.BaseInst p i1
    let i2 ← me * w
    let i3 ← i2 + c
    let s1 ← base.Planes.plane baseHeldInst.BaseInst cover i3
    let s2 ←
      core.slice.Slice.copy_from_slice
        baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst s
        s1
    let i4 ← me * w
    let i5 ← i4 + c
    let (s3, plane_mut_back1) ←
      base.Planes.plane_mut baseHeldInst.BaseInst cover i5
    let t ←
      baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let s4 ←
      core.slice.Slice.fill
        baseHeldInst.BaseInst.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst
        s3 t
    let cover1 := plane_mut_back1 s4
    let p1 := plane_mut_back s2
    ok (cont (iter1, (p1, d), cover1))

/-- [large_engine::supply::on_pairs]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.on_pairs_loop0
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (w : Std.Usize)
  (first : ((base.Planes B Clause0_Clause0_Word) × (supply.Dealt B
  Clause0_Clause0_Word))) (cover : base.Planes B Clause0_Clause0_Word) :
  Result (((base.Planes B Clause0_Clause0_Word) × (supply.Dealt B
    Clause0_Clause0_Word)) × (base.Planes B Clause0_Clause0_Word))
  := do
  loop
    (fun (iter1, first1, cover1) => supply.on_pairs_loop0.body baseHeldInst me
      w iter1 first1 cover1)
    (iter, first, cover)

/-- [large_engine::supply::on_pairs]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.on_pairs_loop1.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (me : Std.Usize) (terms : points.Terms)
  (own : base.Planes B Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (drafts : supply.Dealt B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (supply.Dealt B
    Clause0_Clause0_Word)) (supply.Dealt B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done drafts)
  | some c =>
    let s ← base.Planes.plane baseHeldInst.BaseInst own c
    let drafts1 ← supply.Dealt.add baseHeldInst.BaseInst drafts terms me c s
    ok (cont (iter1, drafts1))

/-- [large_engine::supply::on_pairs]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.on_pairs_loop1
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (terms : points.Terms)
  (drafts : supply.Dealt B Clause0_Clause0_Word)
  (own : base.Planes B Clause0_Clause0_Word) :
  Result (supply.Dealt B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, drafts1) => supply.on_pairs_loop1.body baseHeldInst me terms
      own iter1 drafts1)
    (iter, drafts)

/-- [large_engine::supply::on_pairs]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.on_pairs
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (p : (points.Terms × Std.Usize))
  (streams : supply.Streams) (p1 : (program.Code × (Std.Usize × Std.Usize)))
  (out : text.Text) (without : Std.U64) :
  Result ((alloc.vec.Vec base.Data) × supply.Streams × text.Text)
  := do
  let (terms, me) := p
  let (code, count) := p1
  let r ← baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let (first, streams1) ←
    supply.Streams.read baseHeldInst.BaseInst streams terms me count
  match code with
  | program.Code.Source _ shape =>
    let ((p2, _), out1) ←
      supply.list baseHeldInst.BaseInst terms me first (supply.Kind.Wire shape,
        none) out without
    let d ← baseHeldInst.hold p2
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ d ] : Array base.Data
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (ret, streams1, out1)
  | program.Code.Gate _ =>
    let ((cover, drafts), streams2) ←
      supply.Streams.read baseHeldInst.BaseInst streams1 terms me count
    let (first1, cover1) ←
      supply.on_pairs_loop0 baseHeldInst { start := 0#usize, «end» := w } me w
        first cover
    let v ← supply.all_weights baseHeldInst.BaseInst terms
    let s := alloc.vec.Vec.deref v
    let m ← supply.reader baseHeldInst.BaseInst terms s
    let values ← base.Matrix.times baseHeldInst.BaseInst m cover1
    let ((wire, own), out1) ←
      supply.list baseHeldInst.BaseInst terms me first1 (supply.Kind.Gate, some
        values) out without
    let b ← supply.Dealt.deals baseHeldInst.BaseInst drafts terms me
    let i ← if b
            then ok w
            else ok 0#usize
    let drafts1 ←
      supply.on_pairs_loop1 baseHeldInst { start := 0#usize, «end» := i } me
        terms drafts own
    let d ← baseHeldInst.hold wire
    let p2 ← supply.Dealt.mix baseHeldInst.BaseInst drafts1 terms without
    let d1 ← baseHeldInst.hold p2
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ d, d1 ] : Array base.Data
        2#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (ret, streams2, out1)
  | program.Code.Zero _ whole =>
    let ((p2, _), out1) ←
      supply.list baseHeldInst.BaseInst terms me first (supply.Kind.Zero whole,
        none) out without
    let d ← baseHeldInst.hold p2
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ d ] : Array base.Data
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (ret, streams1, out1)
  | program.Code.Lift _ =>
    let ((wire, values), out1) ←
      supply.list baseHeldInst.BaseInst terms me first (supply.Kind.Wire
        program.Shape.Lanes, none) out without
    let (second, streams2) ←
      supply.Streams.read base.Bit.Insts.Large_engineBaseBaseU64 streams1 terms
        me count
    let p2 ← supply.parity baseHeldInst.BaseInst values
    let ((cover, _), out2) ←
      supply.list base.Bit.Insts.Large_engineBaseBaseU64 terms me second
        (supply.Kind.Zero false, some p2) out1 without
    let d ← baseHeldInst.hold wire
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ d, base.Data.Bit cover ] :
        Array base.Data 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (ret, streams2, out2)

/-- [large_engine::supply::deal_on]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.deal_on
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (terms : points.Terms) (me : Std.Usize)
  (streams : supply.Streams) (p : (program.Code × (Std.Usize × Std.Usize)))
  (out : text.Text) (without : Std.U64) :
  Result ((alloc.vec.Vec base.Data) × supply.Streams × text.Text)
  := do
  let (code, count) := p
  let r ← baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let v ← supply.parts code
  let (_, o) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (base.Ring ×
      (Option supply.Kind))) v 0#usize
  let kind ← lift (core.option.Option.unwrap_or o supply.Kind.Gate)
  let wire ← supply.Dealt.new baseHeldInst.BaseInst terms w count
  let b ← alloc.vec.Vec.is_empty Global streams.groups
  if b
  then supply.on_pairs baseHeldInst (terms, me) streams p out without
  else
    let r1 ← baseHeldInst.BaseInst.RING
    let b1 ←
      core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing
        r1 base.Ring.Huge
    if b1
    then
      let i ← supply.Dealt.words baseHeldInst.BaseInst wire
      let b2 ← wedge.serves terms kind i
      if b2
      then
        supply.on_groups baseHeldInst (terms, me) streams p (kind, wire) out
          without
      else supply.on_pairs baseHeldInst (terms, me) streams p out without
    else supply.on_pairs baseHeldInst (terms, me) streams p out without

/-- [large_engine::supply::deal]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.deal
  (terms : points.Terms) (me : Std.Usize) (streams : supply.Streams)
  (pool : (program.Code × (Std.Usize × Std.Usize))) (out : text.Text)
  (without : Std.U64) :
  Result ((alloc.vec.Vec base.Data) × supply.Streams × text.Text)
  := do
  let (c, _) := pool
  let r ← supply.ring c
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Huge
  if b
  then
    supply.deal_on base.Huge.Insts.Large_engineBaseHeldU128 terms me streams
      pool out without
  else
    let r1 ← supply.ring c
    match r1 with
    | base.Ring.Bit =>
      supply.deal_on base.Bit.Insts.Large_engineBaseHeldU64 terms me streams
        pool out without
    | base.Ring.Small =>
      supply.deal_on base.Small.Insts.Large_engineBaseHeldU32 terms me streams
        pool out without
    | base.Ring.Wide =>
      supply.deal_on base.Wide.Insts.Large_engineBaseHeldU64 terms me streams
        pool out without
    | base.Ring.Q =>
      supply.deal_on base.Q.Insts.Large_engineBaseHeldU32 terms me streams pool
        out without
    | base.Ring.Huge =>
      supply.deal_on base.Wide.Insts.Large_engineBaseHeldU64 terms me streams
        pool out without

/-- [large_engine::supply::{large_engine::supply::Merge<B, Clause0_Clause0_Word>}::new]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Merge.new
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (terms : points.Terms) (kind : supply.Kind)
  (count : (Std.Usize × Std.Usize)) (groups1 : Bool) :
  Result (supply.Merge B Clause0_Clause0_Word)
  := do
  let (terms1, kind1, read) ←
    match kind with
    | supply.Kind.Wire _ => ok (terms, kind, none)
    | supply.Kind.Aimed _ => ok (terms, kind, none)
    | supply.Kind.Zero b =>
      do
      let (t, m) ←
        if b
        then
          do
          let v ← supply.all_weights baseHeldInst.BaseInst terms
          let s := alloc.vec.Vec.deref v
          let m1 ← points.expand baseHeldInst.BaseInst s terms.n
          ok (terms, m1)
        else
          do
          let v ← supply.all_weights baseHeldInst.BaseInst terms
          let s := alloc.vec.Vec.deref v
          let m1 ← supply.reader baseHeldInst.BaseInst terms s
          ok (terms, m1)
      ok (t, kind, some m)
    | supply.Kind.Gate => ok (terms, supply.Kind.Gate, none)
  let r ← baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let (count1, wedge1) ←
    if groups1
    then
      do
      let r1 ← baseHeldInst.BaseInst.RING
      let b ←
        core.cmp.PartialEq.ne.trait_default
          base.Ring.Insts.CoreCmpPartialEqRing r1 base.Ring.Huge
      if b
      then
        let (i, _) := count
        let r2 ← baseHeldInst.BaseInst.RING
        let i1 ← supply.groups terms1 r2 i
        let i2 ← w * i1
        let wedge2 ← wedge.serves terms1 kind1 i2
        ok (count, wedge2)
      else ok (count, false)
    else ok (count, false)
  let i ← if wedge1
          then supply.Kind.slots kind1 terms1
          else ok 0#usize
  let points1 ← terms1.n + i
  let (read1, columns) ←
    match read with
    | none => do
              let columns1 ← points1 * w
              ok (none, columns1)
    | some read2 => ok (read, read2.rows)
  let d ← supply.Dealt.new baseHeldInst.BaseInst terms1 columns count1
  ok { kind := kind1, read := read1, wedge := wedge1, dealt := d }

/-- [large_engine::supply::{large_engine::supply::Merge<B, Clause0_Clause0_Word>}::take]: loop body 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Merge.take_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (w : Std.Usize) (k : supply.Kind)
  (i4 : Std.Usize) (i5 : Std.Usize) (v : alloc.vec.Vec (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some k1 =>
    let i6 ← k1 / w
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i6
    let i8 ← k1 % w
    let i9 ← i7 >>> i8
    let i10 ← lift (i9 &&& 1#u8)
    if i10 = 1#u8
    then
      let i11 ← k1 / w
      let i12 ← i5 + i11
      let i13 ←
        supply.Frame.holder
          { kind := k, start := i4, free := i5, extra := v, left := v1 }
          { n := i, f := i1, slots := i2, base := i3, numbers := a } i12
      let i14 ← i13 * w
      let i15 ← k1 % w
      let i16 ← i14 + i15
      let columns1 ← alloc.vec.Vec.push columns i16
      ok (cont (iter1, columns1))
    else ok (cont (iter1, columns))

/-- [large_engine::supply::{large_engine::supply::Merge<B, Clause0_Clause0_Word>}::take]: loop 0:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Merge.take_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (w : Std.Usize) (k : supply.Kind) (i4 : Std.Usize) (i5 : Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (v1 : alloc.vec.Vec Std.U8)
  (columns : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, columns1) => supply.Merge.take_loop0.body i i1 i2 i3 a w k i4
      i5 v v1 iter1 columns1)
    (iter, columns)

/-- [large_engine::supply::{large_engine::supply::Merge<B, Clause0_Clause0_Word>}::take]: loop body 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop_body]
def _root_.large_engine.supply.Merge.take_loop1.body
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.U8 256#usize) (p : Std.Usize)
  (columns : alloc.vec.Vec Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (d : supply.Dealt B Clause0_Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (supply.Dealt B
    Clause0_Clause0_Word)) (supply.Dealt B Clause0_Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some k =>
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        columns k
    let s ←
      base.Planes.plane baseHeldInst.BaseInst
        { planes := i4, count := i5, data := v } k
    let d1 ←
      supply.Dealt.add baseHeldInst.BaseInst d
        { n := i, f := i1, slots := i2, base := i3, numbers := a } p i6 s
    ok (cont (iter1, d1))

/-- [large_engine::supply::{large_engine::supply::Merge<B, Clause0_Clause0_Word>}::take]: loop 1:
    Source: 'large-engine/src/supply.rs' -/
@[rust_loop]
def _root_.large_engine.supply.Merge.take_loop1
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (iter : core.ops.range.Range Std.Usize)
  (d : supply.Dealt B Clause0_Clause0_Word) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (p : Std.Usize) (columns : alloc.vec.Vec Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (v : alloc.vec.Vec Clause0_Clause0_Word) :
  Result (supply.Dealt B Clause0_Clause0_Word)
  := do
  loop
    (fun (iter1, d1) => supply.Merge.take_loop1.body baseHeldInst i i1 i2 i3 a
      p columns i4 i5 v iter1 d1)
    (iter, d)

/-- [large_engine::supply::{large_engine::supply::Merge<B, Clause0_Clause0_Word>}::take]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Merge.take
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : supply.Merge B Clause0_Clause0_Word)
  (terms : points.Terms) (p : Std.Usize) (text1 : text.Text) :
  Result ((core.result.Result Unit seed_engine.Abort) × (supply.Merge B
    Clause0_Clause0_Word) × text.Text)
  := do
  let b ← supply.Dealt.deals baseHeldInst.BaseInst self.dealt terms p
  if b
  then
    if self.wedge
    then
      let i ← supply.Dealt.words baseHeldInst.BaseInst self.dealt
      let (r, text2) ←
        wedge.take baseHeldInst.BaseInst terms (self.kind, p, i) text1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let d ←
          supply.Dealt.add_all baseHeldInst.BaseInst self.dealt terms p val
        ok (core.result.Result.Ok (), { self with dealt := d }, text2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self, text2)
    else
      let r ← baseHeldInst.BaseInst.RING
      let w ← base.Ring.planes r
      let i ← p + 1#usize
      let i1 ← i % terms.n
      let r1 ← baseHeldInst.BaseInst.RING
      let frame ← supply.Frame.new terms r1 self.kind i1
      let i2 := alloc.vec.Vec.len frame.left
      let i3 ← i2 - 1#usize
      let i4 ← i3 * w
      let columns ←
        supply.Merge.take_loop0 { start := 0#usize, «end» := i4 } terms.n
          terms.f terms.slots terms.base terms.numbers w frame.kind frame.start
          frame.free frame.extra frame.left (alloc.vec.Vec.new Std.Usize)
      let i5 := alloc.vec.Vec.len columns
      let i6 ← w * self.dealt.groups
      let r2 ← baseHeldInst.BaseInst.RING
      let i7 ← base.Ring.bits r2
      let (r3, text2) ← text.Text.take_all baseHeldInst.BaseInst text1 i5 i6 i7
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match self.read with
        | none =>
          let d ←
            supply.Merge.take_loop1 baseHeldInst
              { start := 0#usize, «end» := val.planes } self.dealt terms.n
              terms.f terms.slots terms.base terms.numbers p columns 
              val.planes val.count val.data
          ok (core.result.Result.Ok (), { self with dealt := d }, text2)
        | some read =>
          let s := alloc.vec.Vec.deref columns
          let m ← supply.chosen_columns read s
          let p1 ← base.Matrix.times baseHeldInst.BaseInst m val
          let d ←
            supply.Dealt.add_all baseHeldInst.BaseInst self.dealt terms p p1
          ok (core.result.Result.Ok (), { self with dealt := d }, text2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r4, self, text2)
  else ok (core.result.Result.Ok (), self, text1)

/-- [large_engine::supply::{large_engine::supply::Merge<B, Clause0_Clause0_Word>}::end]:
    Source: 'large-engine/src/supply.rs' -/
def _root_.large_engine.supply.Merge.end
  {B : Type} {Clause0_Clause0_Word : Type} (baseHeldInst : base.Held B
  Clause0_Clause0_Word) (self : supply.Merge B Clause0_Clause0_Word)
  (terms : points.Terms) (without : Std.U64) :
  Result base.Data
  := do
  let r ← baseHeldInst.BaseInst.RING
  let w ← base.Ring.planes r
  let all ← supply.Dealt.mix baseHeldInst.BaseInst self.dealt terms without
  if self.wedge
  then
    let i ← supply.Kind.slots self.kind terms
    let whole ←
      if i = 1#usize
      then ok program.Shape.OneWhole
      else ok program.Shape.Whole
    let i1 ← terms.n * w
    let out ← base.Planes.rows baseHeldInst.BaseInst all 0#usize i1
    let i2 ← terms.f * w
    let i3 ← base.Planes.words baseHeldInst.BaseInst all
    let free ← i2 * i3
    let i4 ← terms.n * w
    let i5 ← terms.n * w
    let i6 ← all.planes - i5
    let slots ← base.Planes.rows baseHeldInst.BaseInst all i4 i6
    let f ←
      supply.Fit.new baseHeldInst.BaseInst terms (supply.Kind.Aimed whole)
        0#usize
    let moved ← base.Matrix.times baseHeldInst.BaseInst f.from_values slots
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Clause0_Clause0_Word) out.data { start := free }
    let s1 := alloc.vec.Vec.deref moved.data
    let s2 ← baseHeldInst.BaseInst.add_scaled s s1 1#u64
    let v := index_mut_back s2
    baseHeldInst.hold { out with data := v }
  else baseHeldInst.hold all

end large_engine
