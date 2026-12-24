-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Audit
import Rust.FrazilRobust.Funs.Batch
import Rust.FrazilRobust.Funs.Case
import Rust.FrazilRobust.Funs.Commit
import Rust.FrazilRobust.Funs.CoreSrcOption
import Rust.FrazilRobust.Funs.Dead
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.Rule
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.Keep
import Rust.Std.Extra.SortUnstable
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::watch::{frazil_robust::watch::Inquiry}::whole]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Inquiry.whole (self : watch.Inquiry) : Result Bool := do
  let b := core.option.Option.is_some self.run
  if b
  then ok true
  else
    let i := alloc.vec.Vec.len self.shadows
    let i1 ← core.num.U32.count_ones self.provers
    let i2 ← lift (UScalar.cast .Usize i1)
    ok (i = i2)

/-- [frazil_robust::watch::{frazil_robust::watch::Inquiry}::last]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Inquiry.last
  (self : watch.Inquiry) (j : Std.Usize) :
  Result ((core.result.Result seed_engine.firm.account.sheet.Sheet
    seed_engine.Abort) × watch.Inquiry)
  := do
  match self.run with
  | none =>
    let (o, v) ← alloc.vec.Vec.pop Global self.shadows
    let r ← core.option.Option.ok_or o seed_engine.Abort.Order
    ok (r, { self with shadows := v })
  | some p =>
    let (relay, rows) := p
    let (r, rows1) ←
      case.Rows.sheet
        seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent rows j
        none relay
    ok (r, { self with run := (some (relay, rows1)) })

/-- [frazil_robust::watch::{frazil_robust::watch::Inquiry}::new]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Inquiry.new
  (provers : Std.U32) (ask : alloc.vec.Vec Std.U8) : Result watch.Inquiry := do
  ok
    {
      provers,
      ask,
      case := (alloc.vec.Vec.new Std.U8),
      beside := (alloc.vec.Vec.new Std.U8),
      shadows := (alloc.vec.Vec.new seed_engine.firm.account.sheet.Sheet),
      run := none
    }

/-- [frazil_robust::watch::{frazil_robust::watch::Inquiry}::add]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Inquiry.add
  (self : watch.Inquiry)
  (made : core.result.Result ((alloc.vec.Vec Std.U8) ×
  seed_engine.firm.account.sheet.Sheet) seed_engine.Abort) :
  Result (Bool × watch.Inquiry)
  := do
  match made with
  | core.result.Result.Ok p =>
    let (case1, shadow) := p
    let v ← alloc.vec.Vec.push self.shadows shadow
    ok (true, { self with case := case1, shadows := v })
  | core.result.Result.Err _ => ok (false, self)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::of]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.of
  (terms : seed_engine.keys.Terms) (source : items.Source)
  (stage : watch.Stage) (audited : Std.Usize) (coins : Array Std.U8 32#usize) :
  Result watch.Watch
  := do
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) coins
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  let v ← items.upto audited
  ok
    {
      source,
      terms,
      stage,
      coins := z,
      digest := a,
      last := a1,
      roots := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
      described := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
      shown := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
      kits := (alloc.vec.Vec.new items.Told),
      audited := v,
      opened := (alloc.vec.Vec.new (alloc.vec.Vec audit.Opening)),
      sums :=
        (alloc.vec.Vec.new
          (Option
          ((alloc.vec.Vec
          Std.U32)
          ×
          (alloc.vec.Vec
          Std.U16)))),
      without := 0#u64
    }

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::new]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.new
  (p : (frazil.key.Group × seed_engine.keys.Terms))
  (p1 : (Std.U32 × (Slice (Array Std.U8 64#usize))))
  (p2 : (items.Order × Std.Usize)) (coins : Array Std.U8 32#usize) :
  Result (core.result.Result (watch.Watch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (group, terms) := p
  let (preparers, salts) := p1
  let (order, audited) := p2
  let sizes : Bool ←
    if order.attempts = 0#usize
    then ok (audited = 0#usize)
    else if 0#usize < audited
         then ok (audited < order.attempts)
         else ok false
  let b ← items.Order.fits order
  if b
  then
    if sizes
    then
      if audited > audit.MOST
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let i := Slice.len salts
        let i1 ← core.num.U32.count_ones preparers
        let i2 ← lift (UScalar.cast .Usize i1)
        if i != i2
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let s ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
          let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
          let a ← seed_engine.hash.short coins (Rust.toStr "frazil-robust/late") s1
          let a1 ←
            ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a
          let body ← items.Order.encode { order with late := a1 }
          let salts1 ←
            alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
              core.clone.CloneU8) salts
          let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let b1 ←
            seed_engine.firm.tally.Birth.of
              {
                kid := group.kid,
                setup := group.setup,
                preparers,
                outsiders := 0#u32,
                body,
                salts := salts1
              } s2
          let r ← items.Source.new group b1
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let r1 ← batch.Layout.new group.profile terms val
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (layout, plan) := val1
              let r2 ← seed_engine.relay.Relay.new plan val.rid
              let w ←
                watch.Watch.of terms val (watch.Stage.Batch r2 layout false)
                  audited coins
              let v ←
                seed_engine.name.Request.encode
                  {
                    kid := group.kid,
                    setup := group.setup,
                    preparers,
                    outsiders := 0#u32,
                    body,
                    salts := salts1
                  }
              ok (core.result.Result.Ok (w, v))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (watch.Watch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                seed_engine.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (watch.Watch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_robust::watch::all_sums]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.all_sums_loop.body
  (p : frazil.profile.Profile) (message : Slice Std.U8) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec audit.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    audit.Sums)) (alloc.vec.Vec audit.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← each * i
    let i2 ← i + 1#usize
    let i3 ← each * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := i1, «end» := i3 }
    let r ← audit.Sums.take p s
    match r with
    | core.result.Result.Ok x =>
      let out1 ← alloc.vec.Vec.push out x
      ok (cont (iter1, out1))
    | core.result.Result.Err _ => ok (cont (iter1, out))

/-- [frazil_robust::watch::all_sums]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.all_sums_loop
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (message : Slice Std.U8) (each : Std.Usize) (out : alloc.vec.Vec audit.Sums)
  :
  Result (alloc.vec.Vec audit.Sums)
  := do
  loop
    (fun (iter1, out1) => watch.all_sums_loop.body p message each iter1 out1)
    (iter, out)

/-- [frazil_robust::watch::all_sums]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.all_sums
  (p : frazil.profile.Profile) (message : Slice Std.U8) (count : Std.Usize) :
  Result (alloc.vec.Vec audit.Sums)
  := do
  let each ← audit.Sums.bytes p
  watch.all_sums_loop { start := 0#usize, «end» := count } p message each
    (alloc.vec.Vec.new audit.Sums)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::on_message]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.on_message
  (self : watch.Watch) (p : (frazil.key.Group × Std.Usize))
  (p1 : ((Slice Std.U8) × (Slice Std.U8))) (message : Slice Std.U8) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) ×
    seed_engine.firm.account.sheet.Sheet) seed_engine.Abort)
  := do
  let (group, j) := p
  let (late, beside) := p1
  let b ← core.slice.Slice.is_empty late
  if b
  then
    let s := alloc.vec.Vec.deref self.audited
    let v ← audit.elements message
    let s1 := alloc.vec.Vec.deref v
    case.keys (group, self.terms, j) self.source s s1
  else
    let i := alloc.vec.Vec.len self.audited
    let sums ← watch.all_sums group.profile message i
    let s := alloc.vec.Vec.deref self.audited
    let s1 := alloc.vec.Vec.deref sums
    case.sums (group, self.terms, j) (self.source, self.last, late) (s, beside)
      s1

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::told]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.told_loop.body
  (self : watch.Watch) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.audited i
    let i2 := alloc.vec.Vec.len self.described
    if i1 < i2
    then
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.audited i
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.described i3
      let s := alloc.vec.Vec.deref v
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::told]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.told_loop
  (iter : core.ops.range.Range Std.Usize) (self : watch.Watch)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => watch.Watch.told_loop.body self iter1 out1)
    (iter, out)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::told]:
    Source: 'frazil-robust/src/watch.rs' -/
@[reducible]
def _root_.frazil_robust.watch.Watch.told
  (self : watch.Watch) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  watch.Watch.told_loop { start := 0#usize, «end» := count } self
    (alloc.vec.Vec.new Std.U8)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::misfit]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.misfit_loop.body
  (s : items.Source) (t : seed_engine.keys.Terms) (s1 : watch.Stage)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v3 : alloc.vec.Vec items.Told)
  (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec audit.Opening))
  (v6 : alloc.vec.Vec (Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
  Std.U16)))) (i : Std.U64) (group : frazil.key.Group) (late : Slice Std.U8)
  (messages : Slice (alloc.vec.Vec Std.U8)) (beside : alloc.vec.Vec Std.U8)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : watch.Inquiry) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × watch.Inquiry × Bool)
    (watch.Inquiry × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    if good
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all j
      let s2 := alloc.vec.Vec.deref beside
      let v7 ← Slice.index_usize messages j
      let s3 := alloc.vec.Vec.deref v7
      let r ←
        watch.Watch.on_message
          {
            source := s,
            terms := t,
            stage := s1,
            coins := z,
            digest := a,
            last := a1,
            roots := v,
            described := v1,
            shown := v2,
            kits := v3,
            audited := v4,
            opened := v5,
            sums := v6,
            without := i
          } (group, i1) (late, s2) s3
      let (good1, out1) ← watch.Inquiry.add out r
      ok (cont (iter1, out1, good1))
    else ok (cont (iter1, out, false))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::misfit]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.misfit_loop
  (iter : core.ops.range.Range Std.Usize) (s : items.Source)
  (t : seed_engine.keys.Terms) (s1 : watch.Stage)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v3 : alloc.vec.Vec items.Told)
  (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec audit.Opening))
  (v6 : alloc.vec.Vec (Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
  Std.U16)))) (i : Std.U64) (group : frazil.key.Group) (late : Slice Std.U8)
  (messages : Slice (alloc.vec.Vec Std.U8)) (out : watch.Inquiry)
  (beside : alloc.vec.Vec Std.U8) (all : alloc.vec.Vec Std.Usize) (good : Bool)
  :
  Result (watch.Inquiry × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => watch.Watch.misfit_loop.body s t s1 z a a1 v
      v1 v2 v3 v4 v5 v6 i group late messages beside all iter1 out1 good1)
    (iter, out, good)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::misfit]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.misfit
  (self : watch.Watch) (group : frazil.key.Group) (late : Slice Std.U8)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (watch.Next × watch.Watch)
  := do
  let provers ← items.Source.preparers self.source
  let keys ← core.slice.Slice.is_empty late
  let kind ← if keys
             then ok case.KEYS
             else ok case.AUDIT
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ kind ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let out ← watch.Inquiry.new provers ret
  let i ← if keys
          then ok 0#usize
          else ok (alloc.vec.Vec.len self.audited)
  let beside ← watch.Watch.told self i
  let all ← seed_engine.program.members provers
  let i1 := alloc.vec.Vec.len all
  let (out1, good) ←
    watch.Watch.misfit_loop { start := 0#usize, «end» := i1 } self.source
      self.terms self.stage self.coins self.digest self.last self.roots
      self.described self.shown self.kits self.audited self.opened self.sums
      self.without group late messages out beside all true
  if good
  then
    ok (watch.Next.Accounts (alloc.vec.Vec.new (Std.U8 × (alloc.vec.Vec
      (alloc.vec.Vec Std.U8)))) { out1 with beside }, self)
  else ok (watch.Next.End 0#u32 0#u32, self)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::liars]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.liars_loop.body
  (s : items.Source) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec audit.Opening)) (f : frazil.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : frazil.profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s1 : frazil.profile.Seeds)
  (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool) (g : frazil.sealed.Guards)
  (i9 : Std.U8) (keys : Slice seed_engine.k.K) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i10 =>
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i10
    let «at» ←
      commit.At.new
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
          seeds := s1,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } s i11
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        audit.Opening)) v1 i10
    let s2 := alloc.vec.Vec.deref v2
    let i12 ← each * i10
    let i13 ← i10 + 1#usize
    let i14 ← each * i13
    let s3 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.k.K) keys { start := i12, «end» := i14 }
    let i15 ← audit.false_keys «at» s2 s3
    let out1 ← lift (out ||| i15)
    ok (cont (iter1, out1))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::liars]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.liars_loop
  (iter : core.ops.range.Range Std.Usize) (s : items.Source)
  (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec audit.Opening)) (f : frazil.profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : frazil.profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s1 : frazil.profile.Seeds)
  (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool) (g : frazil.sealed.Guards)
  (i9 : Std.U8) (keys : Slice seed_engine.k.K) (each : Std.Usize)
  (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => watch.Watch.liars_loop.body s v v1 f i i1 i2 i3 a i4
      r i5 i6 b s1 i7 i8 b1 g i9 keys each iter1 out1)
    (iter, out)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::liars]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.liars
  (self : watch.Watch) (p : frazil.profile.Profile)
  (keys : Slice seed_engine.k.K) :
  Result Std.U32
  := do
  let i ← Array.index_usize p.panels 1#usize
  let i1 ← Array.index_usize p.panels 1#usize
  let i2 ← i1 + 1#usize
  let i3 ← i * i2
  let each ← i3 / 2#usize
  let i4 := alloc.vec.Vec.len self.audited
  watch.Watch.liars_loop { start := 0#usize, «end» := i4 } self.source
    self.audited self.opened p.form p.t p.n p.f p.slots p.panels p.digits 
    p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards
    p.levers keys each 0#u32

/-- [frazil_robust::watch::points]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.points_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (all : Slice Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.store.Data) («from» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.store.Data) × Std.U32) ((alloc.vec.Vec seed_engine.store.Data)
    × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «from»))
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    let i1 ← 32#usize * count
    if i = i1
    then
      let i2 ← Slice.index_usize all j
      let i3 ← 1#u32 <<< i2
      let from1 ← lift («from» ||| i3)
      let v1 ← Slice.index_usize messages j
      let s := alloc.vec.Vec.deref v1
      let v2 ← audit.elements s
      let out1 ← alloc.vec.Vec.push out (seed_engine.store.Data.K v2)
      ok (cont (iter1, out1, from1))
    else ok (cont (iter1, out, «from»))

/-- [frazil_robust::watch::points]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.points_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (all : Slice Std.Usize)
  (count : Std.Usize) (out : alloc.vec.Vec seed_engine.store.Data)
  («from» : Std.U32) :
  Result ((alloc.vec.Vec seed_engine.store.Data) × Std.U32)
  := do
  loop
    (fun (iter1, out1, from1) => watch.points_loop.body messages all count
      iter1 out1 from1)
    (iter, out, «from»)

/-- [frazil_robust::watch::points]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.points
  (messages : Slice (alloc.vec.Vec Std.U8)) (all : Slice Std.Usize)
  (count : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.store.Data) × Std.U32)
  := do
  let i := Slice.len all
  watch.points_loop { start := 0#usize, «end» := i } messages all count
    (alloc.vec.Vec.new seed_engine.store.Data) 0#u32

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::single]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.single
  (self : watch.Watch) (group : frazil.key.Group)
  (messages : Slice (alloc.vec.Vec Std.U8)) (late : Std.U32) :
  Result (watch.Next × watch.Watch)
  := do
  let senders ← items.Source.preparers self.source
  let i ← Array.index_usize group.profile.panels 1#usize
  let i1 ← Array.index_usize group.profile.panels 1#usize
  let i2 ← i1 + 1#usize
  let i3 ← i * i2
  let i4 ← i3 / 2#usize
  let i5 := alloc.vec.Vec.len self.audited
  let count ← i4 * i5
  let v ← seed_engine.program.members senders
  let s := alloc.vec.Vec.deref v
  let (points, «from») ← watch.points messages s count
  let i6 ← lift (~~~ «from»)
  let i7 ← lift (senders &&& i6)
  let i8 ← lift (~~~ late)
  let bad ← lift (i7 &&& i8)
  let s1 := alloc.vec.Vec.deref points
  let fits ←
    seed_engine.firm.fit.fits self.terms seed_engine.program.Ring.K count
      «from» s1
  if «from» = senders
  then
    if fits
    then
      let i9 ← lift («from» ||| bad)
      let i10 ← core.num.U32.count_ones i9
      let i11 ← lift (UScalar.cast .Usize i10)
      if i11 < group.profile.t
      then ok (watch.Next.End bad late, self)
      else
        let i12 ← core.num.U32.count_ones «from»
        let i13 ← lift (UScalar.cast .Usize i12)
        if i13 <= group.profile.f
        then ok (watch.Next.End bad late, self)
        else
          let s2 := alloc.vec.Vec.deref points
          let keys ←
            seed_engine.firm.fit.read self.terms seed_engine.program.Ring.K
              count «from» s2 (seed_engine.firm.fit.At.Slot 0#usize)
          let s3 ← seed_engine.store.Data.k keys
          let i14 ← watch.Watch.liars self group.profile s3
          let bad1 ← lift (bad ||| i14)
          let i15 ← lift (~~~ bad1)
          let i16 ← lift (late &&& i15)
          ok (watch.Next.End bad1 i16, self)
    else
      let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      watch.Watch.misfit self group s2 messages
  else
    if fits
    then
      let i9 ← lift («from» ||| bad)
      let i10 ← core.num.U32.count_ones i9
      let i11 ← lift (UScalar.cast .Usize i10)
      if i11 < group.profile.t
      then ok (watch.Next.End bad late, self)
      else
        let i12 ← core.num.U32.count_ones «from»
        let i13 ← lift (UScalar.cast .Usize i12)
        if i13 <= group.profile.f
        then ok (watch.Next.End bad late, self)
        else
          let s2 := alloc.vec.Vec.deref points
          let keys ←
            seed_engine.firm.fit.read self.terms seed_engine.program.Ring.K
              count «from» s2 (seed_engine.firm.fit.At.Slot 0#usize)
          let s3 ← seed_engine.store.Data.k keys
          let i14 ← watch.Watch.liars self group.profile s3
          let bad1 ← lift (bad ||| i14)
          let i15 ← lift (~~~ bad1)
          let i16 ← lift (late &&& i15)
          ok (watch.Next.End bad1 i16, self)
    else ok (watch.Next.End bad late, self)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::on_claims]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.on_claims_loop.body
  (s : items.Source) (t : seed_engine.keys.Terms)
  (claims : Slice seed_engine.store.Data) (plan : seed_engine.program.Plan)
  (all : alloc.vec.Vec Std.Usize) (last : Array Std.U8 64#usize)
  (row : seed_engine.firm.dispute.Basic)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) (out : watch.Inquiry) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × watch.Inquiry)
    (Bool × watch.Inquiry))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, out))
  | some j =>
    if good
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all j
      let d ← Slice.index_usize claims j
      let r ← case.basic (t, i) (s, plan, last) row d
      let (good1, out1) ← watch.Inquiry.add out r
      ok (cont (iter1, good1, out1))
    else ok (cont (iter1, false, out))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::on_claims]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.on_claims_loop
  (iter : core.ops.range.Range Std.Usize) (s : items.Source)
  (t : seed_engine.keys.Terms) (claims : Slice seed_engine.store.Data)
  (plan : seed_engine.program.Plan) (all : alloc.vec.Vec Std.Usize)
  (last : Array Std.U8 64#usize) (good : Bool)
  (row : seed_engine.firm.dispute.Basic) (out : watch.Inquiry) :
  Result (Bool × watch.Inquiry)
  := do
  loop
    (fun (iter1, good1, out1) => watch.Watch.on_claims_loop.body s t claims
      plan all last row iter1 good1 out1)
    (iter, good, out)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::on_claims]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.on_claims
  (self : watch.Watch) (search : seed_engine.firm.dispute.Search)
  (row : seed_engine.firm.dispute.Basic)
  (claims : Slice seed_engine.store.Data) :
  Result (Option watch.Inquiry)
  := do
  let (plan, views) ← seed_engine.firm.dispute.Search.view search
  let provers ← items.Source.preparers self.source
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ case.BASIC ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let v ← case.ask row
  let s := alloc.vec.Vec.deref v
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let all ← seed_engine.program.members provers
  let last ← case.last plan views
  let s1 := alloc.vec.Vec.deref ret1
  let (r, _) ← case.row self.source plan s1 1#usize
  match r with
  | core.result.Result.Ok row1 =>
    let out ← watch.Inquiry.new provers ret1
    let i := alloc.vec.Vec.len all
    let (good, out1) ←
      watch.Watch.on_claims_loop { start := 0#usize, «end» := i } self.source
        self.terms claims plan all last true row1 out
    if good
    then ok (some out1)
    else ok none
  | core.result.Result.Err _ => ok none

/-- [frazil_robust::watch::ended]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.ended (fault : seed_engine.firm.Fault) : Result watch.Next := do
  match fault with
  | seed_engine.firm.Fault.Named set => ok (watch.Next.End set 0#u32)
  | seed_engine.firm.Fault.Late set => ok (watch.Next.End 0#u32 set)
  | seed_engine.firm.Fault.Order => ok (watch.Next.End 0#u32 0#u32)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::search]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.search
  (self : watch.Watch) (p : (seed_engine.firm.dispute.Search × dead.Aid))
  (next : seed_engine.firm.dispute.Next) (active : Std.U32)
  (before : alloc.vec.Vec (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))) :
  Result (watch.Next × watch.Watch)
  := do
  let (search, aid) := p
  match next with
  | seed_engine.firm.dispute.Next.Ask «to» question =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ question ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (watch.Next.After before letter.QUESTION «to» ret,
      { self with stage := (watch.Stage.Dead search aid «to») })
  | seed_engine.firm.dispute.Next.Key request =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ request ] : Array
        (alloc.vec.Vec Std.U8) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (watch.Next.After before letter.KEY active ret,
      { self with stage := (watch.Stage.Dead search aid active) })
  | seed_engine.firm.dispute.Next.Accounts row claims =>
    let s := alloc.vec.Vec.deref claims
    let o ← watch.Watch.on_claims self search row s
    match o with
    | none => ok (watch.Next.End 0#u32 0#u32, self)
    | some inquiry => ok (watch.Next.Accounts before inquiry, self)
  | seed_engine.firm.dispute.Next.End fault =>
    let n ← watch.ended fault
    ok (n, self)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::in_search]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.in_search_loop.body
  (got : Slice (Option (alloc.vec.Vec Std.U8)))
  («from» : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (answers : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Option (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done answers)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «from» i
    let o1 ← Slice.index_usize got i1
    let o2 ←
      core.option.Option.Insts.CoreCloneClone.clone
        (core.clone.CloneallocvecVec core.clone.CloneU8) o1
    let answers1 ← alloc.vec.Vec.push answers o2
    ok (cont (iter1, answers1))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::in_search]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.in_search_loop
  (iter : core.ops.range.Range Std.Usize)
  (got : Slice (Option (alloc.vec.Vec Std.U8)))
  («from» : alloc.vec.Vec Std.Usize)
  (answers : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, answers1) => watch.Watch.in_search_loop.body got «from» iter1
      answers1)
    (iter, answers)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::in_search]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.in_search
  (self : watch.Watch) (roster : seed_engine.firm.claims.Roster)
  (t : (seed_engine.firm.dispute.Search × dead.Aid × Std.U32))
  (active : Std.U32) (got : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (watch.Next × watch.Watch)
  := do
  let (search, aid, asked) := t
  let «from» ← seed_engine.program.members asked
  let i := alloc.vec.Vec.len «from»
  let answers ←
    watch.Watch.in_search_loop { start := 0#usize, «end» := i } got «from»
      (alloc.vec.Vec.new (Option (alloc.vec.Vec Std.U8)))
  let s := alloc.vec.Vec.deref answers
  let (next, search1) ←
    seed_engine.firm.dispute.Search.take
      dead.Aid.Insts.Seed_engineFirmDisputeOuter search roster aid asked s
  watch.Watch.search self (search1, aid) next active (alloc.vec.Vec.new (Std.U8
    × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))

/-- [frazil_robust::watch::put_commitment]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.put_commitment_loop.body
  (w : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (wide : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let i1 ← Slice.index_usize w i
    let i2 ← lift (UScalar.cast .U32 i1)
    let wide1 ← alloc.vec.Vec.push wide i2
    ok (cont (iter1, wide1))

/-- [frazil_robust::watch::put_commitment]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.put_commitment_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U16)
  (wide : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, wide1) => watch.put_commitment_loop.body w iter1 wide1)
    (iter, wide)

/-- [frazil_robust::watch::put_commitment]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.put_commitment
  (w : Slice Std.U16) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len w
  let wide := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len w
  let wide1 ←
    watch.put_commitment_loop { start := 0#usize, «end» := i1 } w wide
  let s := alloc.vec.Vec.deref wide1
  seed_engine.wire.put_values out s 14#usize

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::kept]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.kept
  (self : watch.Watch) (a : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result ((Option watch.Kept) × watch.Watch × (alloc.vec.Vec Std.U8))
  := do
  let (o, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U16)))) self.sums a
  let (o1, o2) := core.option.Option.take o
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (e, w) := val
    let «from» := alloc.vec.Vec.len out
    let s := alloc.vec.Vec.deref w
    let out1 ← watch.put_commitment s out
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out1 { start := «from» }
    let d ← frazil.view.attempt { batch := self.digest, index := a } s1
    let (v, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) self.shown a
    let (v1, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) v
    let v3 := index_mut_back1 v2
    let v4 := index_mut_back o2
    ok (some { e, w, d, shown := v1 }, { self with shown := v3, sums := v4 },
      out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o3 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        watch.Kept residual
    let v := index_mut_back o2
    ok (o3, { self with sums := v }, out)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::done]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.done_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : watch.Watch)
  (attempts : alloc.vec.Vec (Option watch.Kept)) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × watch.Watch ×
    (alloc.vec.Vec (Option watch.Kept)) × (alloc.vec.Vec Std.U8)) (watch.Watch
    × (alloc.vec.Vec (Option watch.Kept)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, attempts, out))
  | some a =>
    let (o1, self1, out1) ← watch.Watch.kept self a out
    let attempts1 ← alloc.vec.Vec.push attempts o1
    ok (cont (iter1, self1, attempts1, out1))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::done]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.done_loop
  (iter : core.ops.range.Range Std.Usize) (self : watch.Watch)
  (attempts : alloc.vec.Vec (Option watch.Kept)) (out : alloc.vec.Vec Std.U8) :
  Result (watch.Watch × (alloc.vec.Vec (Option watch.Kept)) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, self1, attempts1, out1) => watch.Watch.done_loop.body iter1
      self1 attempts1 out1)
    (iter, self, attempts, out)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::done]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.done
  (self : watch.Watch) : Result (watch.Next × watch.Watch) := do
  let i := alloc.vec.Vec.len self.sums
  let (self1, attempts, out) ←
    watch.Watch.done_loop { start := 0#usize, «end» := i } self
      (alloc.vec.Vec.new (Option watch.Kept)) (alloc.vec.Vec.new Std.U8)
  let source ← items.Source.Insts.CoreCloneClone.clone self1.source
  let (kits, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault items.Told)
      self1.kits
  ok (watch.Next.Done { digest := self1.digest, source, attempts, kits } out,
    { self1 with kits := v })

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::fit]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.fit
  (self : watch.Watch) (w : audit.Weights) (i : Std.Usize)
  (sums : Slice audit.Sums) :
  Result (Bool × Bool)
  := do
  let i1 ← items.Source.preparers self.source
  let o ← audit.fitted self.terms i1 sums
  match o with
  | none => ok (false, true)
  | some sum =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        audit.Opening)) self.opened i
    let s := alloc.vec.Vec.deref v
    let o1 ← audit.claimed s
    match o1 with
    | none => ok (true, false)
    | some keys =>
      let s1 := alloc.vec.Vec.deref keys
      let k ← audit.Weights.on_keys w s1
      let b ← seed_engine.k.K.Insts.CoreCmpPartialEqK.eq k sum
      ok (true, b)

/-- [frazil_robust::watch::sums_in]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.sums_in
  (p : frazil.profile.Profile) (message : Slice Std.U8) (i : Std.Usize)
  (count : Std.Usize) :
  Result (Option audit.Sums)
  := do
  let each ← audit.Sums.bytes p
  let i1 := Slice.len message
  let i2 ← each * count
  if i1 != i2
  then ok none
  else
    let i3 ← each * i
    let i4 ← i + 1#usize
    let i5 ← each * i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := i3, «end» := i5 }
    let r ← audit.Sums.take p s
    core.result.Result.ok r

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::meets]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.meets
  (self : watch.Watch)
  (t : (frazil.profile.Profile × commit.At × audit.Weights))
  (t1 : (Std.Usize × Std.Usize × Std.Usize)) (message : Slice Std.U8)
  (sums : alloc.vec.Vec audit.Sums) :
  Result (Bool × (alloc.vec.Vec audit.Sums))
  := do
  let (p, «at», w) := t
  let (i, rank, j) := t1
  let i1 := alloc.vec.Vec.len self.audited
  let o ← watch.sums_in p message i i1
  match o with
  | none => ok (false, sums)
  | some x =>
    let b ← commit.At.sends «at» 1#usize j
    let good : Bool ←
      if b
      then
        do
        let v ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec audit.Opening)) self.opened i
        let o1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            audit.Opening) v rank
        audit.meets p («at», w) j o1 x
      else ok true
    let sums1 ← alloc.vec.Vec.push sums x
    ok (good, sums1)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::meet]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.meet_loop.body
  (s : items.Source) (t : seed_engine.keys.Terms) (s1 : watch.Stage)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v3 : alloc.vec.Vec items.Told)
  (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec audit.Opening))
  (v6 : alloc.vec.Vec (Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
  Std.U16)))) (i : Std.U64) (i1 : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (p : frazil.profile.Profile)
  («at» : commit.At) (w : audit.Weights) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec audit.Sums)
  (rank : Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    audit.Sums) × Std.Usize × Std.U32) ((alloc.vec.Vec audit.Sums) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, bad))
  | some j =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    let v7 ← Slice.index_usize messages j
    let s2 := alloc.vec.Vec.deref v7
    let (good, sums1) ←
      watch.Watch.meets
        {
          source := s,
          terms := t,
          stage := s1,
          coins := z,
          digest := a,
          last := a1,
          roots := v,
          described := v1,
          shown := v2,
          kits := v3,
          audited := v4,
          opened := v5,
          sums := v6,
          without := i
        } (p, «at», w) (i1, rank, i2) s2 sums
    let i3 ← lift (UScalar.cast_fromBool .U32 (¬ good))
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    let i5 ← i3 <<< i4
    let bad1 ← lift (bad ||| i5)
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    let b ← commit.At.sends «at» 1#usize i6
    let i7 ← lift (UScalar.cast_fromBool .Usize b)
    let rank1 ← rank + i7
    ok (cont (iter1, sums1, rank1, bad1))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::meet]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.meet_loop
  (iter : core.ops.range.Range Std.Usize) (s : items.Source)
  (t : seed_engine.keys.Terms) (s1 : watch.Stage)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v3 : alloc.vec.Vec items.Told)
  (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec audit.Opening))
  (v6 : alloc.vec.Vec (Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
  Std.U16)))) (i : Std.U64) (i1 : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (p : frazil.profile.Profile)
  («at» : commit.At) (w : audit.Weights) (all : alloc.vec.Vec Std.Usize)
  (sums : alloc.vec.Vec audit.Sums) (rank : Std.Usize) (bad : Std.U32) :
  Result ((alloc.vec.Vec audit.Sums) × Std.U32)
  := do
  loop
    (fun (iter1, sums1, rank1, bad1) => watch.Watch.meet_loop.body s t s1 z a
      a1 v v1 v2 v3 v4 v5 v6 i i1 messages p «at» w all iter1 sums1 rank1 bad1)
    (iter, sums, rank, bad)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::meet]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.meet
  (self : watch.Watch)
  (t : (frazil.profile.Profile × commit.At × audit.Weights)) (i : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec audit.Sums) × Std.U32)
  := do
  let (p, «at», w) := t
  let i1 ← items.Source.preparers self.source
  let all ← seed_engine.program.members i1
  let i2 := alloc.vec.Vec.len all
  watch.Watch.meet_loop { start := 0#usize, «end» := i2 } self.source
    self.terms self.stage self.coins self.digest self.last self.roots
    self.described self.shown self.kits self.audited self.opened self.sums
    self.without i messages p «at» w all (alloc.vec.Vec.new audit.Sums) 0#usize
    0#u32

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::test]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.test
  (self : watch.Watch) (p : frazil.profile.Profile)
  (p1 : (Std.Usize × (Slice Std.U8))) (messages : Slice (alloc.vec.Vec Std.U8))
  (bad : Std.U32) :
  Result (Std.U32 × Bool × Bool)
  := do
  let (i, late) := p1
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.audited i
  let «at» ← commit.At.new p self.source i1
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.audited i
  let w ← audit.Weights.new p self.last i2 late
  let (sums, more) ← watch.Watch.meet self (p, «at», w) i messages
  let i3 ← lift (bad ||| more)
  if i3 != 0#u32
  then let i4 ← lift (bad ||| more)
       ok (i4, true, true)
  else
    let s := alloc.vec.Vec.deref sums
    let (fits, claims) ← watch.Watch.fit self w i s
    ok (0#u32, fits, claims)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::send]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.send
  (self : watch.Watch) (kind : Std.U8)
  (bodies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result watch.Next
  := do
  let i ← items.Source.preparers self.source
  ok (watch.Next.Send kind i bodies)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::summed]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.summed_loop.body
  (s : items.Source) (t : seed_engine.keys.Terms) (s1 : watch.Stage)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v3 : alloc.vec.Vec items.Told)
  (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec audit.Opening))
  (v6 : alloc.vec.Vec (Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
  Std.U16)))) (i : Std.U64) (group : frazil.key.Group)
  (late : Array Std.U8 32#usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) (fits : Bool)
  (claims : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Bool ×
    Bool) (frazil.key.Group × Std.U32 × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (group, bad, fits, claims))
  | some i1 =>
    let s2 ← lift (Array.to_slice late)
    let (bad1, b, b1) ←
      watch.Watch.test
        {
          source := s,
          terms := t,
          stage := s1,
          coins := z,
          digest := a,
          last := a1,
          roots := v,
          described := v1,
          shown := v2,
          kits := v3,
          audited := v4,
          opened := v5,
          sums := v6,
          without := i
        } group.profile (i1, s2) messages bad
    ok (cont (iter1, bad1, fits && b, claims && b1))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::summed]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.summed_loop
  (iter : core.ops.range.Range Std.Usize) (s : items.Source)
  (t : seed_engine.keys.Terms) (s1 : watch.Stage)
  (z : zeroize.Zeroizing (Array Std.U8 32#usize)) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v3 : alloc.vec.Vec items.Told)
  (v4 : alloc.vec.Vec Std.Usize)
  (v5 : alloc.vec.Vec (alloc.vec.Vec audit.Opening))
  (v6 : alloc.vec.Vec (Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec
  Std.U16)))) (i : Std.U64) (group : frazil.key.Group)
  (late : Array Std.U8 32#usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (bad : Std.U32) (fits : Bool) (claims : Bool) :
  Result (frazil.key.Group × Std.U32 × Bool × Bool)
  := do
  loop
    (fun (iter1, bad1, fits1, claims1) => watch.Watch.summed_loop.body s t s1 z
      a a1 v v1 v2 v3 v4 v5 v6 i group late messages iter1 bad1 fits1 claims1)
    (iter, bad, fits, claims)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::summed]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.summed
  (self : watch.Watch) (group : frazil.key.Group)
  (late : Array Std.U8 32#usize) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (watch.Next × watch.Watch)
  := do
  let i := alloc.vec.Vec.len self.audited
  let (group1, bad, fits, claims) ←
    watch.Watch.summed_loop { start := 0#usize, «end» := i } self.source
      self.terms self.stage self.coins self.digest self.last self.roots
      self.described self.shown self.kits self.audited self.opened self.sums
      self.without group late messages 0#u32 true true
  if bad != 0#u32
  then ok (watch.Next.End bad 0#u32, self)
  else
    if fits
    then
      if claims
      then watch.Watch.done self
      else
        let i1 ← rule.TERM_KEYS
        let b ← rule.holds self.without i1
        if b
        then
          let y ←
            lift (Std.Array.to_slice
              (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] : Array
              (alloc.vec.Vec Std.U8) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let n ←
            watch.Watch.send { self with stage := watch.Stage.Keys }
              letter.KEYS ret
          ok (n, { self with stage := watch.Stage.Keys })
        else watch.Watch.done self
    else
      let s ← lift (Array.to_slice late)
      watch.Watch.misfit self group1 s messages

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::unrooted]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.unrooted_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (i : Std.U64) (all : Slice Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (none1 : Bool)
  (iter : core.ops.range.Range Std.Usize) (read : watch.Reading)
  (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × watch.Reading ×
    Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let (read1, rooted) ←
      if none1
      then ok (read, true)
      else
        do
        let i1 ← Slice.index_usize all j
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec (Array Std.U8 64#usize))) read.leaves j
        let s := alloc.vec.Vec.deref v1
        let a1 ← commit.root a i1 s
        let a2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) v j
        let rooted1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a1 a2
        ok (read, rooted1)
    let v1 ← Slice.index_usize messages j
    let i1 := alloc.vec.Vec.len v1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        read1.from j
    let good : Bool ←
      if i1 = i2
      then
        if rooted
        then ok true
        else do
             let i3 ← rule.ROOT
             let b ← rule.holds i i3
             ok (¬ b)
      else ok false
    let i3 ← lift (UScalar.cast_fromBool .U32 (¬ good))
    let i4 ← Slice.index_usize all j
    let i5 ← i3 <<< i4
    let bad1 ← lift (bad ||| i5)
    ok (cont (iter1, read1, bad1))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::unrooted]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.unrooted_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (i : Std.U64)
  (all : Slice Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (read : watch.Reading) (none1 : Bool) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, read1, bad1) => watch.Watch.unrooted_loop.body a v i all
      messages none1 iter1 read1 bad1)
    (iter, read, bad)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::unrooted]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.unrooted
  (self : watch.Watch) (all : Slice Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (read : watch.Reading) :
  Result Std.U32
  := do
  let i := Slice.len all
  watch.Watch.unrooted_loop { start := 0#usize, «end» := i } self.source.rid
    self.roots self.without all messages read (self.source.order.attempts =
    0#usize) 0#u32

/-- [frazil_robust::watch::{frazil_robust::watch::Members}::commit]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Members.commit
  (self : watch.Members) (t : (frazil.key.Group × commit.At × Std.Usize))
  (b : Slice Std.U8) (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (Bool × watch.Members × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (group, «at», j) := t
  let (salt, message) ← core.slice.Slice.split_at b 32#usize
  let a ← commit.At.leaf «at» j salt message
  let leaves1 ← alloc.vec.Vec.push leaves a
  let r ← commit.At.read «at» group.profile j message
  match r with
  | core.result.Result.Ok x =>
    let v ← alloc.vec.Vec.push self.terms x
    ok (true, { self with terms := v }, leaves1)
  | core.result.Result.Err _ => ok (false, self, leaves1)

/-- [frazil_robust::watch::{frazil_robust::watch::Members}::opening]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Members.opening
  (self : watch.Members) (t : (frazil.key.Group × commit.At × Std.Usize))
  (b : Slice Std.U8) (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (Bool × watch.Members × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (group, «at», j) := t
  let r ← audit.Opening.take group.profile «at» j b
  match r with
  | core.result.Result.Ok x =>
    let v ← Array.index_usize x.centres 0#usize
    let s := alloc.vec.Vec.deref v
    let v1 ← Array.index_usize x.centres 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let s2 := alloc.vec.Vec.deref x.mask
    let s3 := alloc.vec.Vec.deref x.keys
    let again ← commit.At.form «at» group j (s, s1, s2) s3
    let s4 ← lift (Array.to_slice x.salt)
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) again
    let s5 := alloc.vec.Vec.deref v2
    let a ← commit.At.leaf «at» j s4 s5
    let leaves1 ← alloc.vec.Vec.push leaves a
    let v3 ← alloc.vec.Vec.push self.opened x
    ok (true, { self with opened := v3 }, leaves1)
  | core.result.Result.Err _ => ok (false, self, leaves)

/-- [frazil_robust::watch::{frazil_robust::watch::Members}::read]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Members.read
  (self : watch.Members) (t : (frazil.key.Group × commit.At × Std.Usize))
  (t1 : ((Slice Std.U8) × Std.Usize × Std.Usize)) (audited : Bool)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (Bool × watch.Members × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (message, «from», len) := t1
  let i := Slice.len message
  let i1 ← «from» + len
  if i < i1
  then ok (false, self, leaves)
  else
    if audited
    then
      let i2 ← «from» + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
          { start := «from», «end» := i2 }
      watch.Members.opening self t s leaves
    else
      let i2 ← «from» + len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
          { start := «from», «end» := i2 }
      watch.Members.commit self t s leaves

/-- [frazil_robust::watch::{frazil_robust::watch::Reading}::part]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Reading.part
  (self : watch.Reading) (t : (frazil.key.Group × commit.At × Bool))
  (p : (Std.Usize × Std.Usize)) (message : Slice Std.U8)
  (members : watch.Members) :
  Result (watch.Reading × watch.Members)
  := do
  let (group, «at», audited) := t
  let (rank, j) := p
  let len ←
    if audited
    then audit.Opening.bytes group.profile «at» j
    else do
         let i ← commit.At.bytes «at» group.profile j
         32#usize + i
  let b ← commit.At.sends «at» 1#usize j
  let (self1, members1) ←
    if b
    then
      do
      let i ← self.bad >>> j
      let i1 ← lift (i &&& 1#u32)
      let (v, i2, m) ←
        if i1 = 0#u32
        then
          do
          let i3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) self.from rank
          let (v1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec (Array Std.U8 64#usize))) self.leaves rank
          let (good, members2, v2) ←
            watch.Members.read members (group, «at», j) (message, i3, len)
              audited v1
          let i4 ← lift (UScalar.cast_fromBool .U32 (¬ good))
          let i5 ← i4 <<< j
          let i6 ← lift (self.bad ||| i5)
          let v3 := index_mut_back v2
          ok (v3, i6, members2)
        else ok (self.leaves, self.bad, members)
      ok ({ self with leaves := v, bad := i2 }, m)
    else ok (self, members)
  let b1 ← commit.At.sends «at» 1#usize j
  let i ← lift (UScalar.cast_fromBool .Usize b1)
  let i1 ← len * i
  let (i2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self1.from rank
  let i3 ← i2 + i1
  let v := index_mut_back i3
  ok ({ self1 with «from» := v }, members1)

/-- [frazil_robust::watch::{frazil_robust::watch::Reading}::attempt]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Reading.attempt_loop.body
  (audited : Bool) (all : Slice Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (group : frazil.key.Group)
  («at» : commit.At) (iter : core.ops.range.Range Std.Usize)
  (self : watch.Reading) (out : watch.Members) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × watch.Reading ×
    watch.Members) (watch.Members × watch.Reading))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some j =>
    let i ← Slice.index_usize all j
    let v ← Slice.index_usize messages j
    let s := alloc.vec.Vec.deref v
    let (self1, out1) ←
      watch.Reading.part self (group, «at», audited) (j, i) s out
    ok (cont (iter1, self1, out1))

/-- [frazil_robust::watch::{frazil_robust::watch::Reading}::attempt]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Reading.attempt_loop
  (iter : core.ops.range.Range Std.Usize) (self : watch.Reading)
  (audited : Bool) (all : Slice Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (group : frazil.key.Group)
  («at» : commit.At) (out : watch.Members) :
  Result (watch.Members × watch.Reading)
  := do
  loop
    (fun (iter1, self1, out1) => watch.Reading.attempt_loop.body audited all
      messages group «at» iter1 self1 out1)
    (iter, self, out)

/-- [frazil_robust::watch::{frazil_robust::watch::Reading}::attempt]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Reading.attempt
  (self : watch.Reading) (t : (frazil.key.Group × commit.At × Bool))
  (all : Slice Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (watch.Members × watch.Reading)
  := do
  let (group, «at», audited) := t
  let i := Slice.len all
  watch.Reading.attempt_loop { start := 0#usize, «end» := i } self audited all
    messages group «at»
    {
      terms := (alloc.vec.Vec.new (Array (alloc.vec.Vec Std.U32) 2#usize)),
      opened := (alloc.vec.Vec.new audit.Opening)
    }

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::read]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.read
  (self : watch.Watch) (group : frazil.key.Group) (a : Std.Usize)
  (p : ((Slice Std.Usize) × (Slice (alloc.vec.Vec Std.U8))))
  (so_far : watch.Reading) :
  Result (watch.Watch × watch.Reading)
  := do
  let (all, messages) := p
  let «at» ← commit.At.new group.profile self.source a
  let s := alloc.vec.Vec.deref self.audited
  let audited ← audit.has s a
  let (members, so_far1) ←
    watch.Reading.attempt so_far (group, «at», audited) all messages
  let (v, so_far2, members1) ←
    if audited
    then
      do
      let v1 ← alloc.vec.Vec.push self.sums none
      ok (v1, so_far1, members)
    else
      do
      let (v1, m) ←
        if so_far1.bad != 0#u32
        then do
             let v2 ← alloc.vec.Vec.push self.sums none
             ok (v2, members)
        else
          do
          let s1 := alloc.vec.Vec.deref members.terms
          let p1 ← commit.add group s1
          let v2 ← alloc.vec.Vec.push self.sums (some p1)
          ok (v2, members)
      ok (v1, so_far1, m)
  if audited
  then
    let v1 ← alloc.vec.Vec.push self.opened members1.opened
    ok ({ self with opened := v1, sums := v }, so_far2)
  else ok ({ self with sums := v }, so_far2)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::committed]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.committed_loop.body
  (group : frazil.key.Group) (messages : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : watch.Watch) (so_far : watch.Reading) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × watch.Watch ×
    watch.Reading) (watch.Watch × watch.Reading))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, so_far))
  | some a =>
    let s := alloc.vec.Vec.deref all
    let (self1, so_far1) ← watch.Watch.read self group a (s, messages) so_far
    ok (cont (iter1, self1, so_far1))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::committed]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.committed_loop
  (iter : core.ops.range.Range Std.Usize) (self : watch.Watch)
  (group : frazil.key.Group) (messages : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) (so_far : watch.Reading) :
  Result (watch.Watch × watch.Reading)
  := do
  loop
    (fun (iter1, self1, so_far1) => watch.Watch.committed_loop.body group
      messages all iter1 self1 so_far1)
    (iter, self, so_far)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::committed]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.committed
  (self : watch.Watch) (group : frazil.key.Group)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (watch.Next × watch.Watch)
  := do
  let i ← items.Source.preparers self.source
  let all ← seed_engine.program.members i
  let i1 := alloc.vec.Vec.len all
  let v ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i1
  let i2 := alloc.vec.Vec.len all
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec (core.clone.CloneArray
      64#usize core.clone.CloneU8)) (alloc.vec.Vec.new (Array Std.U8 64#usize))
      i2
  let (self1, so_far) ←
    watch.Watch.committed_loop
      { start := 0#usize, «end» := self.source.order.attempts } self group
      messages all { «from» := v, leaves := v1, bad := 0#u32 }
  let s := alloc.vec.Vec.deref all
  let i3 ← watch.Watch.unrooted self1 s messages so_far
  let bad ← lift (so_far.bad ||| i3)
  if bad != 0#u32
  then ok (watch.Next.End bad 0#u32, self1)
  else
    let b ← alloc.vec.Vec.is_empty Global self1.audited
    if b
    then watch.Watch.done self1
    else
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self1.coins
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ 1#u8 ]))
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
      let a1 ← seed_engine.hash.short a (Rust.toStr "frazil-robust/late") s2
      let late ←
        ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a1
      let s3 ← lift (Array.to_slice late)
      let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let n ←
        watch.Watch.send { self1 with stage := (watch.Stage.Sums late) }
          letter.SUMS ret
      ok (n, { self1 with stage := (watch.Stage.Sums late) })

/-- [frazil_robust::watch::in_a_row]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.in_a_row_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize parts i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [frazil_robust::watch::in_a_row]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.in_a_row_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => watch.in_a_row_loop.body parts iter1 out1)
    (iter, out)

/-- [frazil_robust::watch::in_a_row]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.in_a_row
  (parts : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len parts
  watch.in_a_row_loop { start := 0#usize, «end» := i } parts (alloc.vec.Vec.new
    Std.U8)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::failed]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.failed
  (self : watch.Watch) (relay : seed_engine.relay.Relay)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (watch.Next × watch.Watch)
  := do
  let i ← items.Source.preparers self.source
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ case.CHECK ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let out ← watch.Inquiry.new i ret
  let s := alloc.vec.Vec.deref self.described
  let beside ← watch.in_a_row s
  let s1 := alloc.vec.Vec.deref beside
  let made ←
    case.check seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent
      self.terms (self.source, self.digest) s1 relay
  match made with
  | core.result.Result.Ok p =>
    let (case1, rows) := p
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (letter.STEP, lists) ] :
        Array (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) 1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    ok (watch.Next.Accounts ret1
      { out with case := case1, beside, run := (some (relay, rows)) }, self)
  | core.result.Result.Err _ => ok (watch.Next.End 0#u32 0#u32, self)

/-- [frazil_robust::watch::choose]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.choose_loop.body
  (count : Std.Usize) (size : Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec Std.Usize))
    (alloc.vec.Vec Std.Usize))
  := do
  let i := alloc.vec.Vec.len out
  if i < size
  then
    let (i1, s1) ← mldsa.keccak.Stream.byte s
    let i2 ← ct.open core.marker.CopyU8 i1
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← core.num.Usize.next_power_of_two count
    let i5 ← i4 - 1#usize
    let x ← lift (i3 &&& i5)
    if x < count
    then
      let s2 := alloc.vec.Vec.deref out
      let b ← audit.has s2 x
      if b
      then ok (cont (s1, out))
      else let out1 ← alloc.vec.Vec.push out x
           ok (cont (s1, out1))
    else ok (cont (s1, out))
  else ok (done out)

/-- [frazil_robust::watch::choose]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.choose_loop
  (count : Std.Usize) (size : Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (s1, out1) => watch.choose_loop.body count size s1 out1)
    (s, out)

/-- [frazil_robust::watch::choose]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.choose
  (coins : Array Std.U8 32#usize) (rid : Array Std.U8 64#usize)
  (count : Std.Usize) (size : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let s ← lift (Array.to_slice rid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let s2 ← seed_engine.hash.prf coins (Rust.toStr "frazil-robust/audited") s1
  let out ← watch.choose_loop count size s2 (alloc.vec.Vec.new Std.Usize)
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s4 ← core.slice.Slice.sort_unstable core.cmp.OrdUsize s3
  ok (deref_mut_back s4)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::draw]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.draw (self : watch.Watch) : Result watch.Watch := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.coins
  let i := alloc.vec.Vec.len self.audited
  let v ← watch.choose a self.source.rid self.source.order.attempts i
  ok { self with audited := v }

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::keep_run]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.keep_run_loop.body
  (b : seed_engine.firm.tally.Birth) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (b1 : Bool) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.Usize)
  (relay : seed_engine.relay.Relay) (opening : batch.Opening)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a2 =>
    let v1 ←
      batch.Opening.shown
        seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies opening
        {
          birth := b,
          order :=
            { attempts := i, kits := i1, coins := i2, short := b1, late := a },
          rid := a1,
          slots := i3
        } relay a2
    let v2 ← alloc.vec.Vec.push v v1
    ok (cont (iter1, v2))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::keep_run]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.keep_run_loop
  (iter : core.ops.range.Range Std.Usize) (b : seed_engine.firm.tally.Birth)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b1 : Bool)
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (relay : seed_engine.relay.Relay)
  (opening : batch.Opening) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v1) => watch.Watch.keep_run_loop.body b i i1 i2 b1 a a1 i3
      relay opening iter1 v1)
    (iter, v)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::keep_run]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.keep_run
  (self : watch.Watch) (relay : seed_engine.relay.Relay)
  (opening : batch.Opening) :
  Result watch.Watch
  := do
  let v ←
    watch.Watch.keep_run_loop
      { start := 0#usize, «end» := self.source.order.attempts }
      self.source.birth self.source.order.attempts self.source.order.kits
      self.source.order.coins self.source.order.short self.source.order.late
      self.source.rid self.source.slots self.shown relay opening
  let s ← seed_engine.relay.firm.Relay.views relay
  let s1 ← seed_engine.relay.firm.Relay.views relay
  let i := Slice.len s1
  let i1 ← i - 1#usize
  let a ← Slice.index_usize s i1
  ok { self with stage := watch.Stage.Passed, last := a, shown := v }

/-- [frazil_robust::watch::run_round]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.run_round
  (relay : seed_engine.relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (set : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.firm.Fault) × seed_engine.relay.Relay)
  := do
  let s ← seed_engine.relay.firm.Relay.views relay
  let i := Slice.len s
  if i < 2#usize
  then seed_engine.relay.firm.Relay.round_with relay messages set
  else seed_engine.relay.firm.Relay.round_firm relay messages

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::in_run]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.in_run
  (self : watch.Watch) (p : (seed_engine.relay.Relay × batch.Opening))
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (watch.Next × watch.Watch)
  := do
  let (relay, opening) := p
  let s ← seed_engine.relay.firm.Relay.views relay
  let i := Slice.len s
  let self1 ← if i < 2#usize
              then watch.Watch.draw self
              else ok self
  let s1 := alloc.vec.Vec.deref self1.audited
  let set ← audit.put_set self1.source.order.attempts s1
  let s2 := alloc.vec.Vec.deref set
  let (r, relay1) ← watch.run_round relay messages s2
  match r with
  | core.result.Result.Ok replies =>
    let o ← seed_engine.relay.firm.Relay.passed relay1
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool
        o (some false)
    if b
    then watch.Watch.failed self1 relay1 replies
    else
      let o1 ← seed_engine.relay.firm.Relay.passed relay1
      let b1 ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          core.cmp.PartialEqBool o1 (some true)
      let self2 ←
        if b1
        then watch.Watch.keep_run self1 relay1 opening
        else ok { self1 with stage := (watch.Stage.Run relay1 opening) }
      let n ← watch.Watch.send self2 letter.STEP replies
      ok (n, self2)
  | core.result.Result.Err fault => let n ← watch.ended fault
                                    ok (n, self1)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::aid]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.aid
  (self : watch.Watch) (relay : seed_engine.relay.Relay)
  (layout : batch.Layout) :
  Result dead.Aid
  := do
  let s ← seed_engine.relay.firm.Relay.views relay
  let i := Slice.len s
  if i = 1#usize
  then dead.Aid.Insts.CoreDefaultDefault.default
  else
    dead.Aid.new seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies layout
      self.source.slots relay

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::dead]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.dead
  (self : watch.Watch) (group : frazil.key.Group)
  (p : (seed_engine.relay.Relay × batch.Layout))
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (watch.Next × watch.Watch)
  := do
  let (relay, layout) := p
  let aid ← watch.Watch.aid self relay layout
  let (search, next) ← seed_engine.firm.dispute.Search.new relay group.setup
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (letter.STEP, lists) ] :
      Array (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  watch.Watch.search self (search, aid) next 0#u32 ret

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::open]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.open
  (self : watch.Watch) (group : frazil.key.Group) : Result watch.Watch := do
  if self.source.order.attempts > 0#usize
  then
    let r ← batch.Opening.new self.terms self.source
    match r with
    | core.result.Result.Ok p =>
      let (opening, plan) := p
      let «name» ← batch.name group self.source self.digest
      let r1 ← seed_engine.relay.Relay.open plan «name»
      ok { self with stage := (watch.Stage.Run r1 opening) }
    | core.result.Result.Err _ => ok { self with stage := watch.Stage.Passed }
  else ok { self with stage := watch.Stage.Passed }

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::keep]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.keep_loop0.body
  (b : seed_engine.firm.tally.Birth) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (b1 : Bool) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.Usize)
  (relay : seed_engine.relay.Relay) (layout : batch.Layout)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a2 =>
    let v1 ←
      batch.Layout.describe
        seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies layout
        {
          birth := b,
          order :=
            { attempts := i, kits := i1, coins := i2, short := b1, late := a },
          rid := a1,
          slots := i3
        } relay a2
    let v2 ← alloc.vec.Vec.push v v1
    ok (cont (iter1, v2))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::keep]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.keep_loop0
  (iter : core.ops.range.Range Std.Usize) (b : seed_engine.firm.tally.Birth)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b1 : Bool)
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (relay : seed_engine.relay.Relay)
  (layout : batch.Layout) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v1) => watch.Watch.keep_loop0.body b i i1 i2 b1 a a1 i3 relay
      layout iter1 v1)
    (iter, v)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::keep]: loop body 1:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.keep_loop1.body
  (b : seed_engine.firm.tally.Birth) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (b1 : Bool) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (i3 : Std.Usize)
  (relay : seed_engine.relay.Relay) (layout : batch.Layout)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec items.Told) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Told)) (alloc.vec.Vec items.Told))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some y =>
    let t ←
      batch.Layout.told seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies
        layout
        {
          birth := b,
          order :=
            { attempts := i, kits := i1, coins := i2, short := b1, late := a },
          rid := a1,
          slots := i3
        } relay y
    let v1 ← alloc.vec.Vec.push v t
    ok (cont (iter1, v1))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::keep]: loop 1:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.keep_loop1
  (iter : core.ops.range.Range Std.Usize) (b : seed_engine.firm.tally.Birth)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b1 : Bool)
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec items.Told) (relay : seed_engine.relay.Relay)
  (layout : batch.Layout) :
  Result (alloc.vec.Vec items.Told)
  := do
  loop
    (fun (iter1, v1) => watch.Watch.keep_loop1.body b i i1 i2 b1 a a1 i3 relay
      layout iter1 v1)
    (iter, v)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::keep]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.keep
  (self : watch.Watch) (relay : seed_engine.relay.Relay)
  (layout : batch.Layout) :
  Result watch.Watch
  := do
  let a ← seed_engine.relay.Relay.digest relay
  let v ←
    watch.Watch.keep_loop0
      { start := 0#usize, «end» := self.source.order.attempts }
      self.source.birth self.source.order.attempts self.source.order.kits
      self.source.order.coins self.source.order.short self.source.order.late
      self.source.rid self.source.slots self.described relay layout
  let v1 ←
    watch.Watch.keep_loop1
      { start := 0#usize, «end» := self.source.order.kits } self.source.birth
      self.source.order.attempts self.source.order.kits self.source.order.coins
      self.source.order.short self.source.order.late self.source.rid
      self.source.slots self.kits relay layout
  ok { self with digest := a, described := v, kits := v1 }

/-- [frazil_robust::watch::cut_root]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.cut_root
  (message : alloc.vec.Vec Std.U8) (root : Std.Usize) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
  := do
  let out := Array.repeat 64#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := root }
  let (v, message1) ←
    alloc.vec.Vec.split_off core.core.clone.CloneGlobal message 32#usize
  let s1 := alloc.vec.Vec.deref v
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  ok (out1, message1)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::rooted]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.Watch.rooted_loop.body
  (all : alloc.vec.Vec Std.Usize) (root : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × (Slice (alloc.vec.Vec Std.U8)) × Std.U32)
    ((alloc.vec.Vec (Array Std.U8 64#usize)) × (Slice (alloc.vec.Vec Std.U8)) ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, messages, bad))
  | some j =>
    let v1 ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v1
    let i1 ← 32#usize + root
    if i != i1
    then
      let i2 ← 32#usize + root
      let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
      let (v3, index_mut_back) ← Slice.index_mut_usize messages j
      let messages1 := index_mut_back v3
      let messages2 ← Slice.update messages1 j v2
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all j
      let i4 ← 1#u32 <<< i3
      let bad1 ← lift (bad ||| i4)
      let (v4, index_mut_back1) ← Slice.index_mut_usize messages2 j
      let (a, v5) ← watch.cut_root v4 root
      let v6 ← alloc.vec.Vec.push v a
      let s := index_mut_back1 v5
      ok (cont (iter1, v6, s, bad1))
    else
      let (v2, index_mut_back) ← Slice.index_mut_usize messages j
      let (a, v3) ← watch.cut_root v2 root
      let v4 ← alloc.vec.Vec.push v a
      let s := index_mut_back v3
      ok (cont (iter1, v4, s, bad))

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::rooted]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.Watch.rooted_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (messages : Slice (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.Usize)
  (bad : Std.U32) (root : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (Slice (alloc.vec.Vec
    Std.U8)) × Std.U32)
  := do
  loop
    (fun (iter1, v1, messages1, bad1) => watch.Watch.rooted_loop.body all root
      iter1 v1 messages1 bad1)
    (iter, v, messages, bad)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::rooted]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.rooted
  (self : watch.Watch) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (Std.U32 × watch.Watch × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let i ← items.Source.preparers self.source
  let all ← seed_engine.program.members i
  let i1 ←
    lift (UScalar.cast_fromBool .Usize (self.source.order.attempts > 0#usize))
  let root ← 64#usize * i1
  let i2 := alloc.vec.Vec.len all
  let (v, messages1, bad) ←
    watch.Watch.rooted_loop { start := 0#usize, «end» := i2 } self.roots
      messages all 0#u32 root
  ok (bad, { self with roots := v }, messages1)

/-- [frazil_robust::watch::replied]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.replied
  (taken : core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  seed_engine.firm.Fault) (bad : Std.U32) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) watch.Next)
  := do
  match taken with
  | core.result.Result.Ok replies =>
    if bad != 0#u32
    then ok (core.result.Result.Err (watch.Next.End bad 0#u32))
    else ok (core.result.Result.Ok replies)
  | core.result.Result.Err f =>
    match f with
    | seed_engine.firm.Fault.Named set =>
      let i ← lift (set ||| bad)
      ok (core.result.Result.Err (watch.Next.End i 0#u32))
    | seed_engine.firm.Fault.Late _ =>
      if bad != 0#u32
      then ok (core.result.Result.Err (watch.Next.End bad 0#u32))
      else let n ← watch.ended f
           ok (core.result.Result.Err n)
    | seed_engine.firm.Fault.Order =>
      if bad != 0#u32
      then ok (core.result.Result.Err (watch.Next.End bad 0#u32))
      else
        let n ← watch.ended seed_engine.firm.Fault.Order
        ok (core.result.Result.Err n)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::in_batch]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.in_batch
  (self : watch.Watch) (group : frazil.key.Group)
  (t : (seed_engine.relay.Relay × batch.Layout × Bool))
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (watch.Next × watch.Watch)
  := do
  let (relay, layout, locked) := t
  let (self1, messages1, bad) ←
    if locked
    then
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut messages)
      let (bad1, self2, s1) ← watch.Watch.rooted self s
      let messages2 := deref_mut_back s1
      ok (self2, messages2, bad1)
    else ok (self, messages, 0#u32)
  let s := alloc.vec.Vec.deref messages1
  let (r, relay1) ← seed_engine.relay.firm.Relay.round_firm relay s
  let r1 ← watch.replied r bad
  match r1 with
  | core.result.Result.Ok replies =>
    let o ← seed_engine.relay.firm.Relay.passed relay1
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool
        o (some false)
    if b
    then watch.Watch.dead self1 group (relay1, layout) replies
    else
      if locked
      then
        let self2 ← watch.Watch.keep self1 relay1 layout
        let self3 ← watch.Watch.open self2 group
        let «end» ← watch.Watch.send self3 letter.STEP replies
        ok («end», self3)
      else
        let o1 ← seed_engine.relay.firm.Relay.passed relay1
        let b1 ←
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            core.cmp.PartialEqBool o1 (some true)
        let next : Bool ←
          if b1
          then
            do
            let s1 ← seed_engine.relay.firm.Relay.views relay1
            let i := Slice.len s1
            ok (i > 1#usize)
          else ok false
        let «end» ←
          watch.Watch.send
            { self1 with stage := (watch.Stage.Batch relay1 layout next) }
            letter.STEP replies
        ok («end»,
          { self1 with stage := (watch.Stage.Batch relay1 layout next) })
  | core.result.Result.Err «end» => ok («end», self1)

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::go]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.go
  (self : watch.Watch) (group : frazil.key.Group) (stage : watch.Stage)
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (watch.Next × watch.Watch)
  := do
  match stage with
  | watch.Stage.Batch relay layout locked =>
    watch.Watch.in_batch self group (relay, layout, locked) messages
  | watch.Stage.Dead _ _ _ => ok (watch.Next.End 0#u32 0#u32, self)
  | watch.Stage.Run relay opening =>
    let s := alloc.vec.Vec.deref messages
    watch.Watch.in_run self (relay, opening) s
  | watch.Stage.Passed =>
    let s := alloc.vec.Vec.deref messages
    watch.Watch.committed self group s
  | watch.Stage.Sums bytes =>
    let s := alloc.vec.Vec.deref messages
    watch.Watch.summed self group bytes s
  | watch.Stage.Keys => ok (watch.Next.End 0#u32 0#u32, self)
  | watch.Stage.Over => ok (watch.Next.End 0#u32 0#u32, self)

/-- [frazil_robust::watch::beside]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.beside (next : watch.Next) (late : Std.U32) : Result watch.Next := do
  match next with
  | watch.Next.Send _ _ _ =>
    if late != 0#u32
    then ok (watch.Next.End 0#u32 late)
    else ok next
  | watch.Next.After _ _ _ _ =>
    if late != 0#u32
    then ok (watch.Next.End 0#u32 late)
    else ok next
  | watch.Next.Done _ _ =>
    if late != 0#u32
    then ok (watch.Next.End 0#u32 late)
    else ok next
  | watch.Next.Accounts _ _ =>
    if late != 0#u32
    then ok (watch.Next.End 0#u32 late)
    else ok next
  | watch.Next.End named more =>
    let i ← lift (~~~ late)
    let i1 ← lift (named &&& i)
    let i2 ← lift (more ||| late)
    ok (watch.Next.End i1 i2)

/-- [frazil_robust::watch::came]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.came
  (got : Slice (Option (alloc.vec.Vec Std.U8))) (j : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option
      (alloc.vec.Vec Std.U8))) got j
  match o with
  | none => ok none
  | some o1 =>
    match o1 with
    | none => ok none
    | some x =>
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 x
      ok (some v)

/-- [frazil_robust::watch::gather]: loop body 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.watch.gather_loop.body
  (got : Slice (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (late : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.U32) ((alloc.vec.Vec (alloc.vec.Vec Std.U8))
    × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (messages, late))
  | some i =>
    let i1 ← Slice.index_usize all i
    let o1 ← watch.came got i1
    match o1 with
    | none =>
      let messages1 ← alloc.vec.Vec.push messages (alloc.vec.Vec.new Std.U8)
      let i2 ← Slice.index_usize all i
      let i3 ← 1#u32 <<< i2
      let late1 ← lift (late ||| i3)
      ok (cont (iter1, messages1, late1))
    | some x =>
      let messages1 ← alloc.vec.Vec.push messages x
      ok (cont (iter1, messages1, late))

/-- [frazil_robust::watch::gather]: loop 0:
    Source: 'frazil-robust/src/watch.rs' -/
@[rust_loop]
def _root_.frazil_robust.watch.gather_loop
  (iter : core.ops.range.Range Std.Usize)
  (got : Slice (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize)
  (messages : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (late : Std.U32) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.U32)
  := do
  loop
    (fun (iter1, messages1, late1) => watch.gather_loop.body got all iter1
      messages1 late1)
    (iter, messages, late)

/-- [frazil_robust::watch::gather]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.gather
  (got : Slice (Option (alloc.vec.Vec Std.U8))) (all : Slice Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.U32)
  := do
  let i := Slice.len all
  watch.gather_loop { start := 0#usize, «end» := i } got all (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U8)) 0#u32

/-- [frazil_robust::watch::{frazil_robust::watch::Watch}::round]:
    Source: 'frazil-robust/src/watch.rs' -/
def _root_.frazil_robust.watch.Watch.round
  (self : watch.Watch)
  (p : (frazil.key.Group × seed_engine.firm.claims.Roster)) (active : Std.U32)
  (got : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (watch.Next × watch.Watch)
  := do
  let (group, roster) := p
  let i ← items.Source.preparers self.source
  let v ← seed_engine.program.members i
  let s := alloc.vec.Vec.deref v
  let (messages, late) ← watch.gather got s
  let (s1, s2) := core.mem.replace self.stage watch.Stage.Over
  match s1 with
  | watch.Stage.Batch _ _ _ =>
    let (n, self1) ← watch.Watch.go { self with stage := s2 } group s1 messages
    let n1 ← watch.beside n late
    ok (n1, self1)
  | watch.Stage.Dead search aid asked =>
    watch.Watch.in_search { self with stage := s2 } roster (search, aid, asked)
      active got
  | watch.Stage.Run _ _ =>
    let (n, self1) ← watch.Watch.go { self with stage := s2 } group s1 messages
    let n1 ← watch.beside n late
    ok (n1, self1)
  | watch.Stage.Passed =>
    let (n, self1) ←
      watch.Watch.go { self with stage := s2 } group watch.Stage.Passed
        messages
    let n1 ← watch.beside n late
    ok (n1, self1)
  | watch.Stage.Sums _ =>
    let (n, self1) ← watch.Watch.go { self with stage := s2 } group s1 messages
    let n1 ← watch.beside n late
    ok (n1, self1)
  | watch.Stage.Keys =>
    let s3 := alloc.vec.Vec.deref messages
    watch.Watch.single { self with stage := s2 } group s3 late
  | watch.Stage.Over =>
    let (n, self1) ←
      watch.Watch.go { self with stage := s2 } group watch.Stage.Over messages
    let n1 ← watch.beside n late
    ok (n1, self1)

end frazil_robust
