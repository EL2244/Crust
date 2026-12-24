-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDispute.Types
import Rust.SeedEngineDispute.Funs.CheckTrace
import Rust.SeedEngineDispute.Funs.FirmDispute
import Rust.SeedEngineDispute.Funs.FirmDisputeAnswer
import Rust.SeedEngineDispute.Funs.FirmDisputeAsks
import Rust.SeedEngineDispute.Funs.FirmDisputeField
import Rust.SeedEngineDispute.Funs.FirmDisputeSums
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::run::dead::open]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.open (x : store.Data) : Result Unit := do
  let s ← store.Data.words x
  ct.open_slice core.marker.CopyU64 s
  let s1 ← store.Data.residues x
  ct.open_slice core.marker.CopyU32 s1
  let s2 ← store.Data.k x
  ct.open_slice k.K.Insts.CoreMarkerCopy s2
  let s3 ← store.Data.f x
  ct.open_slice fq.F.Insts.CoreMarkerCopy s3
  let s4 ← store.Data.p x
  ct.open_slice fp.P.Insts.CoreMarkerCopy s4
  let s5 ← store.Data.wide x
  ct.open_slice core.marker.CopyU64 s5
  let s6 ← store.Data.l x
  ct.open_slice lam.Lam.Insts.CoreMarkerCopy s6

/-- [seed_engine::run::dead::again]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.again
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize) (set : Std.U32)
  (key : Array Std.U8 32#usize) :
  Result Bool
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ set ]))
  let v ← firm.crew.sums keys1 kid s
  let now ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) now
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) v1 0#usize
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice key)
  hash.same s1 s2

/-- [seed_engine::run::dead::{seed_engine::run::Run}::open_batch]: loop body 0:
    Source: 'seed-engine/src/run/dead.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.dead.Run.open_batch_loop.body
  (v : alloc.vec.Vec store.Data) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data) v
        i
    run.dead.open d
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) v1 i
    let v2 := index_mut_back store.Data.None
    ok (cont (iter1, v2))

/-- [seed_engine::run::dead::{seed_engine::run::Run}::open_batch]: loop 0:
    Source: 'seed-engine/src/run/dead.rs' -/
@[rust_loop]
def _root_.seed_engine.run.dead.Run.open_batch_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec store.Data)
  (v1 : alloc.vec.Vec store.Data) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, v2) => run.dead.Run.open_batch_loop.body v iter1 v2)
    (iter, v1)

/-- [seed_engine::run::dead::{seed_engine::run::Run}::open_batch]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.open_batch
  (self : run.Run) : Result ((core.result.Result Unit Abort) × run.Run) := do
  let b := core.option.Option.is_none self.firm
  if b
  then ok (core.result.Result.Err Abort.Order, self)
  else
    if self.plan.run
    then ok (core.result.Result.Err Abort.Order, self)
    else
      let phase ← run.firm.Run.phase self
      let b1 ←
        run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
          run.firm.Phase.Locked
      let b2 ←
        run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
          run.firm.Phase.Ready
      let i ← firm.rule.LOCK
      let b3 ← run.Run.holds self i
      let b4 ←
        run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
          run.firm.Phase.Working
      let b5 ←
        run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
          run.firm.Phase.Closed
      if (b4 || b5) || ((b1 || b2) && (¬ b3))
      then
        let (s, state_mut_back) ← run.firm.Run.state_mut self
        let s1 ← run.firm.State.kill s
        let self1 := state_mut_back s1
        let i1 := alloc.vec.Vec.len self1.store.points
        let v ←
          run.dead.Run.open_batch_loop { start := 0#usize, «end» := i1 }
            self1.store.points self1.store.values
        let cache ← firm.dispute.sums.Cache.new self1.plan
        ok (core.result.Result.Ok (),
          {
            self1
              with
              store := { self1.store with values := v },
              dead :=
                (some
                  {
                    asked := 0#usize,
                    cache,
                    k := none,
                    f := none,
                    p := none,
                    l := none
                  })
          })
      else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::run::dead::{seed_engine::run::Run}::view]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.view (self : run.Run) : Result firm.dispute.sums.View := do
  let s ← run.firm.Run.views self
  ok
    {
      plan := self.plan,
      store := self.store,
      rid := self.rid,
      views := s,
      without := self.without
    }

/-- [seed_engine::run::dead::{seed_engine::run::Run}::searched]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.searched
  (self : run.Run) (keys1 : keys.Keys) : Result Bool := do
  let b := core.option.Option.is_some self.dead
  if b
  then
    let p ← run.firm.Run.phase self
    let b1 ←
      run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p run.firm.Phase.Dead
    if b1
    then
      let b2 ← run.Run.fits self keys1
      if b2
      then
        let i ← program.Plan.impl.rounds self.plan
        let s ← run.firm.Run.sent self i
        let b3 ← core.slice.Slice.is_empty s
        if b3
        then ok false
        else
          let s1 := alloc.vec.Vec.deref self.store.publics
          firm.dispute.all_there s1
      else ok false
    else ok false
  else ok false

/-- [seed_engine::run::dead::{seed_engine::run::Run}::word]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.word
  {T : Type} (firmdisputefieldWholeInst : firm.dispute.field.Whole T)
  (self : run.Run) (keys1 : keys.Keys) (test : Std.Usize) :
  Result T
  := do
  let i ← program.Plan.impl.rounds self.plan
  let i1 ← i - 1#usize
  let words ← run.firm.Run.words self keys1 i1
  let r ← firmdisputefieldWholeInst.RING
  let base ← firm.dispute.field.Base.of self.plan.terms r
  let a := Array.repeat 8#usize 0#u64
  let a1 ←
    firm.dispute.field.Base.weight base self.plan.parties.preparers self.me a
  let weight ← firmdisputefieldWholeInst.small base a1
  let d ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
      words test
  let s ← firmdisputefieldWholeInst.checkBigInst.WholeInst.of d
  let t ← Slice.index_usize s 0#usize
  let t1 ← firmdisputefieldWholeInst.checkBigInst.WholeInst.times weight t
  ct.open firmdisputefieldWholeInst.checkBigInst.WholeInst.coremarkerCopyInst
    t1

/-- [seed_engine::run::dead::{seed_engine::run::Run}::work]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.work
  {T : Type} (firmdisputefieldWholeInst : firm.dispute.field.Whole T)
  (self : run.Run) (keys1 : keys.Keys) («at» : Std.Usize) :
  Result (run.dead.Work T)
  := do
  let v ← run.dead.Run.view self
  let s ← firm.dispute.asks.tests self.plan
  let test ← Slice.index_usize s «at»
  let gap ← run.firm.Run.gap self 0#usize «at»
  let replay ←
    check.trace.replay self.plan test (self.store, gap) v.views (self.me,
      self.without)
  let p ← firm.dispute.asks.Public.new firmdisputefieldWholeInst v «at»
  let t ← run.dead.Run.word firmdisputefieldWholeInst self keys1 «at»
  ok { known := p, replay, gap, word := t }

/-- [seed_engine::run::dead::{seed_engine::run::Run}::answer]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.answer
  {T : Type} {H : Type} (firmdisputefieldWholeInst : firm.dispute.field.Whole
  T) (firmdisputeHeldInst : firm.dispute.Held H) (self : run.Run) (held : H)
  (cache : firm.dispute.sums.Cache) (work : run.dead.Work T)
  (ask : firm.dispute.asks.Ask) :
  Result ((Option (alloc.vec.Vec Std.U8)) × firm.dispute.sums.Cache ×
    (run.dead.Work T))
  := do
  let s ← run.firm.Run.state self
  match s.crew with
  | none => ok (none, cache, work)
  | some crew =>
    let gap ← firmdisputefieldWholeInst.checkBigInst.WholeInst.of work.gap
    let v ← run.dead.Run.view self
    let (o, cache1, p) ←
      firm.dispute.answer.Own.answer firmdisputefieldWholeInst
        firmdisputeHeldInst
        {
          me := self.me,
          setup := self.setup,
          crew,
          replay := work.replay,
          word := work.word,
          gap
        } v cache held work.known ask
    ok (o, cache1, { work with known := p })

/-- [seed_engine::run::dead::{seed_engine::run::Run}::claims]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.claims
  {T : Type} {H : Type} (firmdisputefieldWholeInst : firm.dispute.field.Whole
  T) (firmdisputeHeldInst : firm.dispute.Held H) (self : run.Run)
  (p : (keys.Keys × H)) (cache : firm.dispute.sums.Cache)
  (work : Option (run.dead.Work T)) (ask : firm.dispute.asks.Ask) :
  Result ((Option (alloc.vec.Vec Std.U8)) × firm.dispute.sums.Cache × (Option
    (run.dead.Work T)))
  := do
  let (keys1, held) := p
  let b := core.option.Option.is_none work
  let (work1, ask1) ←
    if b
    then
      do
      let w ← run.dead.Run.work firmdisputefieldWholeInst self keys1 ask.test
      ok (some w, ask)
    else ok (work, ask)
  match work1 with
  | none => ok (none, cache, none)
  | some work2 =>
    let (o, cache1, work3) ←
      run.dead.Run.answer firmdisputefieldWholeInst firmdisputeHeldInst self
        held cache work2 ask1
    ok (o, cache1, some work3)

/-- [seed_engine::run::dead::{seed_engine::run::Run}::sworn]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.sworn
  (self : run.Run) (keys1 : keys.Keys)
  (p : (firm.claims.Signer × (Array Std.U8 64#usize)))
  (ask : firm.dispute.asks.Ask) :
  Result ((Option (alloc.vec.Vec Std.U8)) × firm.claims.Signer)
  := do
  let (signer, kid) := p
  let s ← run.firm.Run.state self
  match s.crew with
  | none => ok (none, signer)
  | some crew =>
    let v ← run.dead.Run.view self
    let s1 := alloc.vec.Vec.deref crew.sets
    let i ← Array.index_usize ask.n 0#usize
    let i1 ← Array.index_usize ask.n 1#usize
    let i2 ← Array.index_usize ask.n 2#usize
    let o ← firm.dispute.answer.quarrel v s1 (Array.make 3#usize [ i, i1, i2 ])
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o1 ← firm.crew.Crew.of crew val.set
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let good ← run.dead.again keys1 crew.kid val.set val1
        if good
        then
          let out ← firm.spot.Spot.value val self.setup val1
          let s2 := alloc.vec.Vec.deref out
          ct.open_slice core.marker.CopyU8 s2
          let a ← firm.spot.Spot.digest val self.setup
          let s3 := alloc.vec.Vec.deref out
          let (signature, signer1) ←
            firm.claims.Signer.sign signer kid firm.claims.Tag.Claim a s3
          let s4 := alloc.vec.Vec.deref signature
          let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
          ok (some out1, signer1)
        else ok (none, signer)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o2 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U8) residual
        ok (o2, signer)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o1 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec Std.U8) residual
      ok (o1, signer)

/-- [seed_engine::run::dead::{seed_engine::run::Run}::in_ring]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.in_ring
  {H : Type} (firmdisputeHeldInst : firm.dispute.Held H) (self : run.Run)
  («by» : (keys.Keys × H)) (dead : run.dead.Dead) (ask : firm.dispute.asks.Ask)
  :
  Result ((Option (alloc.vec.Vec Std.U8)) × run.dead.Dead)
  := do
  let s ← firm.dispute.asks.tests self.plan
  let t ← Slice.index_usize s ask.test
  match t.ring with
  | program.Ring.Bit =>
    let (o, c, o1) ←
      run.dead.Run.claims fp.P.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.p ask
    ok (o, { dead with cache := c, p := o1 })
  | program.Ring.Residue =>
    let (o, c, o1) ←
      run.dead.Run.claims fp.P.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.p ask
    ok (o, { dead with cache := c, p := o1 })
  | program.Ring.K =>
    let (o, c, o1) ←
      run.dead.Run.claims k.K.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.k ask
    ok (o, { dead with cache := c, k := o1 })
  | program.Ring.F =>
    let (o, c, o1) ←
      run.dead.Run.claims fq.F.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.f ask
    ok (o, { dead with cache := c, f := o1 })
  | program.Ring.Z _ =>
    let (o, c, o1) ←
      run.dead.Run.claims fp.P.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.p ask
    ok (o, { dead with cache := c, p := o1 })
  | program.Ring.L _ =>
    let (o, c, o1) ←
      run.dead.Run.claims lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.l ask
    ok (o, { dead with cache := c, l := o1 })
  | program.Ring.P =>
    let (o, c, o1) ←
      run.dead.Run.claims fp.P.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.p ask
    ok (o, { dead with cache := c, p := o1 })
  | program.Ring.Six =>
    let (o, c, o1) ←
      run.dead.Run.claims fp.P.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.p ask
    ok (o, { dead with cache := c, p := o1 })
  | program.Ring.Short =>
    let (o, c, o1) ←
      run.dead.Run.claims fp.P.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.p ask
    ok (o, { dead with cache := c, p := o1 })
  | program.Ring.P26 =>
    let (o, c, o1) ←
      run.dead.Run.claims fp.P.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.p ask
    ok (o, { dead with cache := c, p := o1 })
  | program.Ring.Large =>
    let (o, c, o1) ←
      run.dead.Run.claims fp.P.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.p ask
    ok (o, { dead with cache := c, p := o1 })
  | program.Ring.Large6 =>
    let (o, c, o1) ←
      run.dead.Run.claims fp.P.Insts.Seed_engineFirmDisputeFieldWhole
        firmdisputeHeldInst self «by» dead.cache dead.p ask
    ok (o, { dead with cache := c, p := o1 })

/-- [seed_engine::run::dead::{seed_engine::run::Run}::reply]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.reply
  {H : Type} (firmdisputeHeldInst : firm.dispute.Held H) (self : run.Run)
  («by» : (keys.Keys × H))
  (signer : (firm.claims.Signer × (Array Std.U8 64#usize)))
  (dead : run.dead.Dead) (ask : firm.dispute.asks.Ask) :
  Result ((Option (alloc.vec.Vec Std.U8)) × firm.claims.Signer × run.dead.Dead)
  := do
  let (k1, _) := «by»
  let (signer1, _) := signer
  if dead.asked > firm.dispute.MOST_QUESTIONS
  then ok (none, signer1, dead)
  else
    if ask.kind = firm.dispute.asks.CLAIM
    then
      let (o, signer2) ← run.dead.Run.sworn self k1 signer ask
      ok (o, signer2, dead)
    else
      let (o, dead1) ←
        run.dead.Run.in_ring firmdisputeHeldInst self «by» dead ask
      ok (o, signer1, dead1)

/-- [seed_engine::run::dead::{seed_engine::run::Run}::claim]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.claim
  {H : Type} (firmdisputeHeldInst : firm.dispute.Held H) (self : run.Run)
  (keys1 : keys.Keys) (signer : (firm.claims.Signer × (Array Std.U8 64#usize)))
  (held : H) (question : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run ×
    firm.claims.Signer)
  := do
  let (signer1, _) := signer
  let o ← firm.dispute.asks.Ask.decode question
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed, self, signer1)
  | some ask =>
    let b ← run.dead.Run.searched self keys1
    if b
    then
      let s ← firm.dispute.asks.tests self.plan
      let i := Slice.len s
      if ask.test >= i
      then ok (core.result.Result.Err Abort.Order, self, signer1)
      else
        let (o1, o2) := core.option.Option.take self.dead
        match o1 with
        | none =>
          ok (core.result.Result.Err Abort.Order, { self with dead := o2 },
            signer1)
        | some dead =>
          let i1 ← dead.asked + 1#usize
          let (out, signer2, dead1) ←
            run.dead.Run.reply firmdisputeHeldInst { self with dead := o2 }
              (keys1, held) signer { dead with asked := i1 } ask
          let r ← core.option.Option.ok_or out Abort.Order
          ok (r, { self with dead := (some dead1) }, signer2)
    else ok (core.result.Result.Err Abort.Order, self, signer1)

/-- [seed_engine::run::dead::{seed_engine::run::Run}::lane]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.lane
  {T : Type} (firmdisputefieldWholeInst : firm.dispute.field.Whole T)
  (self : run.Run) (cache : firm.dispute.sums.Cache) (w : program.Wire)
  (lane : Std.Usize) :
  Result store.Data
  := do
  let r ← firmdisputefieldWholeInst.RING
  let base ← firm.dispute.field.Base.of self.plan.terms r
  let v ← run.dead.Run.view self
  let v1 ← firm.dispute.sums.point firmdisputefieldWholeInst v cache w lane
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      self.plan.nodes w
  firm.dispute.sums.Value.data firmdisputefieldWholeInst v1 base n.ring

/-- [seed_engine::run::dead::{seed_engine::run::Run}::revealed]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.revealed
  (self : run.Run) (keys1 : keys.Keys) :
  Result (core.result.Result store.Data Abort)
  := do
  let b := core.option.Option.is_some self.firm
  let (p, sent) ←
    if b
    then
      do
      let (b1, b2) ←
        if self.plan.run
        then ok (true, false)
        else
          do
          let b3 ← run.Run.fits self keys1
          let b4 : Bool ←
            if b3
            then
              do
              let s ← run.firm.Run.sent self 0#usize
              let i := Slice.len s
              ok (i = 64#usize)
            else ok false
          ok (false, b4)
      ok ({ self.plan with run := b1 }, b2)
    else ok (self.plan, false)
  if sent
  then
    let s ← run.firm.Run.sent { self with plan := p } 0#usize
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := 32#usize }
    store.Data.decode program.Ring.K 1#usize s1
  else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::run::dead::first]: loop body 0:
    Source: 'seed-engine/src/run/dead.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.dead.first_loop.body
  (rings : Slice program.Ring) (ring : program.Ring)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b := core.option.Option.is_none out
    if b
    then
      let r ← Slice.index_usize rings i
      let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq r ring
      if b1
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::run::dead::first]: loop 0:
    Source: 'seed-engine/src/run/dead.rs' -/
@[rust_loop]
def _root_.seed_engine.run.dead.first_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (ring : program.Ring) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => run.dead.first_loop.body rings ring iter1 out1)
    (iter, out)

/-- [seed_engine::run::dead::first]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.first
  (rings : Slice program.Ring) (ring : program.Ring) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len rings
  run.dead.first_loop { start := 0#usize, «end» := i } rings ring none

/-- [seed_engine::run::dead::{seed_engine::run::Run}::word_in]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.word_in
  (self : run.Run) (keys1 : keys.Keys) (ring : program.Ring) :
  Result (core.result.Result store.Data Abort)
  := do
  let v ← program.firm.Plan.rings_of self.plan 0#usize
  let s := alloc.vec.Vec.deref v
  let o ← run.dead.first s ring
  match o with
  | none => ok (core.result.Result.Err Abort.Order)
  | some i =>
    match ring with
    | program.Ring.Bit =>
      let p ←
        run.dead.Run.word fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.P ret))
    | program.Ring.Residue =>
      let p ←
        run.dead.Run.word fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.P ret))
    | program.Ring.K =>
      let k1 ←
        run.dead.Run.word k.K.Insts.Seed_engineFirmDisputeFieldWhole self keys1
          i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ k1 ] : Array k.K
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.K ret))
    | program.Ring.F =>
      let f ←
        run.dead.Run.word fq.F.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array fq.F
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.F ret))
    | program.Ring.Z _ =>
      let p ←
        run.dead.Run.word fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.P ret))
    | program.Ring.L _ =>
      let l ←
        run.dead.Run.word lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ l ] : Array lam.Lam
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.L ret))
    | program.Ring.P =>
      let p ←
        run.dead.Run.word fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.P ret))
    | program.Ring.Six =>
      let p ←
        run.dead.Run.word fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.P ret))
    | program.Ring.Short =>
      let p ←
        run.dead.Run.word fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.P ret))
    | program.Ring.P26 =>
      let p ←
        run.dead.Run.word fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.P ret))
    | program.Ring.Large =>
      let p ←
        run.dead.Run.word fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.P ret))
    | program.Ring.Large6 =>
      let p ←
        run.dead.Run.word fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
          keys1 i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P
          1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (core.result.Result.Ok (store.Data.P ret))

/-- [seed_engine::run::dead::{seed_engine::run::Run}::lane_of]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.lane_of
  (self : run.Run) (cache : firm.dispute.sums.Cache) (w : program.Wire)
  (lane : Std.Usize) :
  Result (core.result.Result store.Data Abort)
  := do
  let i := alloc.vec.Vec.len self.plan.nodes
  if w >= i
  then ok (core.result.Result.Err Abort.Order)
  else
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        self.plan.nodes w
    if lane >= n.count
    then ok (core.result.Result.Err Abort.Order)
    else
      let b ← firm.dispute.sums.basic self.plan w
      if b
      then
        let n1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) self.plan.nodes w
        match n1.ring with
        | program.Ring.Bit =>
          let d ←
            run.dead.Run.lane k.K.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.Residue =>
          let d ←
            run.dead.Run.lane fq.F.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.K =>
          let d ←
            run.dead.Run.lane k.K.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.F =>
          let d ←
            run.dead.Run.lane fq.F.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.Z _ =>
          let d ←
            run.dead.Run.lane lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole
              self cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.L _ =>
          let d ←
            run.dead.Run.lane lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole
              self cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.P =>
          let d ←
            run.dead.Run.lane fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.Six =>
          let d ←
            run.dead.Run.lane fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.Short =>
          let d ←
            run.dead.Run.lane fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.P26 =>
          let d ←
            run.dead.Run.lane fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.Large =>
          let d ←
            run.dead.Run.lane fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
        | program.Ring.Large6 =>
          let d ←
            run.dead.Run.lane fp.P.Insts.Seed_engineFirmDisputeFieldWhole self
              cache w lane
          ok (core.result.Result.Ok d)
      else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::run::dead::{seed_engine::run::Run}::carried]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.carried
  {H : Type} (firmdisputeHeldInst : firm.dispute.Held H) (self : run.Run)
  (held : H) (ring : program.Ring) (number : Std.Usize) :
  Result (core.result.Result store.Data Abort)
  := do
  let b ← program.Ring.whole ring
  if b
  then ok (core.result.Result.Err Abort.Order)
  else
    let base ← firm.dispute.field.Base.of self.plan.terms ring
    let o ← firm.dispute.sums.carried firmdisputeHeldInst held ring number
    match o with
    | none => ok (core.result.Result.Err Abort.Order)
    | some x =>
      let d ←
        firm.dispute.sums.Value.data k.K.Insts.Seed_engineFirmDisputeFieldWhole
          { small := x, whole := k.K.ZERO } base ring
      ok (core.result.Result.Ok d)

/-- [seed_engine::run::dead::{seed_engine::run::Run}::basic]:
    Source: 'seed-engine/src/run/dead.rs' -/
def _root_.seed_engine.run.dead.Run.basic
  {H : Type} (firmdisputeHeldInst : firm.dispute.Held H) (self : run.Run)
  (keys1 : keys.Keys) (held : H) (row : firm.dispute.Basic) :
  Result (core.result.Result store.Data Abort)
  := do
  let b ←
    firm.dispute.Basic.Insts.CoreCmpPartialEqBasic.eq row
      firm.dispute.Basic.Join
  if b
  then run.dead.Run.revealed self keys1
  else
    let b1 ← run.dead.Run.searched self keys1
    match self.dead with
    | none => ok (core.result.Result.Err Abort.Order)
    | some dead =>
      if b1
      then
        match row with
        | firm.dispute.Basic.Join => ok (core.result.Result.Err Abort.Order)
        | firm.dispute.Basic.Word ring => run.dead.Run.word_in self keys1 ring
        | firm.dispute.Basic.Lane w lane =>
          run.dead.Run.lane_of self dead.cache w lane
        | firm.dispute.Basic.Carried ring number =>
          run.dead.Run.carried firmdisputeHeldInst self held ring number
      else ok (core.result.Result.Err Abort.Order)

end seed_engine
