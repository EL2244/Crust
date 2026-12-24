-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
import Rust.SeedEngineAccount.Funs.CheckProve
import Rust.SeedEngineAccount.Funs.FirmAccountCourse
import Rust.SeedEngineAccount.Funs.FirmAccountForms
import Rust.SeedEngineAccount.Funs.FirmAccountRecord
import Rust.SeedEngineAccount.Funs.FirmAccountRows
import Rust.SeedEngineAccount.Funs.FirmAccountSides
import Rust.SeedEngineAccount.Funs.FirmMirror
import Rust.SeedEngineAccount.Funs.FirmProbe
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::form]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.form
  (self : firm.account.sheet.Sheet) : Result (Array Std.U8 64#usize) := do
  let s := alloc.vec.Vec.deref self.named
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  hash.digest (Rust.toStr "seed-engine/firm-rows") s1

/-- [seed_engine::firm::account::sheet::owner]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.owner
  (keys1 : Option keys.Keys) :
  Result (Option ((Array Std.U8 64#usize) × Std.Usize))
  := do
  match keys1 with
  | none => ok none
  | some keys2 => ok (some (keys2.name, keys2.me))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::fits]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.fits
  (self : firm.account.sheet.Sheet) (keys1 : Option keys.Keys) :
  Result Bool
  := do
  let o ← firm.account.sheet.owner keys1
  core.option.Option.Insts.CoreCmpPartialEqOption.eq
    (Pair.Insts.CoreCmpPartialEqPair (Array.Insts.CoreCmpPartialEqArray
    64#usize core.cmp.PartialEqU8) core.cmp.PartialEqUsize) self.owner o

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::new]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.new
  (terms1 : keys.Terms) (j : Std.Usize) (keys1 : Option keys.Keys) :
  Result firm.account.sheet.Sheet
  := do
  let o ← firm.account.sheet.owner keys1
  let b ← check.prove.Book.Insts.CoreDefaultDefault.default
  ok
    {
      terms := terms1,
      j,
      owner := o,
      book := b,
      named := (alloc.vec.Vec.new Std.U8),
      without := 0#u64
    }

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::test]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.test
  (self : firm.account.sheet.Sheet) (p : (program.Plan × store.Store))
  (p1 : (Std.Usize × Std.Usize)) (views : Slice (Array Std.U8 64#usize))
  (opened : Slice store.Data) (left : firm.account.course.Left) :
  Result ((core.result.Result Std.Usize Abort) × firm.account.sheet.Sheet ×
    firm.account.course.Left)
  := do
  let (plan, store1) := p
  let (c, t) := p1
  let s ← program.firm.Plan.tallies plan
  let t1 ← Slice.index_usize s c
  let test ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.firm.Test) t1.tests t
  let (these, left1) ← firm.account.course.Left.of left test t
  let len := alloc.vec.Vec.len test.lasts
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      store.Data) opened { «end» := len }
  let b := core.option.Option.is_none self.owner
  let s2 := alloc.vec.Vec.deref these
  let (r, b1) ←
    check.prove.Book.told self.book
      {
        plan,
        store := store1,
        test,
        check := c,
        j := self.j,
        views,
        opened := s1,
        shadow := b,
        rest := s2,
        without := self.without
      }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok len, { self with book := b1 }, left1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame Abort) residual
    ok (r1, { self with book := b1 }, left1)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::tests]: loop body 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sheet.Sheet.tests_loop.body
  (c : Std.Usize) (plan : program.Plan) (store1 : store.Store)
  (views : Slice (Array Std.U8 64#usize)) (opened : Slice store.Data)
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (left : firm.account.course.Left) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.account.sheet.Sheet × firm.account.course.Left × Std.Usize)
    ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.account.course.Left))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, left))
  | some t =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice store.Data) opened
        { start := «at» }
    let (r, self1, left1) ←
      firm.account.sheet.Sheet.test self (plan, store1) (c, t) views s left
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let at1 ← «at» + val
      ok (cont (iter1, self1, left1, at1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, self1, left1))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::tests]: loop 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sheet.Sheet.tests_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (c : Std.Usize) (left : firm.account.course.Left) (plan : program.Plan)
  (store1 : store.Store) (views : Slice (Array Std.U8 64#usize))
  (opened : Slice store.Data) («at» : Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.account.course.Left)
  := do
  loop
    (fun (iter1, self1, left1, at1) => firm.account.sheet.Sheet.tests_loop.body
      c plan store1 views opened iter1 self1 left1 at1)
    (iter, self, left, «at»)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::tests]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.tests
  (self : firm.account.sheet.Sheet) (p : (program.Plan × store.Store))
  (c : Std.Usize) (p1 : ((Slice (Array Std.U8 64#usize)) × (Slice store.Data)))
  (left : firm.account.course.Left) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.account.course.Left)
  := do
  let (plan, store1) := p
  let (views, opened) := p1
  let s ← program.firm.Plan.tallies plan
  let t ← Slice.index_usize s c
  let i := alloc.vec.Vec.len t.tests
  firm.account.sheet.Sheet.tests_loop { start := 0#usize, «end» := i } self c
    left plan store1 views opened 0#usize

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::ends]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.ends
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet) (course : firm.account.course.Course)
  (sent : S) (p : (Std.Usize × Std.Usize)) (words : Slice store.Data)
  (left : firm.account.course.Left) :
  Result ((core.result.Result Unit Abort) × (Slice store.Data) ×
    firm.account.course.Left)
  := do
  let (r, first) := p
  match course.check with
  | none => ok (core.result.Result.Ok (), words, left)
  | some c =>
    if r = course.commit
    then
      let rings ← program.firm.Plan.rings_of course.plan c
      let b := core.option.Option.is_some self.owner
      if b
      then
        let s := alloc.vec.Vec.deref rings
        let (words1, v) ←
          firm.account.sides.end_words self.terms s
            (course.plan.parties.preparers, self.j) words first left.ends
        ok (core.result.Result.Ok (), words1, { left with ends := v })
      else
        let i ← r + 1#usize
        let next ← program.firm.Plan.loads course.plan i
        let i1 ← r + 1#usize
        let message ← recordSentInst.message sent i1 self.j
        let i2 ← r + 1#usize
        let s := alloc.vec.Vec.deref next
        let i3 := alloc.vec.Vec.len next
        let i4 := Slice.len message
        let r1 ← firm.account.record.within course.plan (self.j, i2) s i3 i4
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let («from», «to») := val
          let s1 := alloc.vec.Vec.deref rings
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
              { start := «from», «end» := «to» }
          let r2 ← firm.tally.elements s1 s2
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s3 := alloc.vec.Vec.deref rings
            let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val1)
            let s5 ← firm.account.sides.negate s3 s4
            let val2 := deref_mut_back s5
            ok (core.result.Result.Ok (), words, { left with ends := val2 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r3, words, left)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r2, words, left)
    else ok (core.result.Result.Ok (), words, left)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::star_at]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.star_at
  (self : firm.account.sheet.Sheet) (p : (program.Plan × store.Store))
  (slots : (Std.Usize × Std.Usize)) (t : (Std.Usize × Std.Usize × Std.Usize))
  (wires : alloc.vec.Vec program.Wire) (out : check.prove.Star) :
  Result ((core.result.Result Unit Abort) × (alloc.vec.Vec program.Wire) ×
    check.prove.Star)
  := do
  let (plan, store1) := p
  let (place, slot, «at») := t
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps place
  let factor ← bundle.firm.wide_indicator self.terms self.j slots slot
  match step.form with
  | none => ok (core.result.Result.Err Abort.Order, wires, out)
  | some form =>
    let b ← alloc.vec.Vec.is_empty Global form.products
    if b
    then
      let b1 := core.option.Option.is_some step.mask
      if b1
      then ok (core.result.Result.Err Abort.Order, wires, out)
      else
        let b2 ← alloc.vec.Vec.is_empty Global step.parts
        if b2
        then
          let out1 ←
            firm.account.rows.star_linear store1 form.linear step.count factor
              «at» out
          match form.star with
          | none => ok (core.result.Result.Ok (), wires, out1)
          | some p1 =>
            let (left, right) := p1
            let len ← program.Plan.count plan right
            let all ← program.Plan.count plan left
            let (number, wires1, v) ←
              firm.account.rows.star_right store1 right wires out1.rights
            let d ← store.Store.point store1 left
            let s ← store.Data.wide d
            let out2 ←
              firm.account.rows.star_lefts s (all, len) factor («at», number)
                { out1 with rights := v }
            ok (core.result.Result.Ok (), wires1, out2)
        else ok (core.result.Result.Err Abort.Order, wires, out)
    else ok (core.result.Result.Err Abort.Order, wires, out)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::stars]: loop body 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sheet.Sheet.stars_loop.body
  (self : firm.account.sheet.Sheet) (slots : (Std.Usize × Std.Usize))
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (plan : program.Plan)
  (store1 : store.Store) (iter : core.ops.range.Range Std.Usize)
  (out : check.prove.Star) (wires : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × check.prove.Star ×
    (alloc.vec.Vec program.Wire)) ((core.result.Result Unit Abort) ×
    check.prove.Star))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), out))
  | some k1 =>
    let t ← Slice.index_usize steps k1
    let (r, wires1, out1) ←
      firm.account.sheet.Sheet.star_at self (plan, store1) slots t wires out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, out1, wires1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, out1))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::stars]: loop 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sheet.Sheet.stars_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (slots : (Std.Usize × Std.Usize))
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (out : check.prove.Star)
  (plan : program.Plan) (store1 : store.Store)
  (wires : alloc.vec.Vec program.Wire) :
  Result ((core.result.Result Unit Abort) × check.prove.Star)
  := do
  loop
    (fun (iter1, out1, wires1) => firm.account.sheet.Sheet.stars_loop.body self
      slots steps plan store1 iter1 out1 wires1)
    (iter, out, wires)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::stars]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.stars
  (self : firm.account.sheet.Sheet) (p : (program.Plan × store.Store))
  (slots : (Std.Usize × Std.Usize))
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (out : check.prove.Star)
  :
  Result ((core.result.Result Unit Abort) × check.prove.Star)
  := do
  let (plan, store1) := p
  let i := Slice.len steps
  firm.account.sheet.Sheet.stars_loop { start := 0#usize, «end» := i } self
    slots steps out plan store1 (alloc.vec.Vec.new program.Wire)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::star]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.star
  (self : firm.account.sheet.Sheet) (p : (program.Plan × store.Store))
  (load : program.firm.Load) (other : store.Data) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  let e ← keys.Terms.small self.terms
  match load.carry with
  | program.firm.Carry.Packed steps =>
    let s ← store.Data.wide other
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let b ←
      core.cmp.PartialEq.ne.trait_default
        program.Ring.Insts.CoreCmpPartialEqRing load.ring (program.Ring.Z
        17#usize)
    if b
    then ok (core.result.Result.Err Abort.Order, self)
    else
      let i := alloc.vec.Vec.len v
      let i1 ← e.m * load.ask.count
      if i != i1
      then ok (core.result.Result.Err Abort.Order, self)
      else
        let s1 := alloc.vec.Vec.deref steps
        let (r, out) ←
          firm.account.sheet.Sheet.stars self p load.ask.slots s1
            {
              e,
              lin := v,
              lefts :=
                (alloc.vec.Vec.new
                  (Std.Usize
                  ×
                  Std.Usize
                  ×
                  (alloc.vec.Vec
                  Std.U64))),
              rights := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
            }
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v1 ← alloc.vec.Vec.push self.book.stars out
          ok (core.result.Result.Ok (),
            { self with book := { self.book with stars := v1 } })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r1, self)
  | program.firm.Carry.Plain _ => ok (core.result.Result.Err Abort.Order, self)
  | program.firm.Carry.Bare _ => ok (core.result.Result.Err Abort.Order, self)
  | program.firm.Carry.List _ => ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::add_one]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.add_one
  (self : firm.account.sheet.Sheet) (ring : program.Ring) (rows : store.Data)
  (p : ((Array k.K 8#usize) × Std.Usize)) (i : Std.Usize) :
  Result ((core.result.Result Std.Usize Abort) × firm.account.sheet.Sheet)
  := do
  let (z, m) := p
  match ring with
  | program.Ring.Bit =>
    match rows with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words x =>
      let s := alloc.vec.Vec.deref x
      let k1 ← firm.tally.lift z m s i
      let (i1, r) ←
        check.prove.Rows.row k.K.Insts.ZeroizeDefaultIsZeroes self.book.k k1
      ok (core.result.Result.Ok i1,
        { self with book := { self.book with k := r } })
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Residue =>
    match rows with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues x =>
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x i
      let f ← fq.F.embed i1
      let (i2, r) ←
        check.prove.Rows.row fq.F.Insts.ZeroizeDefaultIsZeroes self.book.f f
      ok (core.result.Result.Ok i2,
        { self with book := { self.book with f := r } })
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.K =>
    match rows with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K x =>
      let k1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) x i
      let (i1, r) ←
        check.prove.Rows.row k.K.Insts.ZeroizeDefaultIsZeroes self.book.k k1
      ok (core.result.Result.Ok i1,
        { self with book := { self.book with k := r } })
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.F =>
    match rows with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F x =>
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) x i
      let (i1, r) ←
        check.prove.Rows.row fq.F.Insts.ZeroizeDefaultIsZeroes self.book.f f
      ok (core.result.Result.Ok i1,
        { self with book := { self.book with f := r } })
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Z _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.L i1 =>
    match rows with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L x =>
      match i1.val with
      | 22 =>
        let l ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) x
            i
        let (i2, r) ←
          check.prove.Rows.row lam.Lam.Insts.ZeroizeDefaultIsZeroes self.book.b
            l
        ok (core.result.Result.Ok i2,
          { self with book := { self.book with b := r } })
      | _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.P => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Six => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Short =>
    match rows with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues x =>
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x i
      let p1 ← fp.P.embed i1
      let (i2, r) ←
        check.prove.Rows.row fp.P.Insts.ZeroizeDefaultIsZeroes self.book.p p1
      ok (core.result.Result.Ok i2,
        { self with book := { self.book with p := r } })
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.P26 =>
    match rows with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P x =>
      let p1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) x i
      let (i1, r) ←
        check.prove.Rows.row fp.P.Insts.ZeroizeDefaultIsZeroes self.book.p p1
      ok (core.result.Result.Ok i1,
        { self with book := { self.book with p := r } })
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Large =>
    match rows with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide x =>
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x i
      let s ← large.Six.embed i1
      let (i2, r) ←
        check.prove.Rows.row large.Six.Insts.ZeroizeDefaultIsZeroes self.book.g
          s
      ok (core.result.Result.Ok i2,
        { self with book := { self.book with g := r } })
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Large6 =>
    match rows with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large x =>
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice large.Six) x
          i
      let (i1, r) ←
        check.prove.Rows.row large.Six.Insts.ZeroizeDefaultIsZeroes self.book.g
          s
      ok (core.result.Result.Ok i1,
        { self with book := { self.book with g := r } })

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::add_all]: loop body 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sheet.Sheet.add_all_loop.body
  (ring : program.Ring) (rows : store.Data) (m : Std.Usize)
  (z : Array k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (self : firm.account.sheet.Sheet) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.account.sheet.Sheet) ((core.result.Result Unit Abort) ×
    firm.account.sheet.Sheet))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self))
  | some i =>
    let (r, self1) ← firm.account.sheet.Sheet.add_one self ring rows (z, m) i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, self1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, self1))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::add_all]: loop 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sheet.Sheet.add_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (ring : program.Ring) (rows : store.Data) (m : Std.Usize)
  (z : Array k.K 8#usize) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  loop
    (fun (iter1, self1) => firm.account.sheet.Sheet.add_all_loop.body ring rows
      m z iter1 self1)
    (iter, self)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::add_all]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.add_all
  (self : firm.account.sheet.Sheet) (ring : program.Ring) (count : Std.Usize)
  (rows : store.Data) (p : ((Array k.K 8#usize) × Std.Usize)) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  let (z, m) := p
  firm.account.sheet.Sheet.add_all_loop { start := 0#usize, «end» := count }
    self ring rows m z

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::add]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.add
  (self : firm.account.sheet.Sheet) (ring : program.Ring) (count : Std.Usize)
  (rows : store.Data) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  let s ← keys.Terms.small self.terms
  let s1 ← keys.Terms.small self.terms
  let z ← k.K.powers s1
  let b ← firm.account.rows.sized ring s.m count rows
  if b
  then firm.account.sheet.Sheet.add_all self ring count rows (z, s.m)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::factor]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.factor
  (self : firm.account.sheet.Sheet) (load : program.firm.Load)
  (slot : Std.Usize) :
  Result Std.U32
  := do
  match load.carry with
  | program.firm.Carry.Packed _ =>
    bundle.firm.indicator self.terms load.ask.class self.j load.ask.slots slot
  | program.firm.Carry.Plain _ =>
    bundle.firm.weight self.terms load.ask.class load.senders self.j slot
  | program.firm.Carry.Bare _ =>
    bundle.firm.weight self.terms load.ask.class load.senders self.j slot
  | program.firm.Carry.List _ =>
    bundle.firm.weight self.terms load.ask.class load.senders self.j slot

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::factors]: loop body 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sheet.Sheet.factors_loop.body
  (t : keys.Terms) (i : Std.Usize)
  (o : Option ((Array Std.U8 64#usize) × Std.Usize)) (b : check.prove.Book)
  (v : alloc.vec.Vec Std.U8) (i1 : Std.U64) (load : program.firm.Load)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (e : small.Small)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some k1 =>
    let (_, i2, _) ← Slice.index_usize steps k1
    let i3 ←
      firm.account.sheet.Sheet.factor
        { terms := t, j := i, owner := o, book := b, named := v, without := i1
        } load i2
    let i4 ← lift (UScalar.cast .U8 i3)
    let out1 ← firm.account.rows.doubles e i4 out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::factors]: loop 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sheet.Sheet.factors_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (i : Std.Usize)
  (o : Option ((Array Std.U8 64#usize) × Std.Usize)) (b : check.prove.Book)
  (v : alloc.vec.Vec Std.U8) (i1 : Std.U64) (load : program.firm.Load)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (e : small.Small)
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => firm.account.sheet.Sheet.factors_loop.body t i o b v
      i1 load steps e iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::factors]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.factors
  (self : firm.account.sheet.Sheet) (load : program.firm.Load)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec k.K)
  := do
  let e ← keys.Terms.small self.terms
  let i := Slice.len steps
  firm.account.sheet.Sheet.factors_loop { start := 0#usize, «end» := i }
    self.terms self.j self.owner self.book self.named self.without load steps e
    (alloc.vec.Vec.new k.K)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::bits]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.bits
  (self : firm.account.sheet.Sheet) (plan : program.Plan)
  (store1 : store.Store) (load : program.firm.Load) (lin : Slice Std.U64) :
  Result firm.account.sheet.Sheet
  := do
  let e ← keys.Terms.small self.terms
  let steps ← firm.account.course.places plan load
  let z ← k.K.powers e
  let s := alloc.vec.Vec.deref steps
  let factors ← firm.account.sheet.Sheet.factors self load s
  let s1 := alloc.vec.Vec.deref steps
  let s2 := alloc.vec.Vec.deref factors
  let r ←
    firm.account.rows.bit_rows (plan, store1) (z, e.m) (s1, s2) load.ask.count
      lin self.book.k
  ok { self with book := { self.book with k := r } }

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::grid]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.grid
  (self : firm.account.sheet.Sheet) (store1 : store.Store) (d : program.Dot)
  (lin : alloc.vec.Vec Std.U32) (p : ((Option Std.Usize) × (Option Std.Usize)))
  :
  Result firm.account.sheet.Sheet
  := do
  let (ends, reads) := p
  let d1 ← store.Store.point store1 d.left.wire
  let s ← store.Data.residues d1
  let left ← terms.dot.side s d.left d.rows d
  let b := core.option.Option.is_some reads
  let right ← firm.account.rows.right_side store1 d b
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) left
  let s1 := alloc.vec.Vec.deref v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
  let v2 ←
    alloc.vec.Vec.push self.book.grids
      ({
         sizes := (Array.make 4#usize [ d.outer, d.rows, d.cols, d.inner ]),
         left := v1,
         right,
         lin,
         ends,
         reads
       } : check.prove.Grid)
  ok { self with book := { self.book with grids := v2 } }

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::inputs]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.inputs
  (self : firm.account.sheet.Sheet) (store1 : store.Store) (d : program.Dot)
  (inner : alloc.vec.Vec (program.Dot × Std.Usize)) :
  Result (Std.Usize × firm.account.sheet.Sheet × (alloc.vec.Vec (program.Dot ×
    Std.Usize)))
  := do
  let s := alloc.vec.Vec.deref inner
  let o ← firm.account.rows.find s d
  match o with
  | none =>
    let i ← d.rows * d.cols
    let count ← i * d.outer
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
    let self1 ←
      firm.account.sheet.Sheet.grid self store1 d v (some self.book.shorts,
        none)
    let i1 ← self1.book.shorts + count
    let inner1 ← alloc.vec.Vec.push inner (d, self.book.shorts)
    ok (self.book.shorts,
      { self1 with book := { self1.book with shorts := i1 } }, inner1)
  | some «at» => ok («at», self, inner)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::reads]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.reads
  (self : firm.account.sheet.Sheet) (store1 : store.Store)
  (within : Option program.Dot)
  (inner : alloc.vec.Vec (program.Dot × Std.Usize)) :
  Result ((Option Std.Usize) × firm.account.sheet.Sheet × (alloc.vec.Vec
    (program.Dot × Std.Usize)))
  := do
  match within with
  | none => ok (none, self, inner)
  | some d =>
    let (i, self1, inner1) ←
      firm.account.sheet.Sheet.inputs self store1 d inner
    ok (some i, self1, inner1)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::dot]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.dot
  (self : firm.account.sheet.Sheet) (p : (program.Plan × store.Store))
  (p1 : (program.firm.Load × (Std.Usize × Std.Usize × Std.Usize)))
  (lin : Slice Std.U32) (inner : alloc.vec.Vec (program.Dot × Std.Usize))
  (shorts : firm.account.rows.Shorts) :
  Result (firm.account.sheet.Sheet × (alloc.vec.Vec (program.Dot × Std.Usize))
    × firm.account.rows.Shorts)
  := do
  let (plan, store1) := p
  let (load, (place, slot, «at»)) := p1
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      plan.steps place
  let factor ← firm.account.sheet.Sheet.factor self load slot
  match step.dot with
  | none => ok (self, inner, shorts)
  | some d =>
    let b := core.option.Option.is_none step.inner
    if b
    then
      let s := alloc.vec.Vec.deref plan.steps
      let (_, i) := load.ask.slots
      let b1 ← firm.account.rows.read_by s d (i > 1#usize)
      if b1
      then
        let («from», self1, inner1) ←
          firm.account.sheet.Sheet.inputs self store1 d inner
        let v ←
          alloc.vec.Vec.push shorts.later («at», step.count, «from», factor)
        ok (self1, inner1, { shorts with later := v })
      else
        let i1 ← fp.inverse factor
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut shorts.row)
        let (part, s2) ← firm.account.rows.split lin «at» step.count i1 s1
        let (reads, self1, inner1) ←
          firm.account.sheet.Sheet.reads self store1 step.inner inner
        let self2 ←
          firm.account.sheet.Sheet.grid self1 store1 d part (none, reads)
        let v := deref_mut_back s2
        ok (self2, inner1, { shorts with row := v })
    else
      let i ← fp.inverse factor
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut shorts.row)
      let (part, s1) ← firm.account.rows.split lin «at» step.count i s
      let (reads, self1, inner1) ←
        firm.account.sheet.Sheet.reads self store1 step.inner inner
      let self2 ←
        firm.account.sheet.Sheet.grid self1 store1 d part (none, reads)
      let v := deref_mut_back s1
      ok (self2, inner1, { shorts with row := v })

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::dots]: loop body 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sheet.Sheet.dots_loop.body
  (lin : Slice Std.U32) (plan : program.Plan) (store1 : store.Store)
  (load : program.firm.Load)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (inner : alloc.vec.Vec (program.Dot × Std.Usize))
  (shorts : firm.account.rows.Shorts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.account.sheet.Sheet × (alloc.vec.Vec (program.Dot × Std.Usize)) ×
    firm.account.rows.Shorts) (firm.account.sheet.Sheet × (alloc.vec.Vec
    (program.Dot × Std.Usize)) × firm.account.rows.Shorts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, inner, shorts))
  | some k1 =>
    let t ← Slice.index_usize steps k1
    let (self1, inner1, shorts1) ←
      firm.account.sheet.Sheet.dot self (plan, store1) (load, t) lin inner
        shorts
    ok (cont (iter1, self1, inner1, shorts1))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::dots]: loop 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sheet.Sheet.dots_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (lin : Slice Std.U32) (inner : alloc.vec.Vec (program.Dot × Std.Usize))
  (shorts : firm.account.rows.Shorts) (plan : program.Plan)
  (store1 : store.Store) (load : program.firm.Load)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) :
  Result (firm.account.sheet.Sheet × (alloc.vec.Vec (program.Dot × Std.Usize))
    × firm.account.rows.Shorts)
  := do
  loop
    (fun (iter1, self1, inner1, shorts1) =>
      firm.account.sheet.Sheet.dots_loop.body lin plan store1 load steps iter1
      self1 inner1 shorts1)
    (iter, self, inner, shorts)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::dots]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.dots
  (self : firm.account.sheet.Sheet) (p : (program.Plan × store.Store))
  (p1 : (program.firm.Load × (Slice (Std.Usize × Std.Usize × Std.Usize))))
  (lin : Slice Std.U32) (inner : alloc.vec.Vec (program.Dot × Std.Usize))
  (shorts : firm.account.rows.Shorts) :
  Result (firm.account.sheet.Sheet × (alloc.vec.Vec (program.Dot × Std.Usize))
    × firm.account.rows.Shorts)
  := do
  let (plan, store1) := p
  let (load, steps) := p1
  let i := Slice.len steps
  firm.account.sheet.Sheet.dots_loop { start := 0#usize, «end» := i } self lin
    inner shorts plan store1 load steps

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::load]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.load
  (self : firm.account.sheet.Sheet) (p : (program.Plan × store.Store))
  (load : program.firm.Load) (lin : store.Data)
  (inner : alloc.vec.Vec (program.Dot × Std.Usize)) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    (alloc.vec.Vec (program.Dot × Std.Usize)))
  := do
  let (plan, store1) := p
  let steps ← firm.account.course.places plan load
  let first := alloc.vec.Vec.len self.book.p.lin
  let s := alloc.vec.Vec.deref steps
  let r ← firm.account.rows.all_linear plan s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq load.ring program.Ring.Bit
    if b
    then
      let s1 ← store.Data.words lin
      let self1 ← firm.account.sheet.Sheet.bits self plan store1 load s1
      ok (core.result.Result.Ok (), self1, inner)
    else
      let b1 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq load.ring
          program.Ring.Residue
      if b1
      then
        let (r1, self1) ←
          firm.account.sheet.Sheet.add self program.Ring.Residue load.ask.count
            lin
        ok (r1, self1, inner)
      else
        let v ←
          alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
            core.clone.CloneUsize) (some 0#usize) load.ask.count
        let s1 := alloc.vec.Vec.deref steps
        let s2 ← store.Data.residues lin
        let (self1, inner1, shorts) ←
          firm.account.sheet.Sheet.dots self p (load, s1) s2 inner
            {
              row := v,
              later :=
                (alloc.vec.Vec.new
                  (Std.Usize
                  ×
                  Std.Usize
                  ×
                  Std.Usize
                  ×
                  Std.U32))
            }
        let s3 ← store.Data.residues lin
        let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut shorts.row)
        let (r1, s5) ← firm.account.rows.end_rows self1.book.p s3 s4
        let v1 := deref_mut_back s5
        let v2 ←
          firm.account.rows.spend_all self1.book.spent
            { shorts with row := v1 } first
        ok (core.result.Result.Ok (),
          { self1 with book := { self1.book with p := r1, spent := v2 } },
          inner1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, inner)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::other]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.other
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet) (plan : program.Plan) (sent : S)
  (p : (Std.Usize × Std.Usize)) (all : Slice program.firm.Load)
  (words : Slice store.Data) :
  Result ((core.result.Result store.Data Abort) × (Slice store.Data))
  := do
  let (r, «at») := p
  let load ← Slice.index_usize all «at»
  let lanes1 ← firm.account.course.lanes plan load
  let b := core.option.Option.is_some self.owner
  if b
  then
    let (d, words1) ←
      firm.account.sides.worded self.terms load lanes1 self.j words
    ok (core.result.Result.Ok d, words1)
  else
    let message ← recordSentInst.message sent r self.j
    let i := Slice.len message
    let r1 ← firm.account.record.within plan (self.j, r) all «at» i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let («from», «to») := val
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) message
          { start := «from», «end» := «to» }
      let r2 ← firm.account.sides.less self.terms load lanes1 s
      ok (r2, words)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          store.Data (core.convert.FromSame Abort) residual
      ok (r2, words)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::vector]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.vector
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet)
  (p : (firm.account.course.Course × store.Store)) (sent : S)
  (p1 : (Std.Usize × Std.Usize)) (words : Slice store.Data)
  (left : firm.account.course.Left) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet × (Slice
    store.Data) × firm.account.course.Left)
  := do
  let (course, store1) := p
  let (r, «at») := p1
  let i ← r - 1#usize
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      firm.account.course.Round) course.rounds i
  let s := alloc.vec.Vec.deref r1.all
  let (r2, words1) ←
    firm.account.sheet.Sheet.other recordSentInst self course.plan sent p1 s
      words
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let load ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) r1.all «at»
    let o ← firm.account.course.whole_at load
    match o with
    | none =>
      match load.ring with
      | program.Ring.Bit =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.Residue =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.K =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.F =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.Z _ =>
        let (r3, self1) ←
          firm.account.sheet.Sheet.star self (course.plan, store1) load val
        ok (r3, self1, words1, left)
      | program.Ring.L _ =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.P =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.Six =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.Short =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.P26 =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.Large =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
      | program.Ring.Large6 =>
        let val1 ← firm.account.sides.linear course.flat store1 load self.j val
        let (r3, self1, v) ←
          firm.account.sheet.Sheet.load self (course.plan, store1) load val1
            left.inner
        ok (r3, self1, words1, { left with inner := v })
    | some place =>
      let s1 := alloc.vec.Vec.deref course.whole
      let b ←
        core.slice.Slice.contains program.Place.Insts.CoreCmpPartialEqPlace s1
          place
      if b
      then
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) left.rest place
        let v := index_mut_back val
        ok (core.result.Result.Ok (), self, words1, { left with rest := v })
      else ok (core.result.Result.Err Abort.Order, self, words1, left)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self, words1, left)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::vectors]: loop body 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sheet.Sheet.vectors_loop.body
  {S : Type} (recordSentInst : firm.account.record.Sent S) (sent : S)
  (r : Std.Usize) (p : program.Plan) (p1 : program.Plan) (o : Option Std.Usize)
  (i : Std.Usize) (v : alloc.vec.Vec program.Place)
  (v1 : alloc.vec.Vec firm.account.course.Round) (store1 : store.Store)
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (words : Slice store.Data) (left : firm.account.course.Left) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.account.sheet.Sheet × (Slice store.Data) × firm.account.course.Left)
    ((core.result.Result Unit Abort) × firm.account.sheet.Sheet × (Slice
    store.Data) × firm.account.course.Left))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (core.result.Result.Ok (), self, words, left))
  | some k1 =>
    let i1 ← r - 1#usize
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        firm.account.course.Round) v1 i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        r1.taken k1
    let (r2, self1, words1, left1) ←
      firm.account.sheet.Sheet.vector recordSentInst self
        ({
           plan := p,
           flat := p1,
           check := o,
           commit := i,
           whole := v,
           rounds := v1
         }, store1) sent (r, i2) words left
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, words1, left1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r3, self1, words1, left1))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::vectors]: loop 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sheet.Sheet.vectors_loop
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (sent : S) (r : Std.Usize) (words : Slice store.Data)
  (left : firm.account.course.Left) (p : program.Plan) (p1 : program.Plan)
  (o : Option Std.Usize) (i : Std.Usize) (v : alloc.vec.Vec program.Place)
  (v1 : alloc.vec.Vec firm.account.course.Round) (store1 : store.Store) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet × (Slice
    store.Data) × firm.account.course.Left)
  := do
  loop
    (fun (iter1, self1, words1, left1) =>
      firm.account.sheet.Sheet.vectors_loop.body recordSentInst sent r p p1 o i
      v v1 store1 iter1 self1 words1 left1)
    (iter, self, words, left)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::vectors]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.vectors
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet)
  (p : (firm.account.course.Course × store.Store)) (sent : S) (r : Std.Usize)
  (words : Slice store.Data) (left : firm.account.course.Left) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet × (Slice
    store.Data) × firm.account.course.Left)
  := do
  let (course, store1) := p
  let i ← r - 1#usize
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      firm.account.course.Round) course.rounds i
  let i1 := alloc.vec.Vec.len r1.taken
  firm.account.sheet.Sheet.vectors_loop recordSentInst
    { start := 0#usize, «end» := i1 } self sent r words left course.plan
    course.flat course.check course.commit course.whole course.rounds store1

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::round]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.round
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet) (keys1 : Option keys.Keys)
  (mirror : firm.mirror.Mirror)
  (p : (firm.account.course.Course × (Slice (Array Std.U8 64#usize))))
  (sent : S) (left : firm.account.course.Left) (r : Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.mirror.Mirror × firm.account.course.Left)
  := do
  let (course, views) := p
  let (asks, first) ← program.firm.Plan.asks course.plan r
  let i := alloc.vec.Vec.len asks
  let ask ← alloc.vec.from_elem core.clone.CloneBool false i
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Bool) ask { start := first }
  let s1 ← core.slice.Slice.fill core.clone.CloneBool s (r = course.commit)
  let i1 ← r - 1#usize
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      firm.account.course.Round) course.rounds i1
  let ask1 := index_mut_back s1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut ask1)
  let s3 ← firm.account.course.mark_words r1 s2
  let s4 := alloc.vec.Vec.deref asks
  let ask2 := deref_mut_back s3
  let s5 := alloc.vec.Vec.deref ask2
  let (words, mirror1) ←
    firm.account.sides.asked keys1 mirror views (r, self.j) (s4, s5)
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut words)
  let (r2, self1, s7, left1) ←
    firm.account.sheet.Sheet.vectors recordSentInst self (course,
      mirror1.store) sent r s6 left
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let words1 := deref_mut_back1 s7
    let (s8, _) ← lift (alloc.vec.Vec.deref_mut words1)
    let (r3, _, left2) ←
      firm.account.sheet.Sheet.ends recordSentInst self1 course sent (r, first)
        s8 left1
    ok (r3, self1, mirror1, left2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, self1, mirror1, left1)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::rounds]: loop body 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sheet.Sheet.rounds_loop.body
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (keys1 : Option keys.Keys) (sent : S) (p : program.Plan) (p1 : program.Plan)
  (o : Option Std.Usize) (i : Std.Usize) (v : alloc.vec.Vec program.Place)
  (v1 : alloc.vec.Vec firm.account.course.Round)
  (views : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (mirror : firm.mirror.Mirror) (left : firm.account.course.Left) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.account.sheet.Sheet × firm.mirror.Mirror × firm.account.course.Left)
    ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.mirror.Mirror × firm.account.course.Left))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (core.result.Result.Ok (), self, mirror, left))
  | some r =>
    let (r1, self1, mirror1, left1) ←
      firm.account.sheet.Sheet.round recordSentInst self keys1 mirror
        ({
           plan := p,
           flat := p1,
           check := o,
           commit := i,
           whole := v,
           rounds := v1
         }, views) sent left r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, mirror1, left1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r2, self1, mirror1, left1))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::rounds]: loop 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sheet.Sheet.rounds_loop
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (keys1 : Option keys.Keys) (mirror : firm.mirror.Mirror) (sent : S)
  (left : firm.account.course.Left) (p : program.Plan) (p1 : program.Plan)
  (o : Option Std.Usize) (i : Std.Usize) (v : alloc.vec.Vec program.Place)
  (v1 : alloc.vec.Vec firm.account.course.Round)
  (views : Slice (Array Std.U8 64#usize)) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.mirror.Mirror × firm.account.course.Left)
  := do
  loop
    (fun (iter1, self1, mirror1, left1) =>
      firm.account.sheet.Sheet.rounds_loop.body recordSentInst keys1 sent p p1
      o i v v1 views iter1 self1 mirror1 left1)
    (iter, self, mirror, left)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::rounds]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.rounds
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet) (keys1 : Option keys.Keys)
  (mirror : firm.mirror.Mirror)
  (p : (firm.account.course.Course × (Slice (Array Std.U8 64#usize))))
  (sent : S) (left : firm.account.course.Left) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.mirror.Mirror × firm.account.course.Left)
  := do
  let (course, views) := p
  let i := alloc.vec.Vec.len course.rounds
  let i1 ← i + 1#usize
  firm.account.sheet.Sheet.rounds_loop recordSentInst
    { start := 1#usize, «end» := i1 } self keys1 mirror sent left course.plan
    course.flat course.check course.commit course.whole course.rounds views

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::course]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.course
  (self : firm.account.sheet.Sheet) (plan : program.Plan)
  (lines : Slice Std.Usize) (check1 : Option Std.Usize) (done1 : Std.Usize) :
  Result (core.result.Result (firm.account.course.Course × (alloc.vec.Vec
    program.Wire)) Abort)
  := do
  let (under, wanted) ←
    firm.account.course.under plan lines (alloc.vec.Vec.new program.Wire)
  let ((commit, whole), wanted1) ←
    firm.account.course.checked plan check1 wanted
  let i ← program.Plan.impl.rounds plan
  let last ← if done1 < i
             then ok done1
             else program.Plan.impl.rounds plan
  if commit > last
  then ok (core.result.Result.Err Abort.Order)
  else
    let s := alloc.vec.Vec.deref under
    let s1 := alloc.vec.Vec.deref whole
    let (rounds, wanted2) ←
      firm.account.course.rounds plan last (s, s1) self.j wanted1
    let flat ← firm.account.course.flat plan
    ok (core.result.Result.Ok
      ({ plan, flat, check := check1, commit, whole, rounds }, wanted2))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::serves]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.serves
  (self : firm.account.sheet.Sheet) (plan : program.Plan) : Result Bool := do
  if plan.run
  then
    let b ← program.firm.Plan.is_firm plan
    if b
    then
      let b1 ← keys.Terms.Insts.CoreCmpPartialEqTerms.eq plan.terms self.terms
      if b1
      then
        if self.j < 32#usize
        then
          let i ← plan.parties.preparers >>> self.j
          let i1 ← lift (i &&& 1#u32)
          ok (i1 = 1#u32)
        else ok false
      else ok false
    else ok false
  else ok false

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::rows]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.rows
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet) (keys1 : Option keys.Keys)
  (mirror : firm.mirror.Mirror)
  (p : ((Slice (Array Std.U8 64#usize)) × firm.account.record.Record))
  (sent : S) (lines : Slice Std.Usize) (check1 : Option Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.mirror.Mirror)
  := do
  let (names, record) := p
  let b ← recordSentInst.closed sent
  if b
  then
    let b1 ← firm.account.sheet.Sheet.serves self mirror.plan
    if b1
    then
      let p1 ← program.Plan.Insts.CoreCloneClone.clone mirror.plan
      let i ← firm.account.record.Record.done record
      let r ← firm.account.sheet.Sheet.course self p1 lines check1 i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (course, wanted) := val
        let s := alloc.vec.Vec.deref wanted
        let (b2, mirror1) ← firm.mirror.Mirror.form mirror keys1 names s
        if b2
        then
          let i1 := alloc.vec.Vec.len course.plan.steps
          let v ← firm.probe.nothing i1
          let s1 := alloc.vec.Vec.deref record.views
          let (r1, self1, mirror2, left) ←
            firm.account.sheet.Sheet.rounds recordSentInst self keys1 mirror1
              (course, s1) sent
              {
                rest := v,
                inner := (alloc.vec.Vec.new (program.Dot × Std.Usize)),
                ends := (alloc.vec.Vec.new store.Data)
              }
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            match check1 with
            | none => ok (core.result.Result.Ok (), self1, mirror2)
            | some c =>
              let r2 ← firm.account.record.Record.replies record course.plan c
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let s2 := alloc.vec.Vec.deref record.views
                let s3 := alloc.vec.Vec.deref val1
                let (r3, self2, _) ←
                  firm.account.sheet.Sheet.tests self1 (course.plan,
                    mirror2.store) c (s2, s3) left
                ok (r3, self2, mirror2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r3, self1, mirror2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r2, self1, mirror2)
        else ok (core.result.Result.Err Abort.Order, self, mirror1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, self, mirror)
    else ok (core.result.Result.Err Abort.Order, self, mirror)
  else ok (core.result.Result.Err Abort.Order, self, mirror)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::name]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.name
  (self : firm.account.sheet.Sheet) (kind : Std.U8) (number : Std.Usize)
  (names : Slice (Array Std.U8 64#usize)) (record : firm.account.record.Record)
  :
  Result firm.account.sheet.Sheet
  := do
  let i := Slice.len names
  let i1 ← lift (UScalar.cast .U8 i)
  let s ← lift (Array.to_slice (Array.make 2#usize [ kind, i1 ]))
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.named s
  let i2 ← lift (UScalar.cast .U32 number)
  let a ← lift (core.num.U32.to_le_bytes i2)
  let s1 ← lift (Array.to_slice a)
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
  let s2 ← core.slice.SliceArray.as_flattened names
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s2
  let v3 ← firm.account.record.Record.encode record
  let s3 := alloc.vec.Vec.deref v3
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s3
  ok { self with named := v4 }

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::check]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.check
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet) (keys1 : Option keys.Keys)
  (mirror : firm.mirror.Mirror)
  (p : ((Slice (Array Std.U8 64#usize)) × firm.account.record.Record))
  (sent : S) (check1 : program.Check) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.mirror.Mirror)
  := do
  let (names, record) := p
  let b ← firm.account.sheet.Sheet.fits self keys1
  if b
  then
    let s ← program.firm.Plan.tallies mirror.plan
    let i := Slice.len s
    if check1 >= i
    then ok (core.result.Result.Err Abort.Order, self, mirror)
    else
      let i1 := Slice.len names
      if i1 > 255#usize
      then ok (core.result.Result.Err Abort.Order, self, mirror)
      else
        let lines ← program.audit.Plan.under mirror.plan check1
        let self1 ← firm.account.sheet.Sheet.name self 1#u8 check1 names record
        let s1 := alloc.vec.Vec.deref lines
        firm.account.sheet.Sheet.rows recordSentInst self1 keys1 mirror p sent
          s1 (some check1)
  else ok (core.result.Result.Err Abort.Order, self, mirror)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::closed_at]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.closed_at
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet) (keys1 : Option keys.Keys)
  (mirror : firm.mirror.Mirror)
  (p : ((Slice (Array Std.U8 64#usize)) × firm.account.record.Record))
  (sent : S) (p1 : (Std.Usize × Std.Usize)) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.mirror.Mirror)
  := do
  let (names, record) := p
  let (attempt, done1) := p1
  let b ← firm.account.sheet.Sheet.fits self keys1
  if b
  then
    let i ← firm.account.record.Record.done record
    if done1 > i
    then ok (core.result.Result.Err Abort.Order, self, mirror)
    else
      let i1 ← attempt >>> 16#i32
      if i1 != 0#usize
      then ok (core.result.Result.Err Abort.Order, self, mirror)
      else
        let i2 := Slice.len names
        if i2 > 255#usize
        then ok (core.result.Result.Err Abort.Order, self, mirror)
        else
          let lines ← program.audit.Plan.audited mirror.plan done1 attempt
          let i3 ← done1 <<< 16#i32
          let i4 ← lift (attempt ||| i3)
          let self1 ← firm.account.sheet.Sheet.name self 2#u8 i4 names record
          let s := alloc.vec.Vec.deref lines
          firm.account.sheet.Sheet.rows recordSentInst self1 keys1 mirror p
            sent s none
  else ok (core.result.Result.Err Abort.Order, self, mirror)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::closed]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.closed
  {S : Type} (recordSentInst : firm.account.record.Sent S)
  (self : firm.account.sheet.Sheet) (keys1 : Option keys.Keys)
  (mirror : firm.mirror.Mirror)
  (p : ((Slice (Array Std.U8 64#usize)) × firm.account.record.Record))
  (sent : S) (attempt : Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet ×
    firm.mirror.Mirror)
  := do
  let (_, record) := p
  let i ← firm.account.record.Record.done record
  firm.account.sheet.Sheet.closed_at recordSentInst self keys1 mirror p sent
    (attempt, i)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::plain]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.plain
  (self : firm.account.sheet.Sheet) (ring : program.Ring) (count : Std.Usize)
  (rows : store.Data) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  let i ← firm.account.forms.mark ring
  let b ← program.Ring.whole ring
  let i1 ← lift (UScalar.cast_fromBool .U8 b)
  let s ← lift (Array.to_slice (Array.make 3#usize [ 3#u8, i, i1 ]))
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.named s
  let i2 ← lift (UScalar.cast .U32 count)
  let a ← lift (core.num.U32.to_le_bytes i2)
  let s1 ← lift (Array.to_slice a)
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
  firm.account.sheet.Sheet.add { self with named := v1 } ring count rows

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::plain_in]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.plain_in
  (self : firm.account.sheet.Sheet) (held : Std.Usize) (bits : Std.Usize)
  (count : Std.Usize) (rows : Slice Std.U64) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  let e ← keys.Terms.small self.terms
  if held = 0#usize
  then ok (core.result.Result.Err Abort.Order, self)
  else
    if held > bits
    then ok (core.result.Result.Err Abort.Order, self)
    else
      if bits != 17#usize
      then
        if bits != 22#usize
        then ok (core.result.Result.Err Abort.Order, self)
        else
          let i := Slice.len rows
          let i1 ← e.m * count
          if i != i1
          then ok (core.result.Result.Err Abort.Order, self)
          else
            let i2 ← lift (UScalar.cast .U8 held)
            let i3 ← lift (UScalar.cast .U8 bits)
            let s ← lift (Array.to_slice (Array.make 3#usize [ 5#u8, i2, i3 ]))
            let v ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.named s
            let i4 ← lift (UScalar.cast .U32 count)
            let a ← lift (core.num.U32.to_le_bytes i4)
            let s1 ← lift (Array.to_slice a)
            let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
            let z ← lam.Lam.powers e bits
            let i5 ← firm.rule.POWER
            let b ← rule.off self.without i5
            let shift ← if b
                        then ok 0#usize
                        else bits - held
            if bits = 17#usize
            then
              let s2 := alloc.vec.Vec.deref z
              let r ←
                firm.account.rows.wide_rows s2 rows
                  (Array.make 4#usize [ e.m, count, shift, bits ]) self.book.a
              ok (core.result.Result.Ok (),
                { self with book := { self.book with a := r }, named := v1 })
            else
              let s2 := alloc.vec.Vec.deref z
              let r ←
                firm.account.rows.wide_rows s2 rows
                  (Array.make 4#usize [ e.m, count, shift, bits ]) self.book.b
              ok (core.result.Result.Ok (),
                { self with book := { self.book with b := r }, named := v1 })
      else
        let i := Slice.len rows
        let i1 ← e.m * count
        if i != i1
        then ok (core.result.Result.Err Abort.Order, self)
        else
          let i2 ← lift (UScalar.cast .U8 held)
          let i3 ← lift (UScalar.cast .U8 bits)
          let s ← lift (Array.to_slice (Array.make 3#usize [ 5#u8, i2, i3 ]))
          let v ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.named s
          let i4 ← lift (UScalar.cast .U32 count)
          let a ← lift (core.num.U32.to_le_bytes i4)
          let s1 ← lift (Array.to_slice a)
          let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
          let z ← lam.Lam.powers e bits
          let i5 ← firm.rule.POWER
          let b ← rule.off self.without i5
          let shift ← if b
                      then ok 0#usize
                      else bits - held
          if bits = 17#usize
          then
            let s2 := alloc.vec.Vec.deref z
            let r ←
              firm.account.rows.wide_rows s2 rows
                (Array.make 4#usize [ e.m, count, shift, bits ]) self.book.a
            ok (core.result.Result.Ok (),
              { self with book := { self.book with a := r }, named := v1 })
          else
            let s2 := alloc.vec.Vec.deref z
            let r ←
              firm.account.rows.wide_rows s2 rows
                (Array.make 4#usize [ e.m, count, shift, bits ]) self.book.b
            ok (core.result.Result.Ok (),
              { self with book := { self.book with b := r }, named := v1 })

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::product]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.product
  (self : firm.account.sheet.Sheet) (ring : program.Ring) (left : store.Data)
  (right : store.Data) (i : Std.Usize) :
  Result ((core.result.Result Std.Usize Abort) × firm.account.sheet.Sheet)
  := do
  match ring with
  | program.Ring.Bit => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Residue => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.K =>
    match left with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K x =>
      match right with
      | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.K y =>
        let k1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) x i
        let k2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) y i
        let (i1, r) ←
          check.prove.Rows.product k.K.Insts.ZeroizeDefaultIsZeroes self.book.k
            k1 k2
        ok (core.result.Result.Ok i1,
          { self with book := { self.book with k := r } })
      | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.F =>
    match left with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F x =>
      match right with
      | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.F y =>
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) x i
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) y i
        let (i1, r) ←
          check.prove.Rows.product fq.F.Insts.ZeroizeDefaultIsZeroes
            self.book.f f f1
        ok (core.result.Result.Ok i1,
          { self with book := { self.book with f := r } })
      | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Z _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.L _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.P => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Six => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Short => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.P26 =>
    match left with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P x =>
      match right with
      | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.P y =>
        let p ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) x i
        let p1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) y i
        let (i1, r) ←
          check.prove.Rows.product fp.P.Insts.ZeroizeDefaultIsZeroes
            self.book.p p p1
        ok (core.result.Result.Ok i1,
          { self with book := { self.book with p := r } })
      | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Large => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Large6 =>
    match left with
    | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
    | store.Data.Large x =>
      match right with
      | store.Data.None => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Words _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Residues _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.K _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.F _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Wide _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.L _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Six _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.P _ => ok (core.result.Result.Err Abort.Order, self)
      | store.Data.Large y =>
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice large.Six)
            x i
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice large.Six)
            y i
        let (i1, r) ←
          check.prove.Rows.product large.Six.Insts.ZeroizeDefaultIsZeroes
            self.book.g s s1
        ok (core.result.Result.Ok i1,
          { self with book := { self.book with g := r } })

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::products]: loop body 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.sheet.Sheet.products_loop.body
  (ring : program.Ring) (left : store.Data) (right : store.Data)
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    firm.account.sheet.Sheet) ((core.result.Result Unit Abort) ×
    firm.account.sheet.Sheet))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self))
  | some i =>
    let (r, self1) ← firm.account.sheet.Sheet.product self ring left right i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, self1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, self1))

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::products]: loop 0:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.sheet.Sheet.products_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.account.sheet.Sheet)
  (ring : program.Ring) (left : store.Data) (right : store.Data) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  loop
    (fun (iter1, self1) => firm.account.sheet.Sheet.products_loop.body ring
      left right iter1 self1)
    (iter, self)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::products]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.sheet.Sheet.products
  (self : firm.account.sheet.Sheet) (ring : program.Ring) (left : store.Data)
  (right : store.Data) (count : Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  firm.account.sheet.Sheet.products_loop { start := 0#usize, «end» := count }
    self ring left right

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::row]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.row
  (self : firm.account.sheet.Sheet) (ring : program.Ring) (left : store.Data)
  (right : store.Data) (linear : store.Data) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  let count ← firm.account.forms.len left
  let s ← lift (Array.to_slice check.prove.RINGS)
  let b ←
    core.slice.Slice.contains program.Ring.Insts.CoreCmpPartialEqRing s ring
  let (ring1, field) ←
    if b
    then
      do
      let b1 : Bool ←
        match ring with
        | program.Ring.Bit => ok false
        | program.Ring.Residue => ok false
        | program.Ring.K => ok false
        | program.Ring.F => ok false
        | program.Ring.Z _ => ok false
        | program.Ring.L _ => ok true
        | program.Ring.P => ok false
        | program.Ring.Six => ok false
        | program.Ring.Short => ok false
        | program.Ring.P26 => ok false
        | program.Ring.Large => ok false
        | program.Ring.Large6 => ok false
      ok (ring, ¬ b1)
    else ok (ring, false)
  if field
  then
    let i ← firm.account.forms.len right
    if i != count
    then ok (core.result.Result.Err Abort.Order, self)
    else
      let i1 ← firm.account.forms.len linear
      if i1 != 1#usize
      then ok (core.result.Result.Err Abort.Order, self)
      else
        let i2 ← firm.account.forms.mark ring1
        let s1 ← lift (Array.to_slice (Array.make 2#usize [ 6#u8, i2 ]))
        let v ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.named s1
        let i3 ← lift (UScalar.cast .U32 count)
        let a ← lift (core.num.U32.to_le_bytes i3)
        let s2 ← lift (Array.to_slice a)
        let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s2
        let b1 ← firm.account.rows.sized ring1 0#usize count left
        if b1
        then
          let b2 ← firm.account.rows.sized ring1 0#usize count right
          if b2
          then
            let b3 ← firm.account.rows.sized ring1 0#usize 1#usize linear
            if b3
            then
              let (r, self1) ←
                firm.account.sheet.Sheet.products { self with named := v1 }
                  ring1 left right count
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                firm.account.sheet.Sheet.add self1 ring1 1#usize linear
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame Abort) residual
                ok (r1, self1)
            else
              ok (core.result.Result.Err Abort.Order,
                { self with named := v1 })
          else
            ok (core.result.Result.Err Abort.Order, { self with named := v1 })
        else ok (core.result.Result.Err Abort.Order, { self with named := v1 })
  else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::word_row]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.word_row
  (self : firm.account.sheet.Sheet)
  (p : ((Option keys.Keys) × (Option store.Data)))
  (t : ((Array Std.U8 64#usize) × Std.Usize × (Array Std.U8 64#usize)))
  (t1 : (Std.U32 × program.Ring × Std.Usize))
  (p1 : ((Slice firm.words.Ask) × (Slice Bool))) :
  Result (core.result.Result store.Data Abort)
  := do
  let (keys1, claim) := p
  let (rid, round, view) := t
  let (asks, wanted) := p1
  let (senders, ring, «at») := t1
  match keys1 with
  | none =>
    match claim with
    | none => ok (core.result.Result.Err Abort.Order)
    | some x =>
      let i ← firm.account.forms.len x
      if i = 1#usize
      then
        let d ← firm.account.forms.x_zero x
        let d1 ← firm.account.forms.minus ring d x
        ok (core.result.Result.Ok d1)
      else ok (core.result.Result.Err Abort.Order)
  | some keys2 =>
    match claim with
    | none =>
      let a ← firm.words.label rid round view
      let all ← firm.words.words keys2 a senders asks wanted self.j
      let (d, _) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) all «at»
      let (d1, _) := core.mem.replace d store.Data.None
      let word ← firm.tally.whole self.terms ring 1#usize d1
      let d2 ← firm.account.forms.weighed self.terms ring word senders self.j
      ok (core.result.Result.Ok d2)
    | some _ => ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::firm::account::sheet::{seed_engine::firm::account::sheet::Sheet}::word]:
    Source: 'seed-engine/src/firm/account/sheet.rs' -/
def _root_.seed_engine.firm.account.sheet.Sheet.word
  (self : firm.account.sheet.Sheet) (keys1 : Option keys.Keys)
  (t : ((Array Std.U8 64#usize) × Std.Usize × (Array Std.U8 64#usize)))
  (t1 : (Std.U32 × (Slice program.Ring) × program.Ring))
  (claim : Option store.Data) :
  Result ((core.result.Result Unit Abort) × firm.account.sheet.Sheet)
  := do
  let (rid, round, view) := t
  let (senders, rings, ring) := t1
  let (t2, terms1, good) ←
    if self.j < 32#usize
    then
      do
      let i ← senders >>> self.j
      let i1 ← lift (i &&& 1#u32)
      if i1 = 1#u32
      then
        let i2 ← senders >>> self.terms.n
        let b : Bool ←
          if i2 = 0#u32
          then let i3 := Slice.len rings
               ok (i3 <= 3#usize)
          else ok false
        ok (self.terms, self.terms, b)
      else ok (self.terms, self.terms, false)
    else ok (self.terms, self.terms, false)
  let (asks, wanted, «at», good1) ←
    firm.account.rows.listed terms1 rings ring good
  if good1
  then
    let i := Slice.len rings
    if «at» = i
    then ok (core.result.Result.Err Abort.Order, { self with terms := t2 })
    else
      let i1 ← core.num.U32.count_ones senders
      let i2 ← lift (UScalar.cast .Usize i1)
      let i3 ← 2#usize * terms1.f
      if i2 <= i3
      then ok (core.result.Result.Err Abort.Order, { self with terms := t2 })
      else
        let b ← firm.account.sheet.Sheet.fits { self with terms := t2 } keys1
        if b
        then
          let i4 := Slice.len rings
          let i5 ← lift (UScalar.cast .U8 i4)
          let i6 ← lift (UScalar.cast .U8 «at»)
          let s ← lift (Array.to_slice (Array.make 3#usize [ 4#u8, i5, i6 ]))
          let v ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.named s
          let s1 ← lift (Array.to_slice rid)
          let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s1
          let s2 ← lift (Array.to_slice view)
          let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s2
          let a ← lift (core.num.U32.to_le_bytes senders)
          let s3 ← lift (Array.to_slice a)
          let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s3
          let i7 ← lift (UScalar.cast .U32 round)
          let a1 ← lift (core.num.U32.to_le_bytes i7)
          let s4 ← lift (Array.to_slice a1)
          let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s4
          let v5 ← firm.account.rows.put_marks rings v4
          let s5 := alloc.vec.Vec.deref asks
          let s6 := alloc.vec.Vec.deref wanted
          let r ←
            firm.account.sheet.Sheet.word_row
              { self with terms := t2, named := v5 } (keys1, claim) t (senders,
              ring, «at») (s5, s6)
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            firm.account.sheet.Sheet.add { self with terms := t2, named := v5 }
              ring 1#usize val
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame Abort) residual
            ok (r1, { self with terms := t2, named := v5 })
        else ok (core.result.Result.Err Abort.Order, { self with terms := t2 })
  else ok (core.result.Result.Err Abort.Order, { self with terms := t2 })

end seed_engine
