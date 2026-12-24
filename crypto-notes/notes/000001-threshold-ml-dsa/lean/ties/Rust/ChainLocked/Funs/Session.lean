-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::session::members]: loop body 0:
    Source: 'locked/src/session.rs' -/
@[rust_loop_body]
def _root_.chain_locked.session.members_loop.body
  (committee : chain_core.committee.Committee)
  (iter : core.ops.range.Range Std.Usize) (keys : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some i =>
    let s ← chain_core.committee.Committee.impl.members committee
    let m ← Slice.index_usize s i
    let s1 ← lift (Array.to_slice m.key)
    let keys1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 keys s1
    ok (cont (iter1, keys1))

/-- [chain_locked::session::members]: loop 0:
    Source: 'locked/src/session.rs' -/
@[rust_loop]
def _root_.chain_locked.session.members_loop
  (iter : core.ops.range.Range Std.Usize)
  (committee : chain_core.committee.Committee) (keys : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, keys1) => session.members_loop.body committee iter1 keys1)
    (iter, keys)

/-- [chain_locked::session::members]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.members
  (setting : freshet.setting.Setting)
  (committee : chain_core.committee.Committee) (domain : Array Std.U8 48#usize)
  :
  Result (Option freshet.members.Members)
  := do
  let i ← chain_core.committee.Committee.size committee
  let keys ←
    session.members_loop { start := 0#usize, «end» := i } committee
      (alloc.vec.Vec.new Std.U8)
  let frame := Array.repeat 61#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) frame
      { «end» := 13#usize }
  let s1 ←
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s
      chain_core.vote.PREFIX
  let frame1 := index_mut_back s1
  let (s2, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) frame1
      { start := 13#usize }
  let s3 ← lift (Array.to_slice domain)
  let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
  let frame2 := index_mut_back1 s4
  let s5 := alloc.vec.Vec.deref keys
  let r ← freshet.members.Members.new setting frame2 s5
  core.result.Result.ok r

/-- [chain_locked::session::note]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.note
  (domain : Array Std.U8 48#usize) (epoch : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice domain)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a ← lift (core.num.U64.to_be_bytes epoch)
  let s1 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [chain_locked::session::message]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.message
  (domain : Array Std.U8 48#usize) (p : chain_core.vote.Proposal) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let note ← session.note domain p.epoch
  let a ← lift (core.num.U64.to_be_bytes p.view)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i := alloc.vec.Vec.len note
  let i1 ← lift (UScalar.cast .U8 i)
  let out1 ← alloc.vec.Vec.push out i1
  let s1 := alloc.vec.Vec.deref note
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let a1 ← lift (core.num.U64.to_be_bytes p.parent)
  let s2 ← lift (Array.to_slice a1)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 := alloc.vec.Vec.deref p.payload
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3

/-- [chain_locked::session::{chain_locked::session::Session}::tab]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.Session.tab
  (self : session.Session) : Result (Array Std.U8 64#usize) := do
  ok self.carded.tab

/-- [chain_locked::session::fitting]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.fitting
  (carded : freshet.card.Carded)
  (table : Option (alloc.sync.Arc freshet.table.Table)) :
  Result (Option (alloc.sync.Arc freshet.table.Table))
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch table
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global val
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 t.tab
        carded.tab
    if b
    then ok (some val)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.sync.Arc freshet.table.Table) residual

/-- [chain_locked::session::loaded]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.loaded
  (table : Option (alloc.sync.Arc freshet.table.Table))
  (holding : Option (Std.Usize × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) :
  Result (Option (lock_api.mutex.Mutex parking_lot.raw_mutex.RawMutex
    freshet.holding.Holding))
  := do
  match table with
  | none => ok none
  | some table1 =>
    match holding with
    | none => ok none
    | some p =>
      let (index, bytes1) := p
      let t ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global table1
      let i ← index + 1#usize
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
      let s := alloc.vec.Vec.deref v
      let r ← freshet.stored.load t i s
      let o ← core.result.Result.ok r
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let m ← ext.guard val
        ok (some m)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (lock_api.mutex.Mutex parking_lot.raw_mutex.RawMutex
          freshet.holding.Holding) residual

/-- [chain_locked::session::plain]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.plain
  (noted : core.result.Result Unit freshet.Abort) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) Unit)
  := do
  match noted with
  | core.result.Result.Ok _ => ok (core.result.Result.Ok none)
  | core.result.Result.Err _ => ok (core.result.Result.Err ())

/-- [chain_locked::session::{chain_locked::session::Session}::new]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.Session.new
  (setting : freshet.setting.Setting) (carded : freshet.card.Carded)
  (table : Option (alloc.sync.Arc freshet.table.Table))
  (holding : Option (Std.Usize × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) :
  Result session.Session
  := do
  let table1 ← session.fitting carded table
  let holding1 ← session.loaded table1 holding
  ok { setting, carded, table := table1, holding := holding1 }

/-- [chain_locked::session::{chain_locked::session::Session}::holds]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.Session.holds (self : session.Session) : Result Bool := do
  ok (core.option.Option.is_some self.holding)

/-- [chain_locked::session::alike]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.alike
  (vote : Option (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (again : Option (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) Unit)
  := do
  match vote with
  | none =>
    match again with
    | none => ok (core.result.Result.Ok none)
    | some _ => ok (core.result.Result.Err ())
  | some vote1 =>
    match again with
    | none => ok (core.result.Result.Err ())
    | some again1 =>
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) vote1
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v ()
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) again1
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          v1 ()
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
      if b
      then
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) vote1
        let s2 := alloc.vec.Vec.deref v2
        let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
        ok (core.result.Result.Ok (some v3))
      else ok (core.result.Result.Err ())

/-- [chain_locked::session::wiped]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.wiped
  (made : core.result.Result (alloc.vec.Vec Std.U8) freshet.Abort) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  match made with
  | core.result.Result.Ok share =>
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) share
    ok (some z)
  | core.result.Result.Err _ => ok none

/-- [chain_locked::session::{chain_locked::session::Session}::twice]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.Session.twice
  (self : session.Session) (holding : freshet.holding.Holding)
  (table : freshet.table.Table) (message : Slice Std.U8) (head : Slice Std.U8)
  (opened : freshet.notarization.Opened) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Unit) ×
    freshet.holding.Holding)
  := do
  let r ← freshet.notarization.Claim.read self.setting message head
  match r with
  | core.result.Result.Ok claim =>
    let reopened ← freshet.notarization.Claim.accept claim
    let (r1, holding1) ←
      freshet.holding.Holding.finalize holding table message opened
    let vote ← session.wiped r1
    let (r2, holding2) ←
      freshet.holding.Holding.finalize holding1 table message reopened
    let again ← session.wiped r2
    let r3 ← session.alike vote again
    ok (r3, holding2)
  | core.result.Result.Err _ => ok (core.result.Result.Err (), holding)

/-- [chain_locked::session::{chain_locked::session::Session}::share]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.Session.share
  (self : session.Session) (holding : freshet.holding.Holding)
  (table : freshet.table.Table) (index : Std.Usize) (view : Std.U64)
  (message : Slice Std.U8)
  (known : Option ((alloc.vec.Vec Std.U8) × freshet.notarization.Opened)) :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Unit) ×
    freshet.holding.Holding)
  := do
  match known with
  | none =>
    let (r, holding1) ← freshet.holding.Holding.pass_final holding table view
    let r1 ← session.plain r
    ok (r1, holding1)
  | some p =>
    let (head, opened) := p
    let i ← freshet.holding.Holding.impl.me holding
    let i1 ← index + 1#usize
    if i = i1
    then
      let s := alloc.vec.Vec.deref head
      let (r, holding1) ←
        session.Session.twice self holding table message s opened
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b := core.option.Option.is_some val
        if b
        then ok (core.result.Result.Ok val, holding1)
        else
          let (r1, holding2) ←
            freshet.holding.Holding.pass_final holding1 table view
          let r2 ← session.plain r1
          ok (r2, holding2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Unit)
            residual
        ok (r1, holding1)
    else
      let (r, holding1) ← freshet.holding.Holding.pass_final holding table view
      let r1 ← session.plain r
      ok (r1, holding1)

/-- [chain_locked::session::row]:
    Source: 'locked/src/session.rs' -/
def _root_.chain_locked.session.row
  (holding : freshet.holding.Holding) (table : freshet.table.Table)
  (index : Std.Usize) (locked : Bool) (view : Std.U64) (message : Slice Std.U8)
  :
  Result ((core.result.Result (Option (alloc.vec.Vec Std.U8)) Unit) ×
    freshet.holding.Holding)
  := do
  let i ← freshet.holding.Holding.impl.me holding
  let i1 ← index + 1#usize
  if i = i1
  then
    if locked
    then
      let r ← freshet.table.Table.place table view
      let b ← core.result.Result.is_ok r
      if b
      then
        let (r1, holding1) ←
          freshet.holding.Holding.notarize holding table message
        let row ← session.wiped r1
        let (r2, holding2) ←
          freshet.holding.Holding.notarize holding1 table message
        let again ← session.wiped r2
        let r3 ← session.alike row again
        match r3 with
        | core.result.Result.Ok o =>
          match o with
          | none => ok (core.result.Result.Err (), holding2)
          | some _ => ok (r3, holding2)
        | core.result.Result.Err _ => ok (core.result.Result.Err (), holding2)
      else
        let (r1, holding1) ← freshet.holding.Holding.pass holding table view
        let r2 ← session.plain r1
        ok (r2, holding1)
    else
      let (r, holding1) ← freshet.holding.Holding.pass holding table view
      let r1 ← session.plain r
      ok (r1, holding1)
  else
    let (r, holding1) ← freshet.holding.Holding.pass holding table view
    let r1 ← session.plain r
    ok (r1, holding1)

end chain_locked
