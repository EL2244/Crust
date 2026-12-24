-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
import Rust.ChainDesk.Funs.DeskMod
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::desk::gate::vouches]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.vouches (step : Std.U8) : Result Bool := do
  let i ← 1#isize + 9#isize
  let i1 ← lift (IScalar.hcast .U8 i)
  if step = i1
  then ok true
  else
    let i2 ← 17#isize + 10#isize
    let i3 ← lift (IScalar.hcast .U8 i2)
    ok (step = i3)

/-- [chain_prepared::desk::gate::listed]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.listed
  (setup : varve.setup.Setup) (step : Std.U8) (j : Std.U16)
  (signed : Slice Std.U8) :
  Result Bool
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let one ← varve.log.entry j signed s (alloc.vec.Vec.new Std.U8)
  let s1 := alloc.vec.Vec.deref one
  let r ← varve.log.read setup.n setup.keys setup.sid step j s1
  match r with
  | core.result.Result.Ok read =>
    let i := alloc.vec.Vec.len read
    ok (i = 1#usize)
  | core.result.Result.Err _ => ok false

/-- [chain_prepared::desk::gate::same_place]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.same_place
  (one : board.Entry) (other : board.Entry) : Result Bool := do
  let o ← board.Entry.place one
  let o1 ← board.Entry.place other
  match o with
  | none => match o1 with
            | none => ok true
            | some _ => ok false
  | some a =>
    match o1 with
    | none => ok false
    | some b =>
      let (i, s, i1) := a
      let (i2, s1, i3) := b
      if i = i2
      then
        let b1 ← board.Stage.Insts.CoreCmpPartialEqStage.eq s s1
        if b1
        then ok (i1 = i3)
        else ok false
      else ok false

/-- [chain_prepared::desk::gate::pooled]: loop body 0:
    Source: 'prepared/src/desk/gate.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.gate.pooled_loop.body
  (pool : Slice board.Entry) (entry : board.Entry)
  (iter : core.ops.range.Range Std.Usize) (held : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some i =>
    if held
    then ok (cont (iter1, true))
    else
      let e ← Slice.index_usize pool i
      let held1 ← desk.gate.same_place e entry
      ok (cont (iter1, held1))

/-- [chain_prepared::desk::gate::pooled]: loop 0:
    Source: 'prepared/src/desk/gate.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.gate.pooled_loop
  (iter : core.ops.range.Range Std.Usize) (pool : Slice board.Entry)
  (entry : board.Entry) (held : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, held1) => desk.gate.pooled_loop.body pool entry iter1 held1)
    (iter, held)

/-- [chain_prepared::desk::gate::pooled]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.pooled
  (pool : Slice board.Entry) (entry : board.Entry) : Result Bool := do
  let i := Slice.len pool
  desk.gate.pooled_loop { start := 0#usize, «end» := i } pool entry false

/-- [chain_prepared::desk::gate::same_body]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.same_body
  (signed : Slice Std.U8) (own : Option bytes.bytes.Bytes) : Result Bool := do
  let root ←
    match own with
    | none => ok none
    | some own1 =>
      do
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref own1
      posts.body s
  let o ← posts.body signed
  match o with
  | none => match root with
            | none => ok true
            | some _ => ok false
  | some a =>
    match root with
    | none => ok false
    | some b => core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b

/-- [chain_prepared::desk::gate::is_party]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.is_party
  {P : Type} (corecmpOrdInst : core.cmp.Ord P) (names : Slice P) (j : Std.U16)
  (peer : P) :
  Result Bool
  := do
  if j >= 1#u16
  then
    let i ← lift (core.convert.num.FromUsizeU16.from j)
    let i1 := Slice.len names
    if i <= i1
    then
      let i2 ← lift (core.convert.num.FromUsizeU16.from j)
      let i3 ← i2 - 1#usize
      let t ← Slice.index_usize names i3
      corecmpOrdInst.eqInst.partialEqInst.eq t peer
    else ok false
  else ok false

/-- [chain_prepared::desk::gate::VOUCH]
    Source: 'prepared/src/desk/gate.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.desk.gate.VOUCH : Std.U8 := 0#u8

/-- [chain_prepared::desk::gate::ENTRY]
    Source: 'prepared/src/desk/gate.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.desk.gate.ENTRY : Std.U8 := 1#u8

/-- [chain_prepared::desk::gate::ROOT]
    Source: 'prepared/src/desk/gate.rs' -/
@[global_simps, irreducible] def _root_.chain_prepared.desk.gate.ROOT : Std.U8 := 2#u8

/-- [chain_prepared::desk::gate::signer]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.signer
  {P : Type} (corecmpOrdInst : core.cmp.Ord P) (names : Slice P)
  (entry : board.Entry) («from» : P) :
  Result (Bool × Std.U8)
  := do
  let o ← board.Entry.place entry
  match o with
  | none =>
    let o1 ← desk.place corecmpOrdInst names «from»
    let b := core.option.Option.is_some o1
    ok (b, desk.gate.ROOT)
  | some t =>
    let (_, _, j) := t
    let b ← desk.gate.is_party corecmpOrdInst names j «from»
    ok (b, desk.gate.ENTRY)

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::new]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.Gate.new
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) :
  Result (desk.gate.Gate P)
  := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Std.U8 × Std.U16)
      bytes.bytes.Bytes
  let bm1 ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (P × Std.U8) Std.U64
  ok { vouches := bm, tried := bm1 }

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::clear]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.Gate.clear
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.gate.Gate P) :
  Result (desk.gate.Gate P)
  := do
  let bm ←
    alloc.collections.btree.map.BTreeMap.clear core.core.clone.CloneGlobal
      self.vouches
  let bm1 ←
    alloc.collections.btree.map.BTreeMap.clear core.core.clone.CloneGlobal
      self.tried
  ok { vouches := bm, tried := bm1 }

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::own]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.Gate.own
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.gate.Gate P) (step : Std.U8) (j : Std.U16)
  (signed : bytes.bytes.Bytes) :
  Result (desk.gate.Gate P)
  := do
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 core.cmp.OrdU16) self.vouches
      (step, j) signed
  ok { self with vouches := bm }

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::spent]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.Gate.spent
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.gate.Gate P) («from» : P) (kind : Std.U8)
  (now : Std.U64) :
  Result Bool
  := do
  let t ← corecloneCloneInst.clone «from»
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (P × Std.U8)) (Pair.Insts.CoreCmpOrd
      corecmpOrdInst core.cmp.OrdU8) (Pair.Insts.CoreCmpOrd corecmpOrdInst
      core.cmp.OrdU8) self.tried (t, kind)
  match o with
  | none => ok false
  | some «at» => ok («at» = now)

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::test]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.Gate.test
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.gate.Gate P) (setup : varve.setup.Setup)
  («from» : P) (j : Std.U16) (signed : bytes.bytes.Bytes) (now : Std.U64) :
  Result (Bool × (desk.gate.Gate P))
  := do
  let i ← bytes.bytes.Bytes.len signed
  let step ←
    if i > 4#usize
    then
      do
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref signed
      Slice.index_usize s 4#usize
    else ok 0#u8
  let i1 ← bytes.bytes.Bytes.len signed
  let i2 ← lift (UScalar.cast .U32 i1)
  let a := Array.repeat 48#usize 0#u8
  let b ← desk.gate.vouches step
  if b
  then
    let b1 ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Std.U8 ×
        Std.U16)) (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 core.cmp.OrdU16)
        (Pair.Insts.CoreCmpOrd core.cmp.OrdU8 core.cmp.OrdU16) self.vouches
        (step, j)
    if b1
    then ok (false, self)
    else
      let b2 ←
        desk.gate.Gate.spent corecloneCloneInst corecmpOrdInst self «from»
          desk.gate.VOUCH now
      if b2
      then ok (false, self)
      else
        let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref signed
        let b3 ← posts.fits setup { step, size := i2, digest := a } s
        if b3
        then
          let s1 ←
            bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref signed
          let b4 ← desk.gate.listed setup step j s1
          if b4
          then
            let (_, bm) ←
              alloc.collections.btree.map.BTreeMap.insert
                core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd
                core.cmp.OrdU8 core.cmp.OrdU16) self.vouches (step, j) signed
            ok (true, { self with vouches := bm })
          else
            let t ← corecloneCloneInst.clone «from»
            let (_, bm) ←
              alloc.collections.btree.map.BTreeMap.insert
                core.core.clone.CloneGlobal (Pair.Insts.CoreCmpOrd
                corecmpOrdInst core.cmp.OrdU8) self.tried (t, desk.gate.VOUCH)
                now
            ok (false, { self with tried := bm })
        else ok (false, self)
  else ok (false, self)

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::vouch]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.Gate.vouch
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.gate.Gate P) (chain : desk.Chain P) («from» : P)
  (signed : bytes.bytes.Bytes) (now : Std.U64) :
  Result (Bool × (desk.gate.Gate P))
  := do
  match chain.session with
  | none => ok (false, self)
  | some session =>
    let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global chain.names
    let s := alloc.vec.Vec.deref v
    let o ← desk.place corecmpOrdInst s «from»
    match o with
    | none => ok (false, self)
    | some j =>
      let s1 ←
        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global session.setup
      desk.gate.Gate.test corecloneCloneInst corecmpOrdInst self s1 «from» j
        signed now

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::admits]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.Gate.admits
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.gate.Gate P) (chain : desk.Chain P)
  (pool : Slice board.Entry) («from» : P) (entry : board.Entry) (now : Std.U64)
  :
  Result Bool
  := do
  match chain.session with
  | none => ok false
  | some session =>
    let v ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global chain.names
    let s := alloc.vec.Vec.deref v
    let (signer, kind) ← desk.gate.signer corecmpOrdInst s entry «from»
    if signer
    then
      let b ← board.Session.awaits session entry
      if b
      then
        let b1 ← desk.gate.pooled pool entry
        if b1
        then ok false
        else
          let b2 ←
            desk.gate.Gate.spent corecloneCloneInst corecmpOrdInst self «from»
              kind now
          ok (¬ b2)
      else ok false
    else ok false

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::judge]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.Gate.judge
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.gate.Gate P) (session : board.Session)
  («from» : P) (entry : board.Entry) (now : Std.U64) :
  Result (desk.gate.Verdict × (desk.gate.Gate P))
  := do
  let o ← board.Entry.place entry
  let b := core.option.Option.is_none o
  if b
  then
    let t ← corecloneCloneInst.clone «from»
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        (Pair.Insts.CoreCmpOrd corecmpOrdInst core.cmp.OrdU8) self.tried (t,
        desk.gate.ROOT) now
    ok (desk.gate.Verdict.Tested, { self with tried := bm })
  else
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global session.setup
    let b1 ← board.Entry.authentic entry s
    if b1
    then ok (desk.gate.Verdict.Pooled, self)
    else
      let t ← corecloneCloneInst.clone «from»
      let (_, bm) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          (Pair.Insts.CoreCmpOrd corecmpOrdInst core.cmp.OrdU8) self.tried (t,
          desk.gate.ENTRY) now
      ok (desk.gate.Verdict.Refused, { self with tried := bm })

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::quorum]: loop body 0:
    Source: 'prepared/src/desk/gate.rs' -/
@[rust_loop_body]
def _root_.chain_prepared.desk.gate.Gate.quorum_loop.body
  (step : Std.U8) (own : Option bytes.bytes.Bytes)
  (iter : alloc.collections.btree.map.Iter (Std.U8 × Std.U16)
  bytes.bytes.Bytes)
  (held : alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes)) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Std.U8 × Std.U16)
    bytes.bytes.Bytes) × (alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes ×
    bytes.bytes.Bytes))) (alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes ×
    bytes.bytes.Bytes)))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done held)
  | some p =>
    let ((i, i1), signed) := p
    if i = step
    then
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref signed
      let b ← desk.gate.same_body s own
      if b
      then
        let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone signed
        let b2 ← bytes.bytes.Bytes.new
        let held1 ← alloc.vec.Vec.push held (i1, b1, b2)
        ok (cont (iter1, held1))
      else ok (cont (iter1, held))
    else ok (cont (iter1, held))

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::quorum]: loop 0:
    Source: 'prepared/src/desk/gate.rs' -/
@[rust_loop]
def _root_.chain_prepared.desk.gate.Gate.quorum_loop
  (iter : alloc.collections.btree.map.Iter (Std.U8 × Std.U16)
  bytes.bytes.Bytes) (step : Std.U8) (own : Option bytes.bytes.Bytes)
  (held : alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes)) :
  Result (alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes))
  := do
  loop
    (fun (iter1, held1) => desk.gate.Gate.quorum_loop.body step own iter1
      held1)
    (iter, held)

/-- [chain_prepared::desk::gate::{chain_prepared::desk::gate::Gate<P>}::quorum]:
    Source: 'prepared/src/desk/gate.rs' -/
def _root_.chain_prepared.desk.gate.Gate.quorum
  {P : Type} (corecloneCloneInst : core.clone.Clone P) (corecmpOrdInst :
  core.cmp.Ord P) (self : desk.gate.Gate P) (step : Std.U8)
  (own : Option bytes.bytes.Bytes) (t : Std.Usize) :
  Result (Option (alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes ×
    bytes.bytes.Bytes)))
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.vouches
  let held ←
    desk.gate.Gate.quorum_loop iter step own (alloc.vec.Vec.new (Std.U16 ×
      bytes.bytes.Bytes × bytes.bytes.Bytes))
  let i := alloc.vec.Vec.len held
  if i < t
  then ok none
  else ok (some held)

end chain_prepared
