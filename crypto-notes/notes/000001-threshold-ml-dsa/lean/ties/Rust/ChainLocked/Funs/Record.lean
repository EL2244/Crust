-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.CoreSrcArrayEquality
import Rust.ChainLocked.Funs.CoreSrcArrayMod
import Rust.ChainLocked.Funs.CoreSrcBorrow
import Rust.ChainLocked.Funs.CoreSrcOption
import Rust.ChainLocked.Funs.Maps
import Rust.ChainLocked.Funs.Session
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::record::tab_of]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.tab_of
  (card : Slice Std.U8) : Result (Option (Array Std.U8 64#usize)) := do
  let i := Slice.len card
  if i < 64#usize
  then ok none
  else
    let tab := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut tab)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) card
        { «end» := 64#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let tab1 := to_slice_mut_back s2
    ok (some tab1)

/-- [chain_locked::record::vouched]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.vouched
  (committee : chain_core.committee.Committee) (domain : Array Std.U8 48#usize)
  (epoch : Std.U64) (count : Std.Usize) (card : Slice Std.U8) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  let i ← chain_core.committee.Committee.size committee
  let r ← freshet.setting.Setting.new i
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← freshet.table.Terms.decode val card 64#usize
    let o1 ← core.result.Result.ok r1
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (terms, «at») := val1
      let i1 ← freshet.setting.Setting.list_len val count
      let «end» ← «at» + i1
      let o2 ← session.members val committee domain
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let o3 ← record.tab_of card
        let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let body ← freshet.card.statement val2 val3 terms
          let v ← session.note domain epoch
          let b ←
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8
              terms.note v
          let named : Bool ←
            if b
            then if terms.first = 1#u64
                 then ok (count > val.f)
                 else ok false
            else ok false
          if named
          then
            let i2 := Slice.len card
            if «end» <= i2
            then
              let s := alloc.vec.Vec.deref body
              let s1 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) card
                  { start := «at», «end» }
              let b1 ← chain_core.list.check committee domain s count s1
              if b1
              then ok (some («at», «end»))
              else ok none
            else ok none
          else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (Std.Usize × Std.Usize) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (Std.Usize × Std.Usize) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Std.Usize × Std.Usize) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.Usize × Std.Usize) residual

/-- [chain_locked::record::NOTHING]
    Source: 'locked/src/record.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.record.NOTHING : Std.U8 := 0#u8

/-- [chain_locked::record::CARD]
    Source: 'locked/src/record.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.record.CARD : Std.U8 := 1#u8

/-- [chain_locked::record::RETIREMENT]
    Source: 'locked/src/record.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.record.RETIREMENT : Std.U8 := 2#u8

/-- [chain_locked::record::max_record]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.max_record (members : Std.Usize) : Result Std.Usize := do
  let i ← 1#usize + 64#usize
  let i1 ← i + 15#usize
  let i2 ← i1 + 56#usize
  let i3 ← 16#usize * nilas.suite.PK_LEN
  let i4 ← i2 + i3
  let i5 ← chain_core.committee.quorum members
  let i6 ← chain_core.list.size members i5
  i4 + i6

/-- [chain_locked::record::served]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.served (card : Slice Std.U8) : Result (Option Std.U64) := do
  let i := Slice.len card
  let i1 ← 73#usize + chain_core.DIGEST
  if i < i1
  then ok none
  else
    let i2 ← 65#usize + chain_core.DIGEST
    let i3 ← chain_core.bytes.get_u64 card i2
    ok (some i3)

/-- [chain_locked::record::{impl core::clone::Clone for chain_locked::record::Board}::clone]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Board.Insts.CoreCloneClone.clone
  (self : record.Board) : Result record.Board := do
  let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone self.running
  let b1 ← lift (core.clone.impls.CloneBool.clone self.retired)
  let b2 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone self.next
  ok { running := b, retired := b1, next := b2 }

/-- Trait implementation: [chain_locked::record::{impl core::clone::Clone for chain_locked::record::Board}]
    Source: 'locked/src/record.rs' -/
@[reducible]
def _root_.chain_locked.record.Board.Insts.CoreCloneClone : core.clone.Clone record.Board := {
  clone := record.Board.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_locked::record::{impl core::marker::StructuralPartialEq for chain_locked::record::Board}]
    Source: 'locked/src/record.rs' -/
@[reducible]
def _root_.chain_locked.record.Board.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq record.Board := {
}

/-- [chain_locked::record::{impl core::cmp::PartialEq<chain_locked::record::Board> for chain_locked::record::Board}::eq]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Board.Insts.CoreCmpPartialEqBoard.eq
  (self : record.Board) (other : record.Board) : Result Bool := do
  if self.retired = other.retired
  then
    let b ←
      bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq self.running
        other.running
    if b
    then bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq self.next other.next
    else ok false
  else ok false

/-- Trait implementation: [chain_locked::record::{impl core::cmp::PartialEq<chain_locked::record::Board> for chain_locked::record::Board}]
    Source: 'locked/src/record.rs' -/
@[reducible]
impl_def record.Board.Insts.CoreCmpPartialEqBoard : core.cmp.PartialEq
  record.Board record.Board := {
  eq := record.Board.Insts.CoreCmpPartialEqBoard.eq
  ne := core.cmp.PartialEq.ne.trait_default
    record.Board.Insts.CoreCmpPartialEqBoard
}

/-- [chain_locked::record::{chain_locked::record::Board}::empty]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Board.empty : Result record.Board := do
  let b ← bytes.bytes.Bytes.new
  let b1 ← bytes.bytes.Bytes.new
  ok { running := b, retired := false, next := b1 }

/-- [chain_locked::record::{chain_locked::record::Board}::carded]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Board.carded
  (self : record.Board) (committee : chain_core.committee.Committee)
  (domain : Array Std.U8 48#usize) («at» : Std.U64) (card : Slice Std.U8) :
  Result (Option record.Board)
  := do
  let i ← «at» + 1#u64
  let i1 ← chain_core.committee.Committee.size committee
  let i2 ← chain_core.committee.quorum i1
  let o ← record.vouched committee domain i i2 card
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (head, _) := val
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) card
        { «end» := head }
    let b ← bytes.bytes.Bytes.copy_from_slice s
    let b1 ← record.Board.Insts.CoreCloneClone.clone self
    ok (some { b1 with next := b })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      record.Board residual

/-- [chain_locked::record::{chain_locked::record::Board}::ended]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Board.ended
  (self : record.Board) (committee : chain_core.committee.Committee)
  (domain : Array Std.U8 48#usize) (calls : Slice Std.U8) :
  Result (Option record.Board)
  := do
  let n ← chain_core.committee.Committee.size committee
  let i ← chain_core.committee.faults n
  let count ← i + 1#usize
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref self.running
  let o ← record.tab_of s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let body ← freshet.members.retirement val
    let size ← chain_core.list.size n count
    let i1 := Slice.len calls
    if size <= i1
    then
      let s1 := alloc.vec.Vec.deref body
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) calls
          { «end» := size }
      let b ← chain_core.list.check committee domain s1 count s2
      if b
      then
        let b1 ← record.Board.Insts.CoreCloneClone.clone self
        ok (some { b1 with retired := true })
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      record.Board residual

/-- [chain_locked::record::{chain_locked::record::Board}::apply]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Board.apply
  (self : record.Board) (committee : chain_core.committee.Committee)
  (domain : Array Std.U8 48#usize) («at» : Std.U64) (payload : Slice Std.U8) :
  Result (Option record.Board)
  := do
  let b ← core.slice.Slice.is_empty payload
  if b
  then ok none
  else
    let i ← Slice.index_usize payload 0#usize
    if i = record.NOTHING
    then let b1 ← record.Board.Insts.CoreCloneClone.clone self
         ok (some b1)
    else
      let i1 ← Slice.index_usize payload 0#usize
      if i1 = record.CARD
      then
        let b1 ← bytes.bytes.Bytes.is_empty self.next
        if b1
        then
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) payload
              { start := 1#usize }
          record.Board.carded self committee domain «at» s
        else
          let i2 ← Slice.index_usize payload 0#usize
          if i2 = record.RETIREMENT
          then
            let b2 ← bytes.bytes.Bytes.is_empty self.running
            if b2
            then ok none
            else
              if self.retired
              then ok none
              else
                let s ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    payload { start := 1#usize }
                record.Board.ended self committee domain s
          else ok none
      else
        let i2 ← Slice.index_usize payload 0#usize
        if i2 = record.RETIREMENT
        then
          let b1 ← bytes.bytes.Bytes.is_empty self.running
          if b1
          then ok none
          else
            if self.retired
            then ok none
            else
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  payload { start := 1#usize }
              record.Board.ended self committee domain s
        else ok none

/-- [chain_locked::record::{chain_locked::record::Board}::after]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Board.after
  (self : record.Board) (length : Std.U64)
  (committee : chain_core.committee.Committee)
  (header : chain_core.header.Header) (payload : Slice Std.U8) :
  Result (Option (record.Board × Bool))
  := do
  let b ← chain_core.header.is_last length header.height
  if b
  then
    let b1 ← core.slice.Slice.is_empty payload
    if b1
    then ok none
    else
      let i ← Slice.index_usize payload 0#usize
      if i != record.NOTHING
      then ok none
      else
        let b2 ← chain_core.header.Header.is_turn header
        if b2
        then let b3 ← record.Board.empty
             ok (some (b3, false))
        else
          let b3 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone self.next
          let b4 ← record.Board.empty
          ok (some ({ b4 with running := b3 }, false))
  else
    let i ← chain_core.header.epoch length header.height
    let o ← record.Board.apply self committee header.domain i payload
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b1 ← bytes.bytes.Bytes.is_empty val.running
      if b1
      then ok (some (val, false))
      else ok (some (val, ¬ val.retired))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (record.Board × Bool) residual

/-- [chain_locked::record::{chain_locked::record::Board}::offer]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Board.offer
  (self : record.Board) (committee : Option chain_core.committee.Committee)
  (domain : Array Std.U8 48#usize) («at» : Std.U64) (kind : Std.U8)
  (offer : Option bytes.bytes.Bytes) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let record1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) kind
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch offer
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref val
    let record2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 record1 s
    let i := alloc.vec.Vec.len record2
    if i = 1#usize
    then ok (some record2)
    else
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch committee
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s1 := alloc.vec.Vec.deref record2
        let o ← record.Board.apply self val1 domain «at» s1
        let b := core.option.Option.is_some o
        if b
        then ok (some record2)
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec Std.U8) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [chain_locked::record::fits]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.fits
  (length : Std.U64) (height : Std.U64) (stored : Std.U64) : Result Bool := do
  let i ← stored + 1#u64
  let i1 ← height + 1#u64
  let i2 ← chain_core.header.epoch length i1
  let i3 ← i2 * length
  if i >= i3
  then let i4 ← height + 1#u64
       ok (stored <= i4)
  else ok false

/-- [chain_locked::record::found]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.found
  (height : Std.U64) (stored : Option (Std.U64 × record.Board × record.Board))
  :
  Result (Std.U64 × record.Board)
  := do
  match stored with
  | none => let b ← record.Board.empty
            ok (height, b)
  | some t =>
    let («at», before, after) := t
    if «at» > height
    then ok («at», before)
    else ok («at», after)

/-- [chain_locked::record::{chain_locked::record::Records}::recall]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.recall
  (self : record.Records) (card : bytes.bytes.Bytes) :
  Result record.Records
  := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref card
  let o ← record.served s
  match o with
  | none => ok self
  | some epoch =>
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone card
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 self.cards epoch b
    ok { self with cards := bm }

/-- [chain_locked::record::{chain_locked::record::Records}::new]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.new
  (stored : Option (Std.U64 × record.Board × record.Board)) :
  Result record.Records
  := do
  let blocks ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (Array Std.U8 48#usize)
      record.After
  let cards ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U64 bytes.bytes.Bytes
  let b ← record.Board.empty
  match stored with
  | none =>
    ok
      { blocks, committee := none, cards, stored := (0#u64, b), asked := none }
  | some t =>
    let (_, before, after) := t
    let records ←
      record.Records.recall
        { blocks, committee := none, cards, stored := (0#u64, b), asked := none
        } before.running
    let records1 ← record.Records.recall records before.next
    let records2 ← record.Records.recall records1 after.running
    record.Records.recall records2 after.next

/-- [chain_locked::record::{chain_locked::record::Records}::card]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.card
  (self : record.Records) (epoch : Std.U64) :
  Result (Option bytes.bytes.Bytes)
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
      self.cards epoch
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone val
    ok (some b)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      bytes.bytes.Bytes residual

/-- [chain_locked::record::{chain_locked::record::Records}::forget]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.forget (self : record.Records) : Result record.Records := do
  let bm ←
    alloc.collections.btree.map.BTreeMap.clear core.core.clone.CloneGlobal
      self.cards
  ok { self with cards := bm }

/-- [chain_locked::record::{chain_locked::record::Records}::open]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.open (self : record.Records) : Result Bool := do
  let (_, b) := self.stored
  bytes.bytes.Bytes.is_empty b.next

/-- [chain_locked::record::{chain_locked::record::Records}::tested]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.tested
  (self : record.Records) (digest : Array Std.U8 48#usize) : Result Bool := do
  alloc.collections.btree.map.BTreeMap.contains_key core.core.clone.CloneGlobal
    (core.borrow.Borrow.Blanket (Array Std.U8 48#usize))
    (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) (Array.Insts.CoreCmpOrd
    48#usize core.cmp.OrdU8) self.blocks digest

/-- [chain_locked::record::{chain_locked::record::Records}::board]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.board
  (self : record.Records) (digest : Array Std.U8 48#usize) :
  Result (Option record.Board)
  := do
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Array Std.U8 48#usize))
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) (Array.Insts.CoreCmpOrd
      48#usize core.cmp.OrdU8) self.blocks digest
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← record.Board.Insts.CoreCloneClone.clone val.board
    ok (some b)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      record.Board residual

/-- [chain_locked::record::{chain_locked::record::Records}::note]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.note
  (self : record.Records) (digest : Array Std.U8 48#usize) (height : Std.U64)
  (board : record.Board) (locked : Bool) :
  Result record.Records
  := do
  let (_, bm) ←
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) self.blocks digest
      ({ height, board, locked } : record.After)
  ok { self with blocks := bm }

/-- [chain_locked::record::{chain_locked::record::Records}::locked]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.locked
  (self : record.Records) (payload : Slice Std.U8) : Result Bool := do
  let i := Slice.len payload
  if i != chain_core.DIGEST
  then ok false
  else
    let a ← chain_core.bytes.get_digest payload 0#usize
    let o ←
      alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket (Array Std.U8 48#usize))
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) self.blocks a
    match o with
    | none => ok false
    | some after => ok after.locked

/-- [chain_locked::record::{chain_locked::record::Records}::stalled]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.stalled
  (self : record.Records) (epoch : Std.U64) :
  Result (Bool × record.Records)
  := do
  let (_, b) := self.stored
  if b.retired
  then ok (false, self)
  else
    let first ←
      core.cmp.PartialEq.ne.trait_default
        (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
        self.asked (some epoch)
    ok (first, { self with asked := (some epoch) })

/-- [chain_locked::record::{chain_locked::record::Records}::build]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.build
  (self : record.Records) (length : Std.U64)
  (parent : chain_core.header.Header)
  (retirements : alloc.collections.btree.map.BTreeMap Std.U64 bytes.bytes.Bytes
  Global)
  (cards : alloc.collections.btree.map.BTreeMap Std.U64 bytes.bytes.Bytes
  Global) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let height ← parent.height + 1#u64
  let a ← chain_core.header.Header.digest parent
  let o ←
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket (Array Std.U8 48#usize))
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) (Array.Insts.CoreCmpOrd
      48#usize core.cmp.OrdU8) self.blocks a
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let «at» ← chain_core.header.epoch length height
    let domain ← chain_core.header.domain_after parent
    let b ← chain_core.header.is_last length height
    let committee ←
      if b
      then ok none
      else core.option.Option.as_ref self.committee
    let o1 ←
      alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
        retirements «at»
    let o2 ←
      record.Board.offer val.board committee domain «at» record.RETIREMENT o1
    match o2 with
    | none =>
      let i ← «at» + 1#u64
      let o3 ←
        alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
          (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
          cards i
      let o4 ←
        record.Board.offer val.board committee domain «at» record.CARD o3
      match o4 with
      | none =>
        let s ← lift (Array.to_slice (Array.make 1#usize [ record.NOTHING ]))
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        ok (some v)
      | some _ => ok o4
    | some _ => ok o2
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [chain_locked::record::remove]: loop body 0:
    Source: 'locked/src/record.rs' -/
@[rust_loop_body]
def _root_.chain_locked.record.remove_loop.body
  (old : Slice (Array Std.U8 48#usize)) (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize)
  record.After Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize) record.After
    Global)) (alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize)
    record.After Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some k =>
    let a ← Slice.index_usize old k
    let (_, blocks1) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket (Array Std.U8 48#usize))
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)
        (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) blocks a
    ok (cont (iter1, blocks1))

/-- [chain_locked::record::remove]: loop 0:
    Source: 'locked/src/record.rs' -/
@[rust_loop]
def _root_.chain_locked.record.remove_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize)
  record.After Global) (old : Slice (Array Std.U8 48#usize)) :
  Result (alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize)
    record.After Global)
  := do
  loop
    (fun (iter1, blocks1) => record.remove_loop.body old iter1 blocks1)
    (iter, blocks)

/-- [chain_locked::record::remove]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.remove
  (blocks : alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize)
  record.After Global) (old : Slice (Array Std.U8 48#usize)) :
  Result (alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize)
    record.After Global)
  := do
  let i := Slice.len old
  record.remove_loop { start := 0#usize, «end» := i } blocks old

/-- [chain_locked::record::{chain_locked::record::Records}::prune]: loop body 0:
    Source: 'locked/src/record.rs' -/
@[rust_loop_body]
def _root_.chain_locked.record.Records.prune_loop.body
  (digest : Array Std.U8 48#usize) (height : Std.U64)
  (iter : alloc.collections.btree.map.Iter (Array Std.U8 48#usize)
  record.After) (old : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (Array Std.U8
    48#usize) record.After) × (alloc.vec.Vec (Array Std.U8 48#usize)))
    (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done old)
  | some p =>
    let (held1, after) := p
    if after.height <= height
    then
      let b ←
        core.cmp.impls.PartialEqShared.ne (Array.Insts.CoreCmpPartialEqArray
          48#usize core.cmp.PartialEqU8) held1 digest
      if b
      then let old1 ← alloc.vec.Vec.push old held1
           ok (cont (iter1, old1))
      else ok (cont (iter1, old))
    else ok (cont (iter1, old))

/-- [chain_locked::record::{chain_locked::record::Records}::prune]: loop 0:
    Source: 'locked/src/record.rs' -/
@[rust_loop]
def _root_.chain_locked.record.Records.prune_loop
  (iter : alloc.collections.btree.map.Iter (Array Std.U8 48#usize)
  record.After) (digest : Array Std.U8 48#usize) (height : Std.U64)
  (old : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, old1) => record.Records.prune_loop.body digest height iter1
      old1)
    (iter, old)

/-- [chain_locked::record::{chain_locked::record::Records}::prune]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.prune
  (self : record.Records) (digest : Array Std.U8 48#usize) (height : Std.U64) :
  Result record.Records
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal
      self.blocks
  let old ←
    record.Records.prune_loop iter digest height (alloc.vec.Vec.new (Array
      Std.U8 48#usize))
  let s := alloc.vec.Vec.deref old
  let bm ← record.remove self.blocks s
  ok { self with blocks := bm }

/-- [chain_locked::record::{chain_locked::record::Records}::finalized]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.finalized
  (self : record.Records) (length : Std.U64)
  (header : chain_core.header.Header) (digest : Array Std.U8 48#usize)
  (committee : chain_core.committee.Committee) :
  Result (record.Settled × record.Records)
  := do
  let i ← header.height + 1#u64
  let «at» ← chain_core.header.epoch length i
  let a ←
    alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket (Array Std.U8
      48#usize)) (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8)
      (Array.Insts.CoreCmpOrd 48#usize core.cmp.OrdU8) self.blocks digest
  let board ← record.Board.Insts.CoreCloneClone.clone a.board
  let self1 ← record.Records.prune self digest header.height
  let c ← chain_core.committee.Committee.Insts.CoreCloneClone.clone committee
  let b ← bytes.bytes.Bytes.is_empty board.running
  let bm ←
    if b
    then
      do
      let (_, bm1) ←
        alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
          (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
          self1.cards «at»
      ok bm1
    else
      do
      let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone board.running
      let (_, bm1) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          core.cmp.OrdU64 self1.cards «at» b1
      ok bm1
  let i1 ← lift (core.num.U64.saturating_sub «at» 2#u64)
  let bm1 ← maps.keep bm i1 none
  let b1 ←
    record.Records.open { self1 with committee := (some c), cards := bm1 }
  let recorded ←
    if b1
    then
      do
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref board.next
      record.tab_of s
    else ok none
  let ((i2, b2), b3, retired) ←
    if board.retired
    then let (_, b4) := self1.stored
         ok (self1.stored, true, ¬ b4.retired)
    else ok (self1.stored, false, false)
  let b4 ← record.Board.Insts.CoreCloneClone.clone { board with retired := b3 }
  let (before, b5) := core.mem.replace b2 b4
  let (b6, kept) ←
    if header.height <= i2
    then ok (b5, true)
    else
      do
      let b7 ←
        record.Board.Insts.CoreCmpPartialEqBoard.eq before
          { board with retired := b3 }
      let b8 : Bool ←
        if b7
        then
          do
          let b9 ← chain_core.header.is_last length header.height
          ok (¬ b9)
        else ok false
      ok (b5, b8)
  let i3 ← if kept
           then ok i2
           else ok header.height
  let b7 ← chain_core.header.Header.is_turn header
  if kept
  then
    ok ({ recorded, retired, turn := b7, write := none },
      { self1 with committee := (some c), cards := bm1, stored := (i3, b6) })
  else
    ok
      ({
         recorded,
         retired,
         turn := b7,
         write := (some (before, { board with retired := b3 }))
       },
      { self1 with committee := (some c), cards := bm1, stored := (i3, b6) })

/-- [chain_locked::record::{chain_locked::record::Records}::resume]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.Records.resume
  (self : record.Records) (digest : Array Std.U8 48#usize) (height : Std.U64)
  (running : Std.U64) (p : (Std.U64 × record.Board))
  (committee : chain_core.committee.Committee) :
  Result record.Records
  := do
  let («at», board) := p
  let bm ← maps.keep self.cards 0#u64 (some running)
  let b ← bytes.bytes.Bytes.is_empty board.running
  let bm1 ←
    if b
    then ok bm
    else
      do
      let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone board.running
      let (_, bm2) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          core.cmp.OrdU64 bm running b1
      ok bm2
  let b1 ← record.Board.Insts.CoreCloneClone.clone board
  record.Records.note
    {
      self
        with
        committee := (some committee), cards := bm1, stored := («at», b1)
    } digest height board false

/-- [chain_locked::record::recorded]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.recorded
  (n : Std.Usize) (domain : Array Std.U8 48#usize) (epoch : Std.U64)
  (card : Slice Std.U8) :
  Result (Option (freshet.setting.Setting × freshet.card.Carded))
  := do
  let r ← freshet.setting.Setting.new n
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← freshet.card.Carded.read val card
    let o1 ← core.result.Result.ok r1
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (carded, _) := val1
      let v ← session.note domain epoch
      let b ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8
          carded.terms.note v
      if b
      then ok (some (val, carded))
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (freshet.setting.Setting × freshet.card.Carded) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (freshet.setting.Setting × freshet.card.Carded) residual

/-- [chain_locked::record::find]: loop body 0:
    Source: 'locked/src/record.rs' -/
@[rust_loop_body]
def _root_.chain_locked.record.find_loop.body
  (kept : Slice ((alloc.sync.Arc freshet.table.Table) × (zeroize.Zeroizing
  (alloc.vec.Vec Std.U8)))) (tab : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len kept
  if «at» < i
  then
    let (a, _) ← Slice.index_usize kept «at»
    let t ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 t.tab tab
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [chain_locked::record::find]: loop 0:
    Source: 'locked/src/record.rs' -/
@[rust_loop]
def _root_.chain_locked.record.find_loop
  (kept : Slice ((alloc.sync.Arc freshet.table.Table) × (zeroize.Zeroizing
  (alloc.vec.Vec Std.U8)))) (tab : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => record.find_loop.body kept tab at1)
    «at»

/-- [chain_locked::record::find]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.find
  (kept : Slice ((alloc.sync.Arc freshet.table.Table) × (zeroize.Zeroizing
  (alloc.vec.Vec Std.U8)))) (tab : Array Std.U8 64#usize) :
  Result (Option Std.Usize)
  := do
  let «at» ← record.find_loop kept tab 0#usize
  let i := Slice.len kept
  if «at» < i
  then ok (some «at»)
  else ok none

/-- [chain_locked::record::below]:
    Source: 'locked/src/record.rs' -/
def _root_.chain_locked.record.below
  («at» : Std.U64) (signs : Bool) (served : Bool) : Result Std.U64 := do
  if signs
  then let i ← lift (core.convert.num.FromU64Bool.from (¬ served))
       «at» + i
  else ok core.num.U64.MAX

end chain_locked
