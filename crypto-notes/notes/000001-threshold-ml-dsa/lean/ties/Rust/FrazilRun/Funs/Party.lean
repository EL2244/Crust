-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRun.Types
import Rust.FrazilRun.Funs.Batch
import Rust.FrazilRun.Funs.CoreSrcArrayEquality
import Rust.FrazilRun.Funs.Fixed
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : frazil.Ext]

/-- [frazil::party::MOST_ENTRIES]
    Source: 'frazil/src/party.rs' -/
@[global_simps, irreducible] def _root_.frazil.party.MOST_ENTRIES : Std.Usize := 1024#usize

/-- [frazil::party::levers::answers]:
    Source: 'frazil/src/party/levers.rs' -/
def _root_.frazil.party.levers.answers
  (entries : Slice Std.U8) («at» : Std.Usize) : Result Bool := do
  let i := Slice.len entries
  if «at» < i
  then
    let i1 ← Slice.index_usize entries «at»
    if i1 = view.INDEX_LIST
    then ok true
    else let i2 ← Slice.index_usize entries «at»
         ok (i2 = view.RESPOND)
  else ok false

/-- [frazil::party::three]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.three (s : list.Signer) : Result Bool := do
  profile.Form.Insts.CoreCmpPartialEqForm.eq s.share.group.profile.form
    profile.Form.Three

/-- [frazil::party::leave]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.leave
  (s : list.Signer) (stock1 : stock.Stock) (pair : (view.Name × view.Name))
  (frees : Bool) (spends : Bool) :
  Result stock.Stock
  := do
  let unmasked ← if frees
                 then ok (some stock.Mark.Free)
                 else ok none
  let (n, n1) := pair
  let o ← stock.Stock.kit_mark stock1 n1
  let masked ← stock.marked o stock.Mark.Masked
  let unmasked1 ←
    if masked
    then
      do
      let i ← rule.KIT_MARK
      let b ← list.Signer.holds s i
      if b
      then ok none
      else ok unmasked
    else ok unmasked
  let stock2 ←
    if spends
    then stock.Stock.mark_attempt stock1 n unmasked
    else
      if frees
      then stock.Stock.mark_attempt stock1 n unmasked
      else ok stock1
  let b ← party.three s
  if b
  then stock.Stock.mark_kit stock2 n1 unmasked1
  else ok stock2

/-- [frazil::party::{frazil::party::Party}::close]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.close_loop.body
  (s : list.Signer) (v : alloc.vec.Vec list.List) («at» : Std.Usize)
  (keep : Std.Usize) (forgets : Bool) (iter : core.ops.range.Range Std.Usize)
  (s1 : stock.Stock) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stock.Stock)
    stock.Stock)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s1)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v
        «at»
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        view.Name)) l.positions i
    let s2 ← party.leave s s1 p (i >= keep) forgets
    ok (cont (iter1, s2))

/-- [frazil::party::{frazil::party::Party}::close]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.close_loop
  (iter : core.ops.range.Range Std.Usize) (s : list.Signer) (s1 : stock.Stock)
  (v : alloc.vec.Vec list.List) («at» : Std.Usize) (keep : Std.Usize)
  (forgets : Bool) :
  Result stock.Stock
  := do
  loop
    (fun (iter1, s2) => party.Party.close_loop.body s v «at» keep forgets iter1
      s2)
    (iter, s1)

/-- [frazil::party::{frazil::party::Party}::close]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.close
  (self : party.Party) («at» : Std.Usize) (keep : Std.Usize) :
  Result party.Party
  := do
  let i ← rule.FORGET
  let b ← list.Signer.holds self.signer i
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
      self.lists «at»
  let i1 := alloc.vec.Vec.len l.positions
  let s ←
    party.Party.close_loop { start := 0#usize, «end» := i1 } self.signer
      self.stock self.lists «at» keep (b || (keep = profile.MOST_POSITIONS))
  let v ←
    if b || (keep = profile.MOST_POSITIONS)
    then do
         let (_, v1) ← alloc.vec.Vec.remove Global self.lists «at»
         ok v1
    else ok self.lists
  let s1 ← stock.Stock.sweep s
  ok { self with stock := s1, lists := v }

/-- [frazil::party::{frazil::party::Party}::show]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.show
  (self : party.Party) («at» : Std.Usize) (position : Std.Usize)
  (key1 : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party)
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
      self.lists «at»
  let whole ← view.key_bytes self.signer.share.group.profile
  let i := alloc.vec.Vec.len l.accept
  let good : Bool ←
    if position < i
    then
      do
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) l.accept position
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
          { «end» := whole }
      let b ← seed_engine.hash.same s key1
      if b
      then ok true
      else
        let i1 ← rule.SHOWING
        let b1 ← list.Signer.holds self.signer i1
        ok (¬ b1)
    else ok false
  if good
  then
    let i1 ← position + 1#usize
    let self1 ← party.Party.close self «at» i1
    ok (core.result.Result.Ok (), self1)
  else
    let self1 ← party.Party.close self «at» profile.MOST_POSITIONS
    ok (core.result.Result.Err seed_engine.Abort.Test, self1)

/-- [frazil::party::hits]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.hits
  («name» : view.Name) (first : Slice Std.U8) (kind : Std.U8)
  («at» : Std.Usize) (this : Bool) :
  Result Bool
  := do
  let b ← stock.begins «name».batch first
  if b
  then
    if kind = 3#u8
    then ok true
    else if this
         then ok («name».index = «at»)
         else ok false
  else ok false

/-- [frazil::party::index]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.index (b : Slice Std.U8) : Result Std.Usize := do
  let i ← Slice.index_usize b 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize b 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← 256#usize * i3
  i1 + i4

/-- [frazil::party::{frazil::party::Party}::list]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.list_loop.body
  (v : alloc.vec.Vec list.List) («name» : Slice Std.U8)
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
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v
          i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) «name»
          { «end» := 8#usize }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) «name»
          { start := 8#usize }
      let i1 ← party.index s1
      let b1 ← party.hits l.coin s 2#u8 i1 true
      if b1
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil::party::{frazil::party::Party}::list]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.list_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  («name» : Slice Std.U8) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.list_loop.body v «name» iter1 out1)
    (iter, out)

/-- [frazil::party::{frazil::party::Party}::list]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.list
  (self : party.Party) («name» : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.lists
  party.Party.list_loop { start := 0#usize, «end» := i } self.lists «name» none

/-- [frazil::party::levers::{frazil::party::Party}::rest]:
    Source: 'frazil/src/party/levers.rs' -/
def _root_.frazil.party.levers.Party.rest
  (self : party.Party) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let i := Slice.len b
  if i < 10#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let o ← party.Party.list self b
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used, self)
    | some «at» =>
      let i1 := Slice.len b
      let i2 ← view.key_bytes self.signer.share.group.profile
      let i3 ← 11#usize + i2
      if i1 != i3
      then
        let self1 ← party.Party.close self «at» profile.MOST_POSITIONS
        ok (core.result.Result.Err seed_engine.Abort.Malformed, self1)
      else
        let l ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
            self.lists «at»
        if l.index
        then
          let (l1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              list.List) self.lists «at»
          let i4 ← Slice.index_usize b 10#usize
          let i5 ← lift (UScalar.cast .Usize i4)
          let (out, l2) ← list.levers.List.take_rest l1 i5
          let v := index_mut_back l2
          let i6 ← Slice.index_usize b 10#usize
          let i7 ← lift (UScalar.cast .Usize i6)
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
              { start := 11#usize }
          let (r, self1) ← party.Party.show { self with lists := v } «at» i7 s
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (v1, _) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) out
            let (v2, _) ←
              core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v1
            ok (core.result.Result.Ok v2, self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r1, self1)
        else
          let self1 ← party.Party.close self «at» profile.MOST_POSITIONS
          ok (core.result.Result.Err seed_engine.Abort.Malformed, self1)

/-- [frazil::party::{frazil::party::Party}::list_items]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.list_items_loop.body
  (positions : Slice (view.Name × view.Name))
  (iter : core.ops.range.Range Std.Usize) (self : party.Party) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party)
    party.Party)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let (n, _) ← Slice.index_usize positions i
    let s ← stock.Stock.mark_attempt self.stock n (some stock.Mark.Listed)
    let b ← party.three self.signer
    if b
    then
      let (_, n1) ← Slice.index_usize positions i
      let s1 ← stock.Stock.mark_kit s n1 (some stock.Mark.Listed)
      ok (cont (iter1, { self with stock := s1 }))
    else ok (cont (iter1, { self with stock := s }))

/-- [frazil::party::{frazil::party::Party}::list_items]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.list_items_loop
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (positions : Slice (view.Name × view.Name)) :
  Result party.Party
  := do
  loop
    (fun (iter1, self1) => party.Party.list_items_loop.body positions iter1
      self1)
    (iter, self)

/-- [frazil::party::{frazil::party::Party}::list_items]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.list_items
  (self : party.Party) (positions : Slice (view.Name × view.Name)) :
  Result party.Party
  := do
  let i := Slice.len positions
  party.Party.list_items_loop { start := 0#usize, «end» := i } self positions

/-- [frazil::party::MOST_HELD]
    Source: 'frazil/src/party.rs' -/
@[global_simps, irreducible] def _root_.frazil.party.MOST_HELD : Std.Usize := 64#usize

/-- [frazil::party::{frazil::party::Party}::approved]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.approved
  (self : party.Party) (approval : party.Approval) (signers : Std.U32) :
  Result Bool
  := do
  let i ← profile.Profile.all self.signer.share.group.profile
  let i1 ← lift (~~~ i)
  let i2 ← lift (signers &&& i1)
  let (p, fits) ←
    if i2 = 0#u32
    then
      do
      let i3 ← core.num.U32.count_ones signers
      let i4 ← lift (UScalar.cast .Usize i3)
      let b : Bool ←
        if i4 = self.signer.share.group.profile.t
        then
          do
          let i5 ← signers >>> self.signer.share.me
          let i6 ← lift (i5 &&& 1#u32)
          ok (i6 = 1#u32)
        else ok false
      ok (self.signer.share.group.profile, b)
    else ok (self.signer.share.group.profile, false)
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.eq (Array.Insts.CoreCmpPartialEqArray
      64#usize core.cmp.PartialEqU8) (Array.Insts.CoreCmpPartialEqArray
      64#usize core.cmp.PartialEqU8) approval.key (self.signer.share.group.kid,
      self.signer.share.group.tr)
  let approved ← if b
                 then ok (approval.signers = signers)
                 else ok false
  if fits
  then
    let b1 ← profile.Profile.fixed p
    if b1
    then
      if signers = p.signers
      then
        if approved
        then let i3 := alloc.vec.Vec.len self.lists
             ok (i3 < party.MOST_HELD)
        else ok false
      else ok false
    else
      if approved
      then let i3 := alloc.vec.Vec.len self.lists
           ok (i3 < party.MOST_HELD)
      else ok false
  else ok false

/-- [frazil::party::{frazil::party::Party}::name]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.name
  (self : party.Party) (batches : Slice Std.U8) (item : Slice Std.U8) :
  Result (core.result.Result view.Name seed_engine.Abort)
  := do
  let i ← Slice.index_usize item 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let «from» ← 8#usize * i1
  let i2 := Slice.len batches
  if «from» >= i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i3 ← «from» + 8#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) batches { start := «from», «end» := i3 }
    let o ← stock.Stock.batch self.stock s
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used)
    | some «at» =>
      let v := self.stock
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
          v «at»
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) item
          { start := 1#usize }
      let i4 ← party.index s1
      ok (core.result.Result.Ok { batch := h.digest, index := i4 })

/-- [frazil::party::{frazil::party::Party}::names]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.names_loop.body
  (s : list.Signer) (o : Option seed_engine.name.Salt)
  (v : alloc.vec.Vec Std.U8) (o1 : Option batch.Batch) (s1 : stock.Stock)
  (v1 : alloc.vec.Vec list.List) (i : Std.U64) (i1 : Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (b : Slice Std.U8) (batches : Std.Usize)
  (items1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec view.Name) (fault : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    view.Name) × (Option seed_engine.Abort)) ((alloc.vec.Vec view.Name) ×
    (Option seed_engine.Abort)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (out, fault))
  | some i2 =>
    let b1 := core.option.Option.is_none fault
    if b1
    then
      let i3 ← 8#usize * batches
      let i4 ← 1#usize + i3
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := 1#usize, «end» := i4 }
      let i5 ← 3#usize * i2
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) items1
          { start := i5 }
      let r ←
        party.Party.name
          {
            signer := s,
            salt := o,
            drawn := v,
            work := o1,
            stock := s1,
            lists := v1,
            used := i,
            named := i1,
            admitted := v2
          } s2 s3
      match r with
      | core.result.Result.Ok «name» =>
        let out1 ← alloc.vec.Vec.push out «name»
        ok (cont (iter1, out1, fault))
      | core.result.Result.Err why => ok (cont (iter1, out, some why))
    else ok (cont (iter1, out, fault))

/-- [frazil::party::{frazil::party::Party}::names]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.names_loop
  (iter : core.ops.range.Range Std.Usize) (s : list.Signer)
  (o : Option seed_engine.name.Salt) (v : alloc.vec.Vec Std.U8)
  (o1 : Option batch.Batch) (s1 : stock.Stock) (v1 : alloc.vec.Vec list.List)
  (i : Std.U64) (i1 : Std.U32) (v2 : alloc.vec.Vec Std.U32) (b : Slice Std.U8)
  (batches : Std.Usize) (items1 : Slice Std.U8) (out : alloc.vec.Vec view.Name)
  (fault : Option seed_engine.Abort) :
  Result ((alloc.vec.Vec view.Name) × (Option seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, fault1) => party.Party.names_loop.body s o v o1 s1 v1 i
      i1 v2 b batches items1 iter1 out1 fault1)
    (iter, out, fault)

/-- [frazil::party::{frazil::party::Party}::names]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.names
  (self : party.Party) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec view.Name) seed_engine.Abort)
  := do
  let b1 ← party.three self.signer
  let i ← lift (UScalar.cast_fromBool .Usize b1)
  let each ← 1#usize + i
  let b2 ← core.slice.Slice.is_empty b
  if b2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 := Slice.len b
    let i2 ← Slice.index_usize b 0#usize
    let i3 ← lift (UScalar.cast .Usize i2)
    let i4 ← 8#usize * i3
    let i5 ← 5#usize + i4
    if i1 < i5
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i6 ← Slice.index_usize b 0#usize
      let batches ← lift (UScalar.cast .Usize i6)
      let i7 ← Slice.index_usize b 0#usize
      let i8 ← lift (UScalar.cast .Usize i7)
      let i9 ← 8#usize * i8
      let i10 ← 2#usize + i9
      let items1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := i10 }
      let i11 ← 8#usize * batches
      let i12 ← 1#usize + i11
      let i13 ← Slice.index_usize b i12
      let count ← lift (UScalar.cast .Usize i13)
      if count = 0#usize
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        if count > profile.MOST_POSITIONS
        then ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else
          let i14 := Slice.len items1
          let i15 ← each * count
          let i16 ← 1#usize + i15
          let i17 ← 3#usize * i16
          if i14 != i17
          then ok (core.result.Result.Err seed_engine.Abort.Malformed)
          else
            let i18 ← each * count
            let i19 ← 1#usize + i18
            let (out, fault) ←
              party.Party.names_loop { start := 0#usize, «end» := i19 }
                self.signer self.salt self.drawn self.work self.stock
                self.lists self.used self.named self.admitted b batches items1
                (alloc.vec.Vec.new view.Name) none
            match fault with
            | none => ok (core.result.Result.Ok out)
            | some why => ok (core.result.Result.Err why)

/-- [frazil::party::serves]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.serves
  (kit : Option stock.Mark) (three : Bool) (loose : Bool) : Result Bool := do
  match kit with
  | none => ok (¬ three)
  | some mark =>
    let b ← stock.Mark.Insts.CoreCmpPartialEqMark.eq mark stock.Mark.Free
    if b
    then ok true
    else ok loose

/-- [frazil::party::offered]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.offered
  (s : list.Signer) (stock1 : stock.Stock) («name» : view.Name) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let o ← stock.Stock.attempt stock1 «name»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let (x, _) := p
    let b ← stock.Mark.Insts.CoreCmpPartialEqMark.eq x.mark stock.Mark.Free
    if b
    then ok (some x.d)
    else
      let i ← rule.FREE
      let b1 ← list.Signer.holds s i
      if b1
      then ok none
      else
        let b2 ←
          core.cmp.PartialEq.ne.trait_default
            stock.Mark.Insts.CoreCmpPartialEqMark x.mark stock.Mark.Sent
        if b2
        then ok (some x.d)
        else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.U8 64#usize) residual

/-- [frazil::party::distinct]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.distinct_loop.body
  (positions : Slice (view.Name × view.Name)) (i : Std.Usize) (loose : Bool)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (n, _) ← Slice.index_usize positions k
    let (n1, _) ← Slice.index_usize positions i
    let attempt ←
      core.cmp.PartialEq.ne.trait_default view.Name.Insts.CoreCmpPartialEqName
        n n1
    let (_, n2) ← Slice.index_usize positions k
    let (_, n3) ← Slice.index_usize positions i
    let kit ←
      core.cmp.PartialEq.ne.trait_default view.Name.Insts.CoreCmpPartialEqName
        n2 n3
    ok (cont (iter1, out && (attempt && (loose || kit))))

/-- [frazil::party::distinct]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.distinct_loop
  (iter : core.ops.range.Range Std.Usize)
  (positions : Slice (view.Name × view.Name)) (i : Std.Usize) (loose : Bool)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => party.distinct_loop.body positions i loose iter1
      out1)
    (iter, out)

/-- [frazil::party::distinct]:
    Source: 'frazil/src/party.rs' -/
@[reducible]
def _root_.frazil.party.distinct
  (positions : Slice (view.Name × view.Name)) (i : Std.Usize) (loose : Bool) :
  Result Bool
  := do
  party.distinct_loop { start := 0#usize, «end» := i } positions i loose true

/-- [frazil::party::free]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.free_loop.body
  (s : list.Signer) (stock1 : stock.Stock)
  (positions : Slice (view.Name × view.Name)) (three : Bool) (loose : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) (out : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × view.Name)) × Bool) (Bool × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × view.Name))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, digests))
  | some i =>
    let (n, _) ← Slice.index_usize positions i
    let o1 ← party.offered s stock1 n
    let (digests1, out1) ←
      match o1 with
      | none => ok (digests, false)
      | some d =>
        do
        let (_, n1) ← Slice.index_usize positions i
        let digests2 ← alloc.vec.Vec.push digests (d, n1)
        ok (digests2, out)
    let (_, n1) ← Slice.index_usize positions i
    let o2 ← stock.Stock.kit_mark stock1 n1
    let b ← party.serves o2 three loose
    let i1 ← rule.DISTINCT
    let b1 ← list.Signer.holds s i1
    let b2 ← party.distinct positions i loose
    ok (cont (iter1, digests1, (out1 && b) && ((¬ b1) || b2)))

/-- [frazil::party::free]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.free_loop
  (iter : core.ops.range.Range Std.Usize) (s : list.Signer)
  (stock1 : stock.Stock) (positions : Slice (view.Name × view.Name))
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name))
  (three : Bool) (loose : Bool) (out : Bool) :
  Result (Bool × (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)))
  := do
  loop
    (fun (iter1, digests1, out1) => party.free_loop.body s stock1 positions
      three loose iter1 digests1 out1)
    (iter, digests, out)

/-- [frazil::party::free]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.free
  (s : list.Signer) (stock1 : stock.Stock)
  (positions : Slice (view.Name × view.Name))
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) :
  Result (Bool × (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)))
  := do
  let three ← party.three s
  let loose : Bool ←
    if three
    then do
         let i ← rule.KIT_MARK
         let b ← list.Signer.holds s i
         ok (¬ b)
    else ok true
  let i := Slice.len positions
  party.free_loop { start := 0#usize, «end» := i } s stock1 positions digests
    three loose true

/-- [frazil::party::pairs]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.pairs_loop.body
  (names : Slice view.Name) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (view.Name × view.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (view.Name × view.Name))) (alloc.vec.Vec (view.Name × view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← each * i
    let i2 ← 1#usize + i1
    let n ← Slice.index_usize names i2
    let i3 ← i + 1#usize
    let i4 ← each * i3
    let n1 ← Slice.index_usize names i4
    let out1 ← alloc.vec.Vec.push out (n, n1)
    ok (cont (iter1, out1))

/-- [frazil::party::pairs]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (names : Slice view.Name)
  (each : Std.Usize) (out : alloc.vec.Vec (view.Name × view.Name)) :
  Result (alloc.vec.Vec (view.Name × view.Name))
  := do
  loop
    (fun (iter1, out1) => party.pairs_loop.body names each iter1 out1)
    (iter, out)

/-- [frazil::party::pairs]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.pairs
  (names : Slice view.Name) (each : Std.Usize) :
  Result (alloc.vec.Vec (view.Name × view.Name))
  := do
  let i := Slice.len names
  let i1 ← i - 1#usize
  let i2 ← i1 / each
  party.pairs_loop { start := 0#usize, «end» := i2 } names each
    (alloc.vec.Vec.new (view.Name × view.Name))

/-- [frazil::party::{frazil::party::Party}::start]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.start
  (self : party.Party) (p : (party.Approval × Bool)) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) (index : Bool) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party ×
    (alloc.vec.Vec Std.U8))
  := do
  let (approval, waits) := p
  let i := Slice.len b
  if i < 4#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let i1 ← Slice.index_usize b 0#usize
    let i2 ← Slice.index_usize b 1#usize
    let i3 ← Slice.index_usize b 2#usize
    let i4 ← Slice.index_usize b 3#usize
    let signers ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i2, i3, i4 ]))
    let b1 ← party.Party.approved self approval signers
    if b1
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := 4#usize }
      let r ← party.Party.names self s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref val
        let b2 ← sealed.serve self.stock s1 signers
        if b2
        then
          let b3 ← party.three self.signer
          let i5 ← lift (UScalar.cast_fromBool .Usize b3)
          let each ← 1#usize + i5
          let coin ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              view.Name) val 0#usize
          let s2 := alloc.vec.Vec.deref val
          let positions ← party.pairs s2 each
          let s3 ← lift (Array.to_slice coin.batch)
          let o ← stock.Stock.batch self.stock s3
          match o with
          | none =>
            ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
          | some «from» =>
            let v := self.stock
            let h ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                stock.Held) v «from»
            let i6 := alloc.vec.Vec.len h.coins
            let unspent : Bool ←
              if coin.index < i6
              then
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Bool) h.coins coin.index
              else ok false
            if unspent
            then
              let s4 := alloc.vec.Vec.deref positions
              let (b4, digests) ←
                party.free self.signer self.stock s4 (alloc.vec.Vec.new ((Array
                  Std.U8 64#usize) × view.Name))
              if b4
              then
                let s5 ← stock.Stock.spend self.stock «from» 2#u8 coin.index
                let s6 := alloc.vec.Vec.deref positions
                let self1 ← party.Party.list_items { self with stock := s5 } s6
                let v1 := self1.stock
                let h1 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    stock.Held) v1 «from»
                let s7 := alloc.vec.Vec.deref digests
                let (l, out1) ←
                  list.List.start self1.signer (signers, approval.mu, waits)
                    (coin, h1.rid) positions s7 out index
                let v2 ← alloc.vec.Vec.push self1.lists l
                let s8 ← stock.Stock.sweep self1.stock
                ok (core.result.Result.Ok (),
                  { self1 with stock := s8, lists := v2 }, out1)
              else
                ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
            else ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
        else ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self, out)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self, out)

/-- [frazil::party::{frazil::party::Party}::close_named]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.close_named
  (self : party.Party) (b : Slice Std.U8) : Result party.Party := do
  let i := Slice.len b
  let «at» ←
    if i > 4#usize
    then
      do
      let i1 ← Slice.index_usize b 4#usize
      let i2 ← lift (UScalar.cast .Usize i1)
      let i3 ← 8#usize * i2
      6#usize + i3
    else ok (Slice.len b)
  let i1 ← «at» + 3#usize
  let i2 := Slice.len b
  if i1 <= i2
  then
    let i3 ← Slice.index_usize b «at»
    let i4 ← Slice.index_usize b 4#usize
    if i3 < i4
    then
      let short := Array.repeat 10#usize 0#u8
      let i5 ← Slice.index_usize b «at»
      let i6 ← lift (UScalar.cast .Usize i5)
      let i7 ← 8#usize * i6
      let «from» ← 5#usize + i7
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) short
          { «end» := 8#usize }
      let i8 ← «from» + 8#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := «from», «end» := i8 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let short1 := index_mut_back s2
      let (s3, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) short1
          { start := 8#usize }
      let i9 ← «at» + 1#usize
      let i10 ← «at» + 3#usize
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := i9, «end» := i10 }
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let short2 := index_mut_back1 s5
      let s6 ← lift (Array.to_slice short2)
      let o ← party.Party.list self s6
      match o with
      | none => ok self
      | some «open» => party.Party.close self «open» profile.MOST_POSITIONS
    else ok self
  else ok self

/-- [frazil::party::levers::{frazil::party::Party}::index_list]:
    Source: 'frazil/src/party/levers.rs' -/
def _root_.frazil.party.levers.Party.index_list
  (self : party.Party) (p : ((Option party.Approval) × Bool))
  (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (word, waits) := p
  let (self1, out, started) ←
    match word with
    | none =>
      ok (self, alloc.vec.Vec.new Std.U8, core.result.Result.Err
        seed_engine.Abort.Order)
    | some approval =>
      do
      let (started1, self2, out1) ←
        party.Party.start self (approval, waits) b (alloc.vec.Vec.new Std.U8)
          true
      ok (self2, out1, started1)
  let b1 ← core.result.Result.is_err started
  let self2 ← if b1
              then party.Party.close_named self1 b
              else ok self1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch started
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r, self2)

/-- [frazil::party::levers::{frazil::party::Party}::answer]:
    Source: 'frazil/src/party/levers.rs' -/
def _root_.frazil.party.levers.Party.answer
  (self : party.Party) (word : ((Option party.Approval) × Bool))
  (entry : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let b ← levers.Profile.pulls self.signer.share.group.profile levers.INDEX
  if b
  then
    let i ← Slice.index_usize entry 0#usize
    if i = view.INDEX_LIST
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
          { start := 1#usize }
      let (r, self1) ← party.levers.Party.index_list self word s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref val
        ct.open_slice core.marker.CopyU8 s1
        ok (core.result.Result.Ok val, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r1, self1)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
          { start := 1#usize }
      let (r, self1) ← party.levers.Party.rest self s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref val
        ct.open_slice core.marker.CopyU8 s1
        ok (core.result.Result.Ok val, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r1, self1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)

/-- [frazil::party::STACK]
    Source: 'frazil/src/party.rs' -/
@[global_simps, irreducible]
def _root_.frazil.party.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [frazil::party::{frazil::party::Approval}::new]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Approval.new
  (group : key.Group) (signers : Std.U32) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (Option party.Approval)
  := do
  let o ← mldsa.hash.mu group.tr ctx message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (some { key := (group.kid, group.tr), signers, mu := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      party.Approval residual

/-- [frazil::party::{frazil::party::Announcement}::new]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Announcement.new
  (group : key.Group) (signers : Std.U32) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (Option party.Announcement)
  := do
  let o ← party.Approval.new group signers ctx message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => ok (some val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      party.Announcement residual

/-- [frazil::party::settles]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.settles
  (entries : Slice Std.U8) («at» : Std.Usize) : Result Bool := do
  let b ← party.levers.answers entries «at»
  if b
  then ok false
  else
    let i := Slice.len entries
    if «at» < i
    then let i1 ← Slice.index_usize entries «at»
         ok (i1 >= view.SHOW)
    else ok false

/-- [frazil::party::names]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.names_loop.body
  (v : alloc.vec.Vec (view.Name × view.Name)) (three : Bool)
  (first : Slice Std.U8) (kind : Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        view.Name)) v k
    let b ← party.hits n first kind «at» (kind = 0#u8)
    let b1 : Bool ←
      if three
      then
        do
        let (_, n1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name
            × view.Name)) v k
        party.hits n1 first kind «at» (kind = 1#u8)
      else ok false
    ok (cont (iter1, (out || b) || b1))

/-- [frazil::party::names]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.names_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (view.Name × view.Name)) (three : Bool)
  (first : Slice Std.U8) (kind : Std.U8) («at» : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => party.names_loop.body v three first kind «at» iter1
      out1)
    (iter, out)

/-- [frazil::party::names]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.names
  (list1 : list.List) (three : Bool) (first : Slice Std.U8) (kind : Std.U8)
  («at» : Std.Usize) :
  Result Bool
  := do
  let out ← party.hits list1.coin first kind «at» (kind = 2#u8)
  let i := alloc.vec.Vec.len list1.positions
  party.names_loop { start := 0#usize, «end» := i } list1.positions three first
    kind «at» out

/-- [frazil::party::take_one]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.take_one_loop.body
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values i
    let i2 ← lift (UScalar.cast .U16 i1)
    let v1 ← alloc.vec.Vec.push v i2
    ok (cont (iter1, v1))

/-- [frazil::party::take_one]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.take_one_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, v1) => party.take_one_loop.body values iter1 v1)
    (iter, v)

/-- [frazil::party::take_one]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.take_one
  (place : Option stock.Ready) («name» : view.Name) (bytes : Slice Std.U8) :
  Result (Bool × (Option stock.Ready))
  := do
  match place with
  | none => ok (true, none)
  | some ready =>
    let b ←
      core.cmp.PartialEq.ne.trait_default stock.Mark.Insts.CoreCmpPartialEqMark
        ready.mark stock.Mark.Sent
    if b
    then ok (true, place)
    else
      let i ← Array.index_usize profile.PLACES 1#usize
      let r ← seed_engine.wire.take_values bytes i 14#usize
      match r with
      | core.result.Result.Ok values =>
        let i1 := alloc.vec.Vec.len values
        let v ←
          party.take_one_loop { start := 0#usize, «end» := i1 } ready.w values
        let a ← view.attempt «name» bytes
        ok (true, some { ready with w := v, d := a, mark := stock.Mark.Free })
      | core.result.Result.Err _ => ok (false, place)

/-- [frazil::party::take_all]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.take_all_loop.body
  (a : Array Std.U8 64#usize) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option stock.Ready)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option stock.Ready)) × Bool) ((alloc.vec.Vec (Option stock.Ready)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, good))
  | some a1 =>
    if good
    then
      let (o1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          stock.Ready)) v a1
      let i ← view.COMMITMENT * a1
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
          { start := i }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
          { «end» := view.COMMITMENT }
      let (good1, o2) ← party.take_one o1 { batch := a, index := a1 } s1
      let v1 := index_mut_back o2
      ok (cont (iter1, v1, good1))
    else ok (cont (iter1, v, false))

/-- [frazil::party::take_all]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.take_all_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Option stock.Ready)) (bytes : Slice Std.U8) (good : Bool)
  :
  Result ((alloc.vec.Vec (Option stock.Ready)) × Bool)
  := do
  loop
    (fun (iter1, v1, good1) => party.take_all_loop.body a bytes iter1 v1 good1)
    (iter, v, good)

/-- [frazil::party::take_all]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.take_all
  (held : stock.Held) (bytes : Slice Std.U8) : Result (Bool × stock.Held) := do
  let i := alloc.vec.Vec.len held.attempts
  let (v, good) ←
    party.take_all_loop { start := 0#usize, «end» := i } held.digest
      held.attempts bytes true
  ok (good, { held with attempts := v })

/-- [frazil::party::moved]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.moved (kit : items.Kit) : Result (items.Kit × items.Kit) := do
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) kit.bits
  ok ({ kit with bits := v }, { kit with bits := v1 })

/-- [frazil::party::waiting]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.waiting
  (made : items.Made) (a : Std.Usize) (three : Bool)
  (keys : Slice (Array (Array Std.U8 64#usize) 2#usize)) :
  Result (stock.Ready × items.Made)
  := do
  let («from», index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      items.Attempt) made.attempts a
  let (packed, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
      «from».packed
  let (u, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) «from».u
  let (gamma, v2) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) «from».gamma
  let (labels, v3) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32)
      «from».labels
  let (v4, kit, keys1) ←
    if three
    then
      let a1 := Array.repeat 64#usize 0#u8
      let a2 := Array.repeat 2#usize a1
      ok (made.kits, none, a2)
    else
      do
      let (k, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          items.Kit) made.kits a
      let (k1, k2) ← party.moved k
      let a1 ← Slice.index_usize keys a
      let v5 := index_mut_back1 k2
      ok (v5, some k1, a1)
  let a1 := Array.repeat 64#usize 0#u8
  let v5 := index_mut_back { packed := v, u := v1, gamma := v2, labels := v3 }
  ok
    ({
       data := { packed, u, gamma, labels },
       kit,
       keys := keys1,
       w := (alloc.vec.Vec.new Std.U16),
       d := a1,
       mark := stock.Mark.Sent
     }, { made with attempts := v5, kits := v4 })

/-- [frazil::party::stocked]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.stocked_loop0.body
  (three : Bool) (keys : Slice (Array (Array Std.U8 64#usize) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (made : items.Made)
  (attempts : alloc.vec.Vec (Option stock.Ready)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × items.Made ×
    (alloc.vec.Vec (Option stock.Ready))) (items.Made × (alloc.vec.Vec (Option
    stock.Ready))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (made, attempts))
  | some a =>
    let (r, made1) ← party.waiting made a three keys
    let attempts1 ← alloc.vec.Vec.push attempts (some r)
    ok (cont (iter1, made1, attempts1))

/-- [frazil::party::stocked]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.stocked_loop0
  (iter : core.ops.range.Range Std.Usize) (made : items.Made) (three : Bool)
  (keys : Slice (Array (Array Std.U8 64#usize) 2#usize))
  (attempts : alloc.vec.Vec (Option stock.Ready)) :
  Result (items.Made × (alloc.vec.Vec (Option stock.Ready)))
  := do
  loop
    (fun (iter1, made1, attempts1) => party.stocked_loop0.body three keys iter1
      made1 attempts1)
    (iter, made, attempts)

/-- [frazil::party::stocked]: loop body 1:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.stocked_loop1.body
  (iter : core.ops.range.Range Std.Usize) (made : items.Made)
  (kits : alloc.vec.Vec (Option (items.Kit × stock.Mark))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × items.Made ×
    (alloc.vec.Vec (Option (items.Kit × stock.Mark)))) (items.Made ×
    (alloc.vec.Vec (Option (items.Kit × stock.Mark)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (made, kits))
  | some y =>
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice items.Kit)
        made.kits y
    let (k1, k2) ← party.moved k
    let kits1 ← alloc.vec.Vec.push kits (some (k1, stock.Mark.Free))
    let v := index_mut_back k2
    ok (cont (iter1, { made with kits := v }, kits1))

/-- [frazil::party::stocked]: loop 1:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.stocked_loop1
  (iter : core.ops.range.Range Std.Usize) (made : items.Made)
  (kits : alloc.vec.Vec (Option (items.Kit × stock.Mark))) :
  Result (items.Made × (alloc.vec.Vec (Option (items.Kit × stock.Mark))))
  := do
  loop
    (fun (iter1, made1, kits1) => party.stocked_loop1.body iter1 made1 kits1)
    (iter, made, kits)

/-- [frazil::party::stocked]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.stocked
  (made : items.Made) (three : Bool)
  (keys : Slice (Array (Array Std.U8 64#usize) 2#usize)) :
  Result (stock.Held × items.Made)
  := do
  let attempts :=
    alloc.vec.Vec.with_capacity (Option stock.Ready) made.order.attempts
  let kits :=
    alloc.vec.Vec.with_capacity (Option (items.Kit × stock.Mark))
      made.order.kits
  let i := alloc.vec.Vec.len made.attempts
  let (made1, attempts1) ←
    party.stocked_loop0 { start := 0#usize, «end» := i } made three keys
      attempts
  let (made2, i1) ←
    if three
    then let i2 := alloc.vec.Vec.len made1.kits
         ok (made1, i2)
    else ok (made1, 0#usize)
  let (made3, kits1) ←
    party.stocked_loop1 { start := 0#usize, «end» := i1 } made2 kits
  let coins ← alloc.vec.from_elem core.clone.CloneBool true made.order.coins
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) made3.steps
  let steps ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  ok
    ({
       digest := made3.digest,
       rid := made3.rid,
       turn := made.order.turn,
       attempts := attempts1,
       kits := kits1,
       coins,
       steps,
       signers := 0#u32
     }, { made3 with steps := v1 })

/-- [frazil::party::garbled]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.garbled_loop.body
  (iter : core.ops.range.Range Std.Usize) (made : items.Made) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × items.Made)
    items.Made)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done made)
  | some y =>
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice items.Kit)
        made.kits y
    let v ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) k.bits
    let v1 := index_mut_back { k with bits := v }
    ok (cont (iter1, { made with kits := v1 }))

/-- [frazil::party::garbled]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.garbled_loop
  (iter : core.ops.range.Range Std.Usize) (made : items.Made) :
  Result items.Made
  := do
  loop
    (fun (iter1, made1) => party.garbled_loop.body iter1 made1)
    (iter, made)

/-- [frazil::party::garbled]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.garbled
  (s : list.Signer) (made : items.Made) (fresh : Array Std.U8 48#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U8 64#usize)
    2#usize))) × items.Made × (alloc.vec.Vec Std.U8))
  := do
  let k ← list.Signer.seeds s
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) s.layer
  let s1 := alloc.vec.Vec.deref v
  let (i, _) := s.without
  let (keys, out1) ← garble.send s.share k s1 made fresh i out
  let i1 ← rule.COMMIT_ONCE
  let b ← list.Signer.holds s i1
  let (made1, i2) ←
    if b
    then let i3 := alloc.vec.Vec.len made.kits
         ok (made, i3)
    else ok (made, 0#usize)
  let made2 ← party.garbled_loop { start := 0#usize, «end» := i2 } made1
  ok (keys, made2, out1)

/-- [frazil::party::{frazil::party::Party}::of]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.of
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (second : Option (seed_engine.keys.Keys × fixed.Moved)) :
  Result party.Party
  := do
  let s ← list.Signer.new share keys second
  let s1 ← stock.Stock.Insts.CoreDefaultDefault.default
  ok
    {
      signer := s,
      salt := none,
      drawn := (alloc.vec.Vec.new Std.U8),
      work := none,
      stock := s1,
      lists := (alloc.vec.Vec.new list.List),
      used := 0#u64,
      named := 0#u32,
      admitted := (alloc.vec.Vec.new Std.U32)
    }

/-- [frazil::party::{frazil::party::Party}::new]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.new
  (share : key.Share) (keys : seed_engine.keys.Keys) :
  Result (core.result.Result party.Party seed_engine.Abort)
  := do
  if share.group.profile.firm
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let b ← profile.Profile.valid share.group.profile
    if b
    then
      let b1 ← profile.Profile.fixed share.group.profile
      if b1
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let b2 ← key.Share.fits share keys
        if b2
        then
          let p ← party.Party.of share keys none
          ok (core.result.Result.Ok p)
        else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::party::{frazil::party::Party}::for_signers]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.for_signers
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (second : seed_engine.keys.Keys) (moved : fixed.Moved) :
  Result (core.result.Result party.Party seed_engine.Abort)
  := do
  let b ← profile.Profile.serves share.group.profile moved.names.signers
  if b
  then
    let b1 ← profile.Profile.valid share.group.profile
    if b1
    then
      let b2 ← key.Share.fits share keys
      if b2
      then
        let b3 ← fixed.Moved.fits moved share second
        if b3
        then
          let p ←
            party.Party.of
              {
                share
                  with
                  group :=
                    {
                      share.group
                        with
                        profile :=
                          {
                            share.group.profile
                              with
                              signers := moved.names.signers
                          }
                    }
              } keys (some (second, moved))
          ok (core.result.Result.Ok p)
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::party::{frazil::party::Party}::group]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.group (self : party.Party) : Result key.Group := do
  ok self.signer.share.group

/-- [frazil::party::{frazil::party::Party}::held]: loop body 1:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.held_loop0_loop0.body
  (v : alloc.vec.Vec stock.Held) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← stock.Stock.count v b
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize out i
    let i3 ← i2 + i1
    let a1 ← Array.update out i i3
    ok (cont (iter1, a1))

/-- [frazil::party::{frazil::party::Party}::held]: loop 1:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.held_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Held)
  (out : Array Std.Usize 4#usize) (b : Std.Usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.held_loop0_loop0.body v b iter1 out1)
    (iter, out)

/-- [frazil::party::{frazil::party::Party}::held]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.held_loop0.body
  (v : alloc.vec.Vec stock.Held) (iter : core.ops.range.Range Std.Usize)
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
      party.Party.held_loop0_loop0 { start := 0#usize, «end» := 3#usize } v out
        b
    ok (cont (iter1, out1))

/-- [frazil::party::{frazil::party::Party}::held]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.held_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Held)
  (out : Array Std.Usize 4#usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.held_loop0.body v iter1 out1)
    (iter, out)

/-- [frazil::party::{frazil::party::Party}::held]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.held
  (self : party.Party) : Result (Array Std.Usize 4#usize) := do
  let i := alloc.vec.Vec.len self.lists
  let v := self.stock
  let i1 := alloc.vec.Vec.len v
  party.Party.held_loop0 { start := 0#usize, «end» := i1 } v
    (Array.make 4#usize [ 0#usize, 0#usize, 0#usize, i ])

/-- [frazil::party::{frazil::party::Party}::used]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.impl.used (self : party.Party) : Result Std.U64 := do
  ok self.used

/-- [frazil::party::{frazil::party::Party}::spend]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.spend_loop.body
  (first : Slice Std.U8) (kind : Std.U8) («at» : Std.Usize) (three : Bool)
  (self : party.Party) (i : Std.Usize) :
  Result (ControlFlow (party.Party × Std.Usize) (list.Signer × (Option
    seed_engine.name.Salt) × (alloc.vec.Vec Std.U8) × (Option batch.Batch) ×
    stock.Stock × (alloc.vec.Vec list.List) × Std.U64 × Std.U32 ×
    (alloc.vec.Vec Std.U32)))
  := do
  let i1 := alloc.vec.Vec.len self.lists
  if i < i1
  then
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists i
    let b ← party.names l three first kind «at»
    if b
    then
      let self1 ← party.Party.close self i profile.MOST_POSITIONS
      ok (cont (self1, i))
    else let i2 ← i + 1#usize
         ok (cont (self, i2))
  else
    ok (done (self.signer, self.salt, self.drawn, self.work, self.stock,
      self.lists, self.used, self.named, self.admitted))

/-- [frazil::party::{frazil::party::Party}::spend]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.spend_loop
  (self : party.Party) (first : Slice Std.U8) (kind : Std.U8)
  («at» : Std.Usize) (three : Bool) (i : Std.Usize) :
  Result (list.Signer × (Option seed_engine.name.Salt) × (alloc.vec.Vec Std.U8)
    × (Option batch.Batch) × stock.Stock × (alloc.vec.Vec list.List) × Std.U64
    × Std.U32 × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (self1, i1) => party.Party.spend_loop.body first kind «at» three self1
      i1)
    (self, i)

/-- [frazil::party::{frazil::party::Party}::spend]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.spend
  (self : party.Party) (first : Slice Std.U8) (kind : Std.U8)
  («at» : Std.Usize) :
  Result party.Party
  := do
  let three ← party.three self.signer
  let (s, o, v, o1, s1, v1, i, i1, v2) ←
    party.Party.spend_loop self first kind «at» three 0#usize
  let o2 ← stock.Stock.batch s1 first
  let s2 ←
    match o2 with
    | none => ok s1
    | some b => stock.Stock.spend s1 b kind «at»
  let s3 ← stock.Stock.sweep s2
  ok
    {
      signer := s,
      salt := o,
      drawn := v,
      work := o1,
      stock := s3,
      lists := v1,
      used := i,
      named := i1,
      admitted := v2
    }

/-- [frazil::party::{frazil::party::Party}::entry]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.entry
  (self : party.Party) (b : Slice Std.U8) (count : Std.Usize) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × party.Party)
  := do
  let kind ← Slice.index_usize b 0#usize
  let rest ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
      { start := 1#usize }
  let key1 ← view.key_bytes self.signer.share.group.profile
  let len ←
    if kind = view.SHOW
    then 11#usize + key1
    else
      do
      let i ← lift (UScalar.cast_fromBool .Usize (kind = view.SPEND))
      10#usize + i
  if kind > view.SPEND
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let i := Slice.len rest
    if i < len
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else
      if count = party.MOST_ENTRIES
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
      else
        if kind = view.SPEND
        then
          let i1 ← Slice.index_usize rest 10#usize
          if i1 > 3#u8
          then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
          else
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rest
                { «end» := 8#usize }
            let i2 ← Slice.index_usize rest 10#usize
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) rest
                { start := 8#usize }
            let i3 ← party.index s1
            let self1 ← party.Party.spend self s i2 i3
            let i4 ← 1#usize + len
            ok (core.result.Result.Ok i4, self1)
        else
          let o ← party.Party.list self rest
          match o with
          | none => let i1 ← 1#usize + len
                    ok (core.result.Result.Ok i1, self)
          | some list1 =>
            if kind = view.SHOW
            then
              let i1 ← Slice.index_usize rest 10#usize
              let i2 ← lift (UScalar.cast .Usize i1)
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) rest
                  { start := 11#usize, «end» := len }
              let (r, self1) ← party.Party.show self list1 i2 s
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let i3 ← 1#usize + len
                ok (core.result.Result.Ok i3, self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Std.Usize (core.convert.FromSame seed_engine.Abort)
                    residual
                ok (r1, self1)
            else
              let self1 ← party.Party.close self list1 profile.MOST_POSITIONS
              let i1 ← 1#usize + len
              ok (core.result.Result.Ok i1, self1)

/-- [frazil::party::{frazil::party::Party}::settle]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.settle_loop.body
  (entries : Slice Std.U8) (self : party.Party) («at» : Std.Usize)
  (count : Std.Usize) (fault : Option seed_engine.Abort) (more : Bool) :
  Result (ControlFlow (party.Party × Std.Usize × Std.Usize × (Option
    seed_engine.Abort) × Bool) (party.Party × Std.Usize × (Option
    seed_engine.Abort)))
  := do
  if more
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entries
        { start := «at» }
    let (r, self1) ← party.Party.entry self s count
    let (at1, fault1) ←
      match r with
      | core.result.Result.Ok len => do
                                     let at2 ← «at» + len
                                     ok (at2, fault)
      | core.result.Result.Err why => ok («at», some why)
    let count1 ← count + 1#usize
    let b := core.option.Option.is_none fault1
    if b
    then
      let more1 ← party.settles entries at1
      ok (cont (self1, at1, count1, fault1, more1))
    else ok (cont (self1, at1, count1, fault1, false))
  else ok (done (self, «at», fault))

/-- [frazil::party::{frazil::party::Party}::settle]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.settle_loop
  (self : party.Party) (entries : Slice Std.U8) («at» : Std.Usize)
  (count : Std.Usize) (fault : Option seed_engine.Abort) (more : Bool) :
  Result (party.Party × Std.Usize × (Option seed_engine.Abort))
  := do
  loop
    (fun (self1, at1, count1, fault1, more1) => party.Party.settle_loop.body
      entries self1 at1 count1 fault1 more1)
    (self, «at», count, fault, more)

/-- [frazil::party::{frazil::party::Party}::settle]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.settle
  (self : party.Party) (entries : Slice Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × party.Party)
  := do
  let more ← party.settles entries 0#usize
  let (self1, «at», fault) ←
    party.Party.settle_loop self entries 0#usize 0#usize none more
  match fault with
  | none => ok (core.result.Result.Ok «at», self1)
  | some why => ok (core.result.Result.Err why, self1)

/-- [frazil::party::{frazil::party::Party}::next_salt]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.next_salt
  (self : party.Party) (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result seed_engine.name.Salt seed_engine.Abort) ×
    party.Party)
  := do
  match self.signer.sealed with
  | none =>
    let b ← seed_engine.sealed.Keys.sealed self.signer.keys
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let s ←
        seed_engine.name.Salt.draw self.signer.keys self.signer.share.group.kid
          fresh
      ok (core.result.Result.Ok s, self)
  | some own =>
    let (r, k) ←
      seed_engine.name.Salt.sealed self.signer.keys self.signer.share.group.kid
        own.digest fresh
    ok (r, { self with signer := { self.signer with keys := k } })

/-- [frazil::party::{frazil::party::Party}::salt]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.impl.salt
  (self : party.Party) (fresh : Array Std.U8 64#usize) (entries : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let b := core.option.Option.is_some self.work
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let (r, self1) ← party.Party.settle self entries
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len entries
      if val != i
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self1)
      else
        let (r1, self2) ← party.Party.next_salt self1 fresh
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a ← seed_engine.name.Salt.impl.bytes val1
          let s ← lift (Array.to_slice a)
          let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
          let b1 ←
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 out
              self2.drawn
          if b1
          then ok (core.result.Result.Err seed_engine.Abort.Used, self2)
          else
            let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 out
            ok (core.result.Result.Ok out,
              { self2 with salt := (some val1), drawn := v })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self1)

/-- [frazil::party::{frazil::party::Party}::asked]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.asked
  (self : party.Party) (body : Slice Std.U8) :
  Result (core.result.Result items.Order seed_engine.Abort)
  := do
  let r ← sealed.asked self.signer.share.group.profile body
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let (p1, bytes) := p
    let r1 ← items.Order.decode p1 bytes
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref self.admitted
      let i ← sealed.Profile.named p1
      let b ← core.slice.Slice.contains core.cmp.PartialEqU32 s i
      let admitted : Bool ←
        if b
        then ok true
        else
          do
          let i1 ← rule.ADMITTED
          let b1 ← list.Signer.holds self.signer i1
          ok (¬ b1)
      let i1 ← sealed.Profile.named p1
      if i1 = 0#u32
      then ok (core.result.Result.Ok val)
      else
        if admitted
        then ok (core.result.Result.Ok val)
        else ok (core.result.Result.Err seed_engine.Abort.Order)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        items.Order (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      items.Order (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil::party::{frazil::party::Party}::admits]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.admits
  (self : party.Party) (request : Slice Std.U8) :
  Result (core.result.Result (seed_engine.name.Request × items.Order)
    seed_engine.Abort)
  := do
  let b := core.option.Option.is_none self.work
  match self.salt with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some salt =>
    if b
    then
      let r ← seed_engine.name.Request.decode request
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← seed_engine.name.Request.admits val self.signer.keys salt
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s := alloc.vec.Vec.deref val.body
          let r2 ← party.Party.asked self s
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i ← profile.Profile.all self.signer.share.group.profile
            if (val.preparers = i) && (val.outsiders = 0#u32)
            then
              let v := self.stock
              let i1 := alloc.vec.Vec.len v
              if i1 >= party.MOST_HELD
              then ok (core.result.Result.Err seed_engine.Abort.Order)
              else ok (core.result.Result.Ok (val, val1))
            else ok (core.result.Result.Err seed_engine.Abort.Order)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (seed_engine.name.Request × items.Order) (core.convert.FromSame
              seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (seed_engine.name.Request × items.Order) (core.convert.FromSame
            seed_engine.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (seed_engine.name.Request × items.Order) (core.convert.FromSame
          seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::party::{frazil::party::Party}::join]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.join
  (self : party.Party) (request : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let r ← party.Party.admits self request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (request1, order) := val
    let (o, o1) := core.option.Option.take self.salt
    match o with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with salt := o1 })
    | some salt =>
      let (o2, held) ←
        match self.signer.second with
        | none => ok (none, alloc.vec.Vec.new Std.U8)
        | some p =>
          do
          let (_, moved) := p
          let held1 ← fixed.Names.encode moved.names
          ok (self.signer.second, held1)
      let s := alloc.vec.Vec.deref held
      let r1 ←
        batch.Batch.start self.signer.share self.signer.keys salt (request1, s)
          order self.signer.without
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (batch1, out) := val1
        let s1 := alloc.vec.Vec.deref request1.body
        let r2 ← sealed.asked self.signer.share.group.profile s1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue p =>
          let (p1, _) := p
          let i ← sealed.Profile.named p1
          let i1 ← lift (UScalar.cast .U64 order.attempts)
          let i2 ← self.used + i1
          ok (core.result.Result.Ok out,
            {
              self
                with
                signer := { self.signer with second := o2 },
                salt := o1,
                work := (some batch1),
                used := i2,
                named := i
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r3,
            { self with signer := { self.signer with second := o2 }, salt := o1
            })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2,
          { self with signer := { self.signer with second := o2 }, salt := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [frazil::party::{frazil::party::Party}::waits_for_verdict]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.waits_for_verdict (self : party.Party) : Result Bool := do
  match self.work with
  | none => ok false
  | some batch1 => batch.Batch.waits_for_verdict batch1

/-- [frazil::party::{frazil::party::Party}::step]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.step
  (self : party.Party) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some batch1 =>
    let k ← list.Signer.seeds self.signer
    let (out, batch2) ←
      batch.Batch.step batch1 self.signer.share (self.signer.keys, k) reply
    let b ← core.result.Result.is_err out
    if b
    then ok (out, { self with work := none })
    else ok (out, { self with work := (some batch2) })

/-- [frazil::party::{frazil::party::Party}::bind]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.bind (self : party.Party) : Result party.Party := do
  let v := self.stock
  let i := alloc.vec.Vec.len v
  let last ← i - 1#usize
  let i1 ← rule.NAMED
  let b ← list.Signer.holds self.signer i1
  let named ← if b
              then ok self.named
              else ok 0#u32
  let (h, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice stock.Held)
      v last
  if named != 0#u32
  then
    let i2 ← named >>> self.signer.share.me
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 0#u32
    then
      let v1 := index_mut_back { h with signers := named }
      let s ← stock.Stock.spend v1 last 3#u8 0#usize
      ok { self with stock := s }
    else
      let v1 := index_mut_back { h with signers := named }
      ok { self with stock := v1 }
  else
    let v1 := index_mut_back { h with signers := named }
    ok { self with stock := v1 }

/-- [frazil::party::{frazil::party::Party}::commit]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.commit
  (self : party.Party) (made : items.Made) (fresh : Array Std.U8 48#usize) :
  Result ((alloc.vec.Vec Std.U8) × party.Party)
  := do
  let three ← party.three self.signer
  let (o, made1) ←
    match self.signer.sealed with
    | none => ok (none, made)
    | some own =>
      do
      let i ← rule.SEEDS
      let b ← list.Signer.holds self.signer i
      let m ← if b
              then sealed.seeds self.signer.share own made
              else ok made
      ok (self.signer.sealed, m)
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
      self.signer.layer
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref made1.nonces
  let out ←
    commit.send self.signer.share s (made1.digest, s1) fresh (alloc.vec.Vec.new
      Std.U8)
  let (made2, out1, keys) ←
    if three
    then
      do
      let keys1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))))
          (alloc.vec.Vec.new (Array (Array Std.U8 64#usize) 2#usize))
      ok (made1, out, keys1)
    else
      do
      let (keys1, made3, out2) ←
        party.garbled { self.signer with sealed := o } made1 fresh out
      ok (made3, out2, keys1)
  let b ←
    profile.Profile.signs self.signer.share.group.profile self.signer.share.me
  let self1 ←
    if b
    then
      do
      let v1 := self.stock
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          2#usize (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)))) keys
      let s2 := alloc.vec.Vec.deref v2
      let (h, _) ← party.stocked made2 three s2
      let v3 ← alloc.vec.Vec.push v1 h
      party.Party.bind
        { self with signer := { self.signer with sealed := o }, stock := v3 }
    else ok { self with signer := { self.signer with sealed := o } }
  let s2 := alloc.vec.Vec.deref out1
  ct.open_slice core.marker.CopyU8 s2
  ok (out1, self1)

/-- [frazil::party::{frazil::party::Party}::verdict]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.verdict
  (self : party.Party) (fresh : Array Std.U8 48#usize) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with work := o1 })
  | some batch1 =>
    let r ← batch.Batch.finish batch1 self.signer.share reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) val.digest
          { «end» := 8#usize }
      let o2 ← stock.Stock.batch self.stock s
      let b := core.option.Option.is_some o2
      if b
      then
        ok (core.result.Result.Err seed_engine.Abort.Used,
          { self with work := o1 })
      else
        let (v, self1) ← party.Party.commit { self with work := o1 } val fresh
        ok (core.result.Result.Ok v, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, { self with work := o1 })

/-- [frazil::party::{frazil::party::Party}::admit]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.admit
  (self : party.Party) (sets : Slice Std.U32) : Result party.Party := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 sets
  ok { self with admitted := v }

/-- [frazil::party::{frazil::party::Party}::take]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.take
  (self : party.Party) (message : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party)
  := do
  let i := Slice.len message
  if i < 8#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
        { «end» := 8#usize }
    let o ← stock.Stock.batch self.stock s
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used, self)
    | some b =>
      let i1 := Slice.len message
      let v := self.stock
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
          v b
      let i2 := alloc.vec.Vec.len h.attempts
      let i3 ← view.COMMITMENT * i2
      let i4 ← 8#usize + i3
      if i1 != i4
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
      else
        let (h1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            stock.Held) v b
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
            { start := 8#usize }
        let (b1, h2) ← party.take_all h1 s1
        if b1
        then
          let v1 := index_mut_back h2
          ok (core.result.Result.Ok (), { self with stock := v1 })
        else
          let v1 := index_mut_back h2
          ok (core.result.Result.Err seed_engine.Abort.Malformed,
            { self with stock := v1 })

/-- [frazil::party::{frazil::party::Party}::abandon]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.abandon (self : party.Party) : Result party.Party := do
  ok { self with work := none }

/-- [frazil::party::{frazil::party::Party}::withdraw]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.withdraw_loop.body
  (self : party.Party) :
  Result (ControlFlow party.Party (list.Signer × (Option seed_engine.name.Salt)
    × (alloc.vec.Vec Std.U8) × (Option batch.Batch) × stock.Stock ×
    (alloc.vec.Vec list.List) × Std.U64 × Std.U32 × (alloc.vec.Vec Std.U32)))
  := do
  let b ← alloc.vec.Vec.is_empty Global self.lists
  if b
  then
    ok (done (self.signer, self.salt, self.drawn, self.work, self.stock,
      self.lists, self.used, self.named, self.admitted))
  else
    let self1 ← party.Party.close self 0#usize profile.MOST_POSITIONS
    ok (cont self1)

/-- [frazil::party::{frazil::party::Party}::withdraw]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.withdraw_loop
  (self : party.Party) :
  Result (list.Signer × (Option seed_engine.name.Salt) × (alloc.vec.Vec Std.U8)
    × (Option batch.Batch) × stock.Stock × (alloc.vec.Vec list.List) × Std.U64
    × Std.U32 × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun self1 => party.Party.withdraw_loop.body self1)
    self

/-- [frazil::party::{frazil::party::Party}::withdraw]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.withdraw (self : party.Party) : Result party.Party := do
  let (s, o, v, o1, s1, v1, i, i1, v2) ← party.Party.withdraw_loop self
  ok
    {
      signer := s,
      salt := o,
      drawn := v,
      work := o1,
      stock := s1,
      lists := v1,
      used := i,
      named := i1,
      admitted := v2
    }

/-- [frazil::party::{frazil::party::Party}::discard]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.discard (self : party.Party) : Result party.Party := do
  let s ← stock.Stock.Insts.CoreDefaultDefault.default
  let v ← alloc.vec.Vec.clear Global self.lists
  ok { self with work := none, stock := s, lists := v }

/-- [frazil::party::{frazil::party::Party}::waiting]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.waiting_loop.body
  (v : alloc.vec.Vec list.List) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec list.Waiting) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.Waiting)) (alloc.vec.Vec list.Waiting))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v i
    let o1 ← list.List.waiting l
    match o1 with
    | none => ok (cont (iter1, out))
    | some list1 =>
      let out1 ← alloc.vec.Vec.push out list1
      ok (cont (iter1, out1))

/-- [frazil::party::{frazil::party::Party}::waiting]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.waiting_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (out : alloc.vec.Vec list.Waiting) :
  Result (alloc.vec.Vec list.Waiting)
  := do
  loop
    (fun (iter1, out1) => party.Party.waiting_loop.body v iter1 out1)
    (iter, out)

/-- [frazil::party::{frazil::party::Party}::waiting]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.waiting
  (self : party.Party) : Result (alloc.vec.Vec list.Waiting) := do
  let i := alloc.vec.Vec.len self.lists
  party.Party.waiting_loop { start := 0#usize, «end» := i } self.lists
    (alloc.vec.Vec.new list.Waiting)

/-- [frazil::party::{frazil::party::Party}::approve]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.approve_loop.body
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a4 : Array Std.U8 64#usize) (i : Std.Usize)
  (a5 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (a6 : Array Std.U8 64#usize) (k : seed_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (o : Option (seed_engine.keys.Keys × fixed.Moved)) (p1 : (Std.U64 × Std.U64))
  (o1 : Option sealed.Own) (i1 : Std.U32) (a7 : Array Std.U8 64#usize)
  (list1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v4 : alloc.vec.Vec list.List) (taken : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.List) × Bool) ((alloc.vec.Vec list.List) × Bool))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (v4, taken))
  | some i2 =>
    if taken
    then ok (cont (iter1, v4, true))
    else
      let (l, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          list.List) v4 i2
      let (taken1, l1) ←
        list.List.approve l
          {
            share :=
              {
                group :=
                  {
                    profile := p,
                    holders := a,
                    setup := a1,
                    kid := a2,
                    pk := v,
                    t := a3,
                    a := m,
                    tr := a4
                  },
                me := i,
                own := a5,
                lanes := v1,
                ring := v2,
                gamma := v3,
                keys := a6
              },
            keys := k,
            layer := z,
            table := ot,
            turns := z1,
            second := o,
            without := p1,
            sealed := o1
          } list1 i1 a7
      let v5 := index_mut_back l1
      ok (cont (iter1, v5, taken1))

/-- [frazil::party::{frazil::party::Party}::approve]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.approve_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a3 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a4 : Array Std.U8 64#usize) (i : Std.Usize) (a5 : Array Std.U8 32#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (a6 : Array Std.U8 64#usize) (k : seed_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (o : Option (seed_engine.keys.Keys × fixed.Moved)) (p1 : (Std.U64 × Std.U64))
  (o1 : Option sealed.Own) (v4 : alloc.vec.Vec list.List) (i1 : Std.U32)
  (a7 : Array Std.U8 64#usize) (list1 : Array Std.U8 64#usize) (taken : Bool) :
  Result ((alloc.vec.Vec list.List) × Bool)
  := do
  loop
    (fun (iter1, v5, taken1) => party.Party.approve_loop.body p a a1 a2 v a3 m
      a4 i a5 v1 v2 v3 a6 k z ot z1 o p1 o1 i1 a7 list1 iter1 v5 taken1)
    (iter, v4, taken)

/-- [frazil::party::{frazil::party::Party}::approve]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.approve
  (self : party.Party) (approval : party.Approval)
  (list1 : Array Std.U8 64#usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party)
  := do
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.ne (Array.Insts.CoreCmpPartialEqArray
      64#usize core.cmp.PartialEqU8) (Array.Insts.CoreCmpPartialEqArray
      64#usize core.cmp.PartialEqU8) approval.key (self.signer.share.group.kid,
      self.signer.share.group.tr)
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let i := alloc.vec.Vec.len self.lists
    let (v, taken) ←
      party.Party.approve_loop { start := 0#usize, «end» := i }
        self.signer.share.group.profile self.signer.share.group.holders
        self.signer.share.group.setup self.signer.share.group.kid
        self.signer.share.group.pk self.signer.share.group.t
        self.signer.share.group.a self.signer.share.group.tr
        self.signer.share.me self.signer.share.own self.signer.share.lanes
        self.signer.share.ring self.signer.share.gamma self.signer.share.keys
        self.signer.keys self.signer.layer self.signer.table self.signer.turns
        self.signer.second self.signer.without self.signer.sealed self.lists
        approval.signers approval.mu list1 false
    if taken
    then ok (core.result.Result.Ok (), { self with lists := v })
    else
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with lists := v })

/-- [frazil::party::{frazil::party::Party}::find]: loop body 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil.party.Party.find_loop.body
  (self : party.Party) (list1 : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.lists
  if «at» < i
  then
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists «at»
    let b ← list.List.named l list1
    if b
    then ok (done «at»)
    else let at1 ← «at» + 1#usize
         ok (cont at1)
  else ok (done «at»)

/-- [frazil::party::{frazil::party::Party}::find]: loop 0:
    Source: 'frazil/src/party.rs' -/
@[rust_loop]
def _root_.frazil.party.Party.find_loop
  (self : party.Party) (list1 : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => party.Party.find_loop.body self list1 at1)
    «at»

/-- [frazil::party::{frazil::party::Party}::find]:
    Source: 'frazil/src/party.rs' -/
@[reducible]
def _root_.frazil.party.Party.find
  (self : party.Party) (list1 : Array Std.U8 64#usize) : Result Std.Usize := do
  party.Party.find_loop self list1 0#usize

/-- [frazil::party::{frazil::party::Party}::decline]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.decline
  (self : party.Party) (list1 : Array Std.U8 64#usize) :
  Result (Bool × party.Party)
  := do
  let «at» ← party.Party.find self list1
  let i := alloc.vec.Vec.len self.lists
  if «at» = i
  then ok (false, self)
  else
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists «at»
    let in_time ← alloc.vec.Vec.is_empty Global l.accept
    let self1 ← party.Party.close self «at» profile.MOST_POSITIONS
    ok (in_time, self1)

/-- [frazil::party::{frazil::party::Party}::step_at]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.step_at
  (self : party.Party) («at» : Std.Usize) (waits : Bool) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party ×
    (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len b
  if i <= 10#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    if waits
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
    else
      let (l, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          list.List) self.lists «at»
      let i1 ← Slice.index_usize b 10#usize
      let i2 ← lift (UScalar.cast .Usize i1)
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := 11#usize }
      let (r, l1, s1, out1) ← list.List.step l self.signer self.stock i2 s out
      let v := index_mut_back l1
      ok (r, { self with stock := s1, lists := v }, out1)

/-- [frazil::party::{frazil::party::Party}::advance]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.advance
  (self : party.Party) (b : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party ×
    (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len b
  if i < 10#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let o ← party.Party.list self b
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
    | some «at» =>
      let i1 := Slice.len b
      let (self1, waits) ←
        if i1 > 10#usize
        then
          do
          let l ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              list.List) self.lists «at»
          let i2 ← Slice.index_usize b 10#usize
          let i3 ← lift (UScalar.cast .Usize i2)
          let waits1 ← list.List.holds_back l self.signer i3
          ok (self, waits1)
        else ok (self, false)
      if waits
      then
        let l ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
            self1.lists «at»
        let i2 ← Slice.index_usize b 10#usize
        let i3 ← lift (UScalar.cast .Usize i2)
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := 11#usize }
        let b1 ← list.List.fits l i3 s
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Order, self1, out)
        else
          let (result, self2, out1) ← party.Party.step_at self1 «at» true b out
          let b2 ← core.result.Result.is_err result
          if b2
          then
            let out2 ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) out1
            let self3 ← party.Party.close self2 «at» profile.MOST_POSITIONS
            ok (result, self3, out2)
          else ok (result, self2, out1)
      else
        let (result, self2, out1) ← party.Party.step_at self1 «at» false b out
        let b1 ← core.result.Result.is_err result
        if b1
        then
          let out2 ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) out1
          let self3 ← party.Party.close self2 «at» profile.MOST_POSITIONS
          ok (result, self3, out2)
        else ok (result, self2, out1)

/-- [frazil::party::{frazil::party::Party}::respond]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.respond
  (self : party.Party) (word : Option party.Approval) (waits : Bool)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (r, self1) ← party.Party.settle self message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← party.levers.answers message val
    if b
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
          { start := val }
      party.levers.Party.answer self1 (word, waits) s
    else
      let i := Slice.len message
      if val < i
      then
        let i1 ← Slice.index_usize message val
        if i1 = view.LIST
        then
          let (self2, out, started) ←
            match word with
            | none =>
              ok (self1, alloc.vec.Vec.new Std.U8, core.result.Result.Err
                seed_engine.Abort.Order)
            | some approval =>
              do
              let i2 ← val + 1#usize
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  message { start := i2 }
              let (started1, self3, out1) ←
                party.Party.start self1 (approval, waits) s (alloc.vec.Vec.new
                  Std.U8) false
              ok (self3, out1, started1)
          let b1 ← core.result.Result.is_err started
          let self3 ←
            if b1
            then
              do
              let i2 ← val + 1#usize
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                  message { start := i2 }
              party.Party.close_named self2 s
            else ok self2
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch started
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s := alloc.vec.Vec.deref out
            ct.open_slice core.marker.CopyU8 s
            ok (core.result.Result.Ok out, self3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r1, self3)
        else
          let i2 := Slice.len message
          if val < i2
          then
            let i3 ← val + 1#usize
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
                { start := i3 }
            let (r1, self2, out) ←
              party.Party.advance self1 s (alloc.vec.Vec.new Std.U8)
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s1 := alloc.vec.Vec.deref out
              ct.open_slice core.marker.CopyU8 s1
              ok (core.result.Result.Ok out, self2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r2, self2)
          else
            let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
            ct.open_slice core.marker.CopyU8 s
            ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
      else
        let i1 := Slice.len message
        if val < i1
        then
          let i2 ← val + 1#usize
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
              { start := i2 }
          let (r1, self2, out) ←
            party.Party.advance self1 s (alloc.vec.Vec.new Std.U8)
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s1 := alloc.vec.Vec.deref out
            ct.open_slice core.marker.CopyU8 s1
            ok (core.result.Result.Ok out, self2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r2, self2)
        else
          let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
          ct.open_slice core.marker.CopyU8 s
          ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8), self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self1)

/-- [frazil::party::{frazil::party::Party}::sign]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.sign
  (self : party.Party) (approval : Option party.Approval)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  party.Party.respond self approval false message

/-- [frazil::party::{frazil::party::Party}::announce]:
    Source: 'frazil/src/party.rs' -/
def _root_.frazil.party.Party.announce
  (self : party.Party) (announcement : party.Announcement)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (b, admitted) ←
    if self.signer.share.group.profile.late
    then ok (true, some announcement)
    else ok (false, none)
  party.Party.respond
    {
      self
        with
        signer :=
          {
            self.signer
              with
              share :=
                {
                  self.signer.share
                    with
                    group :=
                      {
                        self.signer.share.group
                          with
                          profile :=
                            { self.signer.share.group.profile with late := b }
                      }
                }
          }
    } admitted true message

end frazil
