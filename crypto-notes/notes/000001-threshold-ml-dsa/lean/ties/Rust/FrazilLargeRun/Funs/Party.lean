-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLargeRun.Types
import Rust.FrazilLargeRun.Funs.Batch
import Rust.FrazilLargeRun.Funs.CoreSrcTuple
import Rust.FrazilLargeRun.Funs.Lib
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::party::MOST_ENTRIES]
    Source: 'frazil-large/src/party.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.party.MOST_ENTRIES : Std.Usize := 1024#usize

/-- [frazil_large::party::STACK]
    Source: 'frazil-large/src/party.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.party.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [frazil_large::party::MOST_HELD]
    Source: 'frazil-large/src/party.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.party.MOST_HELD : Std.Usize := 64#usize

/-- [frazil_large::party::MOST_LOADS]
    Source: 'frazil-large/src/party.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.party.MOST_LOADS : Std.Usize := 8#usize

/-- [frazil_large::party::{frazil_large::party::Approval}::new]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Approval.new
  (group : key.Group) (signers : Slice Std.Usize) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (Option party.Approval)
  := do
  let o ← mldsa.hash.mu group.tr ctx message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let set ← profile.Profile.put_set group.profile signers
    let s := alloc.vec.Vec.deref set
    let o1 ← profile.Profile.signers group.profile s
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ←
        alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
          core.cmp.PartialEqUsize val1 signers
      if b
      then ok (some { key := (group.kid, group.tr), set, mu := val })
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        party.Approval residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      party.Approval residual

/-- [frazil_large::party::index]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.index (b : Slice Std.U8) : Result Std.Usize := do
  let i ← Slice.index_usize b 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize b 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← 256#usize * i3
  i1 + i4

/-- [frazil_large::party::serving]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.serving
  (s : list.Signer) (order : items.Order) (seat : items.Seat) :
  Result (core.result.Result (Option Std.Usize) seed_engine.Abort)
  := do
  let b ← items.Order.attempts order
  if b
  then
    let s1 ← lift (Array.to_slice seat.load)
    let o ← list.Signer.load s s1
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used)
    | some «at» =>
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Load)
          s.loads «at»
      if l.profile.terms.slots != seat.profile.terms.slots
      then
        let i ← rule.LOAD_SLOTS
        let b1 ← list.Signer.holds s i
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let v ← profile.Profile.members seat.profile
          let s2 := alloc.vec.Vec.deref v
          let b2 ← profile.Profile.holds l.profile s2
          if b2
          then ok (core.result.Result.Ok o)
          else ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let v ← profile.Profile.members seat.profile
        let s2 := alloc.vec.Vec.deref v
        let b1 ← profile.Profile.holds l.profile s2
        if b1
        then ok (core.result.Result.Ok o)
        else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Ok none)

/-- [frazil_large::party::ring]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.ring
  (s : list.Signer) (load : Option Std.Usize) :
  Result (large_engine.base.Planes large_engine.base.Small Std.U32)
  := do
  match load with
  | none => ok s.share.vectors.ring
  | some «at» =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Load)
        s.loads «at»
    ok l.ring

/-- [frazil_large::party::holds]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.holds
  {T : Type} (items1 : Slice (Option T)) (index : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len items1
  if index < i
  then let o ← Slice.index_usize items1 index
       ok (core.option.Option.is_some o)
  else ok false

/-- [frazil_large::party::commit_to]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.commit_to_loop.body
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

/-- [frazil_large::party::commit_to]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.commit_to_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, v1) => party.commit_to_loop.body values iter1 v1)
    (iter, v)

/-- [frazil_large::party::commit_to]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.commit_to
  (place : Option stock.Attempt) («name» : view.Name) (bytes : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Option stock.Attempt))
  := do
  match place with
  | none => ok (core.result.Result.Ok (), none)
  | some x =>
    let b ← alloc.vec.Vec.is_empty Global x.w
    if b
    then
      let i ← Array.index_usize profile.PLACES 1#usize
      let r ← seed_engine.wire.take_values bytes i 14#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 := alloc.vec.Vec.len val
        let v ← party.commit_to_loop { start := 0#usize, «end» := i1 } x.w val
        let a ← view.attempt «name» bytes
        ok (core.result.Result.Ok (), some { x with w := v, d := a })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, place)
    else ok (core.result.Result.Ok (), place)

/-- [frazil_large::party::named]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.named («name» : view.Name) (first : Slice Std.U8) : Result Bool := do
  let v ← view.Name.bytes «name» 8#usize
  let i := Slice.len first
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := i }
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s first

/-- [frazil_large::party::names]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.names_loop.body
  (v : alloc.vec.Vec list.Position) (first : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← k / 2#usize
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
        v i
    let i1 ← k % 2#usize
    let n ← Array.index_usize p.names i1
    let b ← party.named n first
    ok (cont (iter1, out || b))

/-- [frazil_large::party::names]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.names_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.Position)
  (first : Slice Std.U8) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => party.names_loop.body v first iter1 out1)
    (iter, out)

/-- [frazil_large::party::names]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.names (list1 : list.List) (first : Slice Std.U8) : Result Bool := do
  let out ← party.named list1.name first
  let i := alloc.vec.Vec.len list1.positions
  let i1 ← 2#usize * i
  party.names_loop { start := 0#usize, «end» := i1 } list1.positions first out

/-- [frazil_large::party::erase]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.erase_loop.body
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option stock.Attempt))
  (v1 : alloc.vec.Vec (Option (zeroize.Zeroizing seed_engine.k.K)))
  (v2 : alloc.vec.Vec (Option stock.Kit)) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option stock.Attempt)) × (alloc.vec.Vec (Option (zeroize.Zeroizing
    seed_engine.k.K))) × (alloc.vec.Vec (Option stock.Kit)) × Bool)
    ((alloc.vec.Vec (Option stock.Attempt)) × (alloc.vec.Vec (Option
    (zeroize.Zeroizing seed_engine.k.K))) × (alloc.vec.Vec (Option
    stock.Kit))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2))
  | some k =>
    if k = «at»
    then
      let b ← alloc.vec.Vec.is_empty Global v2
      if b
      then
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option stock.Attempt)) v k
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option (zeroize.Zeroizing seed_engine.k.K))) v1 k
        let v3 := index_mut_back1 none
        let v4 := index_mut_back none
        ok (cont (iter1, v4, v3, v2, all))
      else
        if k = «at»
        then
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option stock.Kit)) v2 k
          let v3 := index_mut_back none
          ok (cont (iter1, v, v1, v3, all))
        else
          if all
          then
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option stock.Kit)) v2 k
            let v3 := index_mut_back none
            ok (cont (iter1, v, v1, v3, true))
          else ok (cont (iter1, v, v1, v2, false))
    else
      if all
      then
        let b ← alloc.vec.Vec.is_empty Global v2
        if b
        then
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option stock.Attempt)) v k
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option (zeroize.Zeroizing seed_engine.k.K))) v1 k
          let v3 := index_mut_back1 none
          let v4 := index_mut_back none
          ok (cont (iter1, v4, v3, v2, true))
        else
          if k = «at»
          then
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option stock.Kit)) v2 k
            let v3 := index_mut_back none
            ok (cont (iter1, v, v1, v3, true))
          else
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option stock.Kit)) v2 k
            let v3 := index_mut_back none
            ok (cont (iter1, v, v1, v3, true))
      else
        if k = «at»
        then
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option stock.Kit)) v2 k
          let v3 := index_mut_back none
          ok (cont (iter1, v, v1, v3, false))
        else ok (cont (iter1, v, v1, v2, false))

/-- [frazil_large::party::erase]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.erase_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option stock.Attempt))
  (v1 : alloc.vec.Vec (Option (zeroize.Zeroizing seed_engine.k.K)))
  (v2 : alloc.vec.Vec (Option stock.Kit)) («at» : Std.Usize) (all : Bool) :
  Result ((alloc.vec.Vec (Option stock.Attempt)) × (alloc.vec.Vec (Option
    (zeroize.Zeroizing seed_engine.k.K))) × (alloc.vec.Vec (Option stock.Kit)))
  := do
  loop
    (fun (iter1, v3, v4, v5, all1) => party.erase_loop.body «at» iter1 v3 v4 v5
      all1)
    (iter, v, v1, v2, all)

/-- [frazil_large::party::erase]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.erase
  (held : stock.Held) («at» : Std.Usize) (all : Bool) : Result stock.Held := do
  let i := alloc.vec.Vec.len held.attempts
  let i1 := alloc.vec.Vec.len held.kits
  let i2 ← i + i1
  let (v, v1, v2) ←
    party.erase_loop { start := 0#usize, «end» := i2 } held.attempts 
      held.coins held.kits «at» all
  ok { held with attempts := v, coins := v1, kits := v2 }

/-- [frazil_large::party::seen]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.seen
  (fresh : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ fresh ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil-large/seen") s
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [frazil_large::party::settles]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.settles
  (entries : Slice Std.U8) («at» : Std.Usize) : Result Bool := do
  let i := Slice.len entries
  if «at» < i
  then let i1 ← Slice.index_usize entries «at»
       ok (i1 >= view.CLOSE)
  else ok false

/-- [frazil_large::party::{frazil_large::party::Party}::of]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.of
  (share : key.Share) (keys : large_engine.keys.Keys) :
  Result party.Party
  := do
  let stock1 ← stock.Stock.Insts.CoreDefaultDefault.default
  let s ← list.Signer.new share keys
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 64#usize 0#u8
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  ok
    {
      signer := s,
      salt := none,
      drawn := a,
      seen := z,
      work := none,
      stock := stock1,
      lists := (alloc.vec.Vec.new list.List),
      used := 0#u64
    }

/-- [frazil_large::party::{frazil_large::party::Party}::new]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.new
  (share : key.Share) (keys : large_engine.keys.Keys) :
  Result (core.result.Result party.Party seed_engine.Abort)
  := do
  let b ← profile.Profile.valid share.group.profile
  if b
  then
    if share.group.profile.few
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let b1 ← key.Share.fits share keys
      if b1
      then let p ← party.Party.of share keys
           ok (core.result.Result.Ok p)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_large::party::{frazil_large::party::Party}::group]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.group (self : party.Party) : Result key.Group := do
  ok self.signer.share.group

/-- [frazil_large::party::{frazil_large::party::Party}::held]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.held_loop.body
  (v : alloc.vec.Vec stock.Held) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.Usize 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    3#usize)) (Array Std.Usize 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← Array.index_usize out 0#usize
    let a ← stock.Stock.count v b
    let i1 ← Array.index_usize a 0#usize
    let i2 ← i + i1
    let i3 ← Array.index_usize out 1#usize
    let a1 ← stock.Stock.count v b
    let i4 ← Array.index_usize a1 1#usize
    let i5 ← i3 + i4
    let out1 ← Array.update out 0#usize i2
    let a2 ← Array.update out1 1#usize i5
    ok (cont (iter1, a2))

/-- [frazil_large::party::{frazil_large::party::Party}::held]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.held_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Held)
  (out : Array Std.Usize 3#usize) :
  Result (Array Std.Usize 3#usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.held_loop.body v iter1 out1)
    (iter, out)

/-- [frazil_large::party::{frazil_large::party::Party}::held]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.held
  (self : party.Party) : Result (Array Std.Usize 3#usize) := do
  let i := alloc.vec.Vec.len self.lists
  let v := self.stock
  let i1 := alloc.vec.Vec.len v
  party.Party.held_loop { start := 0#usize, «end» := i1 } v
    (Array.make 3#usize [ 0#usize, 0#usize, i ])

/-- [frazil_large::party::{frazil_large::party::Party}::used]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.impl.used (self : party.Party) : Result Std.U64 := do
  ok self.used

/-- [frazil_large::party::{frazil_large::party::Party}::show]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.show_loop.body
  (s : list.Signer) (position : Std.Usize) (s1 : stock.Stock)
  (list1 : list.List) :
  Result (ControlFlow (stock.Stock × list.List) stock.Stock)
  := do
  let i := alloc.vec.Vec.len list1.positions
  let i1 ← rule.LATER
  let b ← list.Signer.holds s i1
  let i2 ← if b
           then position + 1#usize
           else ok 0#usize
  if i > i2
  then
    let (o, v) ← alloc.vec.Vec.pop Global list1.positions
    match o with
    | none => ok (cont (s1, { list1 with positions := v }))
    | some x =>
      let n ← Array.index_usize x.names 0#usize
      let s2 ← lift (Array.to_slice n.batch)
      let o1 ← stock.Stock.batch s1 s2
      match o1 with
      | none => ok (cont (s1, { list1 with positions := v }))
      | some b1 =>
        let (h, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            stock.Held) s1 b1
        let n1 ← Array.index_usize x.names 0#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option stock.Attempt)) h.attempts n1.index
        let v1 := index_mut_back1 (some x.attempt)
        let v2 := index_mut_back { h with attempts := v1 }
        ok (cont (v2, { list1 with positions := v }))
  else ok (done s1)

/-- [frazil_large::party::{frazil_large::party::Party}::show]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.show_loop
  (s : list.Signer) (s1 : stock.Stock) (position : Std.Usize)
  (list1 : list.List) :
  Result stock.Stock
  := do
  loop
    (fun (s2, list2) => party.Party.show_loop.body s position s2 list2)
    (s1, list1)

/-- [frazil_large::party::{frazil_large::party::Party}::show]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.show
  (self : party.Party) («at» : Std.Usize) (position : Std.Usize)
  (key1 : Slice Std.U8) :
  Result party.Party
  := do
  let (list1, v) ← alloc.vec.Vec.remove Global self.lists «at»
  let b ← list.List.shown list1 self.signer position key1
  if b
  then
    let s ← party.Party.show_loop self.signer self.stock position list1
    ok { self with stock := s, lists := v }
  else ok { self with lists := v }

/-- [frazil_large::party::{frazil_large::party::Party}::spend]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.spend_loop.body
  («name» : Slice Std.U8) (len : Std.Usize) (self : party.Party)
  (i : Std.Usize) :
  Result (ControlFlow (party.Party × Std.Usize) (list.Signer × (Option
    large_engine.keys.Salt) × (Array Std.U8 64#usize) × (zeroize.Zeroizing
    (Array Std.U8 64#usize)) × (Option batch.Batch) × stock.Stock ×
    (alloc.vec.Vec list.List) × Std.U64))
  := do
  let i1 := alloc.vec.Vec.len self.lists
  if i < i1
  then
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List)
        self.lists i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) «name»
        { «end» := len }
    let b ← party.names l s
    if b
    then
      let (_, v) ← alloc.vec.Vec.remove Global self.lists i
      ok (cont ({ self with lists := v }, i))
    else let i2 ← i + 1#usize
         ok (cont (self, i2))
  else
    ok (done (self.signer, self.salt, self.drawn, self.seen, self.work,
      self.stock, self.lists, self.used))

/-- [frazil_large::party::{frazil_large::party::Party}::spend]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.spend_loop
  (self : party.Party) («name» : Slice Std.U8) (len : Std.Usize)
  (i : Std.Usize) :
  Result (list.Signer × (Option large_engine.keys.Salt) × (Array Std.U8
    64#usize) × (zeroize.Zeroizing (Array Std.U8 64#usize)) × (Option
    batch.Batch) × stock.Stock × (alloc.vec.Vec list.List) × Std.U64)
  := do
  loop
    (fun (self1, i1) => party.Party.spend_loop.body «name» len self1 i1)
    (self, i)

/-- [frazil_large::party::{frazil_large::party::Party}::spend]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.spend
  (self : party.Party) («name» : Slice Std.U8) (all : Bool) :
  Result party.Party
  := do
  let len ← if all
            then ok 8#usize
            else ok 10#usize
  let (s, o, a, z, o1, s1, v, i) ←
    party.Party.spend_loop self «name» len 0#usize
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) «name» { «end» := 8#usize }
  let o2 ← list.Signer.load s s2
  let b : Bool ←
    if all
    then
      do
      let g ←
        party.Party.group
          {
            signer := s,
            salt := o,
            drawn := a,
            seen := z,
            work := o1,
            stock := s1,
            lists := v,
            used := i
          }
      ok g.profile.absent
    else ok false
  let s3 ←
    match o2 with
    | none => ok s
    | some «at» =>
      if b
      then
        do
        let (_, v1) ← alloc.vec.Vec.remove Global s.loads «at»
        ok { s with loads := v1 }
      else ok s
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) «name» { «end» := 8#usize }
  let o3 ← stock.Stock.batch s1 s4
  match o3 with
  | none =>
    ok
      {
        signer := s3,
        salt := o,
        drawn := a,
        seen := z,
        work := o1,
        stock := s1,
        lists := v,
        used := i
      }
  | some b1 =>
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        stock.Held) s1 b1
    let s5 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) «name»
        { start := 8#usize }
    let i1 ← party.index s5
    let h1 ← party.erase h i1 all
    let v1 := index_mut_back h1
    ok
      {
        signer := s3,
        salt := o,
        drawn := a,
        seen := z,
        work := o1,
        stock := v1,
        lists := v,
        used := i
      }

/-- [frazil_large::party::{frazil_large::party::Party}::sweep]: loop body 1:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.sweep_loop0_loop0.body
  (v : alloc.vec.Vec list.List) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lent : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lent)
  | some k =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v i
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position)
        l.positions k
    let n ← Array.index_usize p.names 0#usize
    let lent1 ← alloc.vec.Vec.push lent n.batch
    ok (cont (iter1, lent1))

/-- [frazil_large::party::{frazil_large::party::Party}::sweep]: loop 1:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.sweep_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (lent : alloc.vec.Vec (Array Std.U8 64#usize)) (i : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, lent1) => party.Party.sweep_loop0_loop0.body v i iter1 lent1)
    (iter, lent)

/-- [frazil_large::party::{frazil_large::party::Party}::sweep]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.sweep_loop0.body
  (v : alloc.vec.Vec list.List) (iter : core.ops.range.Range Std.Usize)
  (lent : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lent)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v i
    let i1 := alloc.vec.Vec.len l.positions
    let lent1 ←
      party.Party.sweep_loop0_loop0 { start := 0#usize, «end» := i1 } v lent i
    ok (cont (iter1, lent1))

/-- [frazil_large::party::{frazil_large::party::Party}::sweep]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.sweep_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (lent : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, lent1) => party.Party.sweep_loop0.body v iter1 lent1)
    (iter, lent)

/-- [frazil_large::party::{frazil_large::party::Party}::sweep]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.sweep (self : party.Party) : Result party.Party := do
  let i := alloc.vec.Vec.len self.lists
  let lent ←
    party.Party.sweep_loop0 { start := 0#usize, «end» := i } self.lists
      (alloc.vec.Vec.new (Array Std.U8 64#usize))
  let s := alloc.vec.Vec.deref lent
  let s1 ← stock.Stock.sweep self.stock s
  ok { self with stock := s1 }

/-- [frazil_large::party::{frazil_large::party::Party}::list]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.list_loop.body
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
          { «end» := 10#usize }
      let b1 ← party.named l.name s
      if b1
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_large::party::{frazil_large::party::Party}::list]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.list_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  («name» : Slice Std.U8) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => party.Party.list_loop.body v «name» iter1 out1)
    (iter, out)

/-- [frazil_large::party::{frazil_large::party::Party}::list]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.list
  (self : party.Party) («name» : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.lists
  party.Party.list_loop { start := 0#usize, «end» := i } self.lists «name» none

/-- [frazil_large::party::{frazil_large::party::Party}::entry]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.entry
  (self : party.Party) (b : Slice Std.U8) (count : Std.Usize) :
  Result ((Option Std.Usize) × party.Party)
  := do
  let kind ← Slice.index_usize b 0#usize
  let «name» ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
      { start := 1#usize }
  let len ← if kind = view.SHOW
            then ok 43#usize
            else ok 10#usize
  if kind > view.SHOW
  then ok (none, self)
  else
    let i := Slice.len «name»
    if i < len
    then ok (none, self)
    else
      if count = party.MOST_ENTRIES
      then ok (none, self)
      else
        let o ← party.Party.list self «name»
        let self1 ←
          match o with
          | none =>
            if kind = view.SPEND
            then party.Party.spend self «name» (kind = view.DROP)
            else
              if kind = view.DROP
              then party.Party.spend self «name» (kind = view.DROP)
              else ok self
          | some list1 =>
            if kind = view.SHOW
            then
              do
              let i1 ← Slice.index_usize «name» 10#usize
              let i2 ← lift (UScalar.cast .Usize i1)
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) «name»
                  { start := 11#usize, «end» := len }
              party.Party.show self list1 i2 s
            else
              if kind = view.CLOSE
              then
                do
                let (l, v) ← alloc.vec.Vec.remove Global self.lists list1
                core.mem.drop l
                ok { self with lists := v }
              else
                if kind = view.SPEND
                then party.Party.spend self «name» (kind = view.DROP)
                else
                  if kind = view.DROP
                  then party.Party.spend self «name» (kind = view.DROP)
                  else ok self
        let self2 ← party.Party.sweep self1
        let i1 ← 1#usize + len
        ok (some i1, self2)

/-- [frazil_large::party::{frazil_large::party::Party}::settle]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.settle_loop.body
  (entries : Slice Std.U8) (self : party.Party) («at» : Std.Usize)
  (count : Std.Usize) (good : Bool) (more : Bool) :
  Result (ControlFlow (party.Party × Std.Usize × Std.Usize × Bool × Bool)
    (party.Party × Std.Usize × Bool))
  := do
  if more
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entries
        { start := «at» }
    let (o, self1) ← party.Party.entry self s count
    let (at1, good1) ←
      match o with
      | none => ok («at», false)
      | some len => do
                    let at2 ← «at» + len
                    ok (at2, good)
    let count1 ← count + 1#usize
    if good1
    then
      let more1 ← party.settles entries at1
      ok (cont (self1, at1, count1, true, more1))
    else ok (cont (self1, at1, count1, false, false))
  else ok (done (self, «at», good))

/-- [frazil_large::party::{frazil_large::party::Party}::settle]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.settle_loop
  (self : party.Party) (entries : Slice Std.U8) («at» : Std.Usize)
  (count : Std.Usize) (good : Bool) (more : Bool) :
  Result (party.Party × Std.Usize × Bool)
  := do
  loop
    (fun (self1, at1, count1, good1, more1) => party.Party.settle_loop.body
      entries self1 at1 count1 good1 more1)
    (self, «at», count, good, more)

/-- [frazil_large::party::{frazil_large::party::Party}::settle]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.settle
  (self : party.Party) (entries : Slice Std.U8) :
  Result ((core.result.Result Std.Usize seed_engine.Abort) × party.Party)
  := do
  let more ← party.settles entries 0#usize
  let (self1, «at», good) ←
    party.Party.settle_loop self entries 0#usize 0#usize true more
  if good
  then ok (core.result.Result.Ok «at», self1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed, self1)

/-- [frazil_large::party::{frazil_large::party::Party}::salt]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.impl.salt
  (self : party.Party) (fresh : Array Std.U8 64#usize) (entries : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (r, self1) ← party.Party.settle self entries
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len entries
    if val != i
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self1)
    else
      let a := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice fresh)
      let s1 ← lift (Array.to_slice a)
      let b ← seed_engine.hash.same s s1
      if b
      then
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self1 with work := none })
      else
        let salt ←
          large_engine.keys.Salt.draw self1.signer.keys
            self1.signer.share.group.kid fresh
        let out ← large_engine.keys.Salt.impl.bytes salt
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 out
            self1.drawn
        if b1
        then
          ok (core.result.Result.Err seed_engine.Abort.Used,
            { self1 with work := none })
        else
          let s2 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) fresh
              { «end» := 32#usize }
          let z ← party.seen s2
          let s3 ← lift (Array.to_slice out)
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
          ok (core.result.Result.Ok v,
            {
              self1
                with
                salt := (some salt), drawn := out, seen := z, work := none
            })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self1)

/-- [frazil_large::party::{frazil_large::party::Party}::join]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.join
  (self : party.Party) (fresh : Array Std.U8 32#usize) (request : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let t ← large_engine.keys.Keys.impl.terms self.signer.keys
  let (b, preparers) ←
    if self.signer.share.group.profile.absent
    then
      do
      let i := Slice.len request
      let i1 ← profile.Profile.set_bytes self.signer.share.group.profile
      let i2 ← 136#usize + i1
      let i3 ←
        if i >= i2
        then
          do
          let i4 ← profile.Profile.set_bytes self.signer.share.group.profile
          let i5 ← 136#usize + i4
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) request
              { start := 136#usize, «end» := i5 }
          let v ← profile.Profile.take_set s
          ok (alloc.vec.Vec.len v)
        else ok t.n
      ok (true, i3)
    else ok (false, t.n)
  let r ← large_engine.keys.Request.decode request preparers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val.body
    let r1 ←
      items.Seat.read { self.signer.share.group.profile with absent := b } s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (order, seat) := val1
      let b1 ← items.Order.loads order
      let (s1, full) ←
        if b1
        then
          let i := alloc.vec.Vec.len self.signer.loads
          ok (self.stock, decide (i >= party.MOST_LOADS))
        else
          let v := self.stock
          let i := alloc.vec.Vec.len v
          ok (self.stock, decide (i >= party.MOST_HELD))
      let b2 := core.option.Option.is_some self.work
      if b2
      then
        ok (core.result.Result.Err seed_engine.Abort.Order,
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
                                  {
                                    self.signer.share.group.profile
                                      with
                                      absent := b
                                  }
                            }
                      }
                },
              stock := s1
          })
      else
        if full
        then
          ok (core.result.Result.Err seed_engine.Abort.Order,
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
                                    {
                                      self.signer.share.group.profile
                                        with
                                        absent := b
                                    }
                              }
                        }
                  },
                stock := s1
            })
        else
          let (o, o1) := core.option.Option.take self.salt
          match o with
          | none =>
            ok (core.result.Result.Err seed_engine.Abort.Order,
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
                                      {
                                        self.signer.share.group.profile
                                          with
                                          absent := b
                                      }
                                }
                          }
                    },
                  salt := o1,
                  stock := s1
              })
          | some salt =>
            let s2 ← lift (Array.to_slice fresh)
            let z ← party.seen s2
            let a ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let s3 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
            let a1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) self.seen
            let s4 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
            let b3 ← seed_engine.hash.same s3 s4
            if b3
            then
              ok (core.result.Result.Err seed_engine.Abort.Used,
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
                                        {
                                          self.signer.share.group.profile
                                            with
                                            absent := b
                                        }
                                  }
                            }
                      },
                    salt := o1,
                    stock := s1
                })
            else
              let r2 ←
                party.serving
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
                                    {
                                      self.signer.share.group.profile
                                        with
                                        absent := b
                                    }
                              }
                        }
                  } order seat
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let ring ←
                  party.ring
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
                                      {
                                        self.signer.share.group.profile
                                          with
                                          absent := b
                                      }
                                }
                          }
                    } val2
                let r3 ←
                  batch.Batch.start
                    ({
                       self.signer.share
                         with
                         group :=
                           {
                             self.signer.share.group
                               with
                               profile :=
                                 {
                                   self.signer.share.group.profile
                                     with
                                     absent := b
                                 }
                           }
                     }, self.signer.keys, ring) salt val val1 fresh
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  let (batch1, out) := val3
                  let i ← lift (UScalar.cast .U64 order.count)
                  let i1 ← lift (UScalar.cast_fromBool .U64 (¬ order.kits))
                  let i2 ← i * i1
                  let i3 ← self.used + i2
                  ok (core.result.Result.Ok out,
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
                                            {
                                              self.signer.share.group.profile
                                                with
                                                absent := b
                                            }
                                      }
                                }
                          },
                        salt := o1,
                        work := (some batch1),
                        stock := s1,
                        used := i3
                    })
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      seed_engine.Abort) residual
                  ok (r4,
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
                                            {
                                              self.signer.share.group.profile
                                                with
                                                absent := b
                                            }
                                      }
                                }
                          },
                        salt := o1,
                        stock := s1
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r3,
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
                                          {
                                            self.signer.share.group.profile
                                              with
                                              absent := b
                                          }
                                    }
                              }
                        },
                      salt := o1,
                      stock := s1
                  })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r2,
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
                                {
                                  self.signer.share.group.profile
                                    with
                                    absent := b
                                }
                          }
                    }
              }
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1,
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
                              {
                                self.signer.share.group.profile
                                  with
                                  absent := b
                              }
                        }
                  }
            }
      })

/-- [frazil_large::party::{frazil_large::party::Party}::commit]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.commit_loop0.body
  (b : Bool) (count : Std.Usize) (b1 : Bool) (p : profile.Profile)
  (a : Array Std.U8 64#usize) (x : items.Nonces)
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec (Option stock.Attempt))
  (coins : alloc.vec.Vec (Option (zeroize.Zeroizing seed_engine.k.K))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option stock.Attempt)) × (alloc.vec.Vec (Option (zeroize.Zeroizing
    seed_engine.k.K)))) ((alloc.vec.Vec (Option stock.Attempt)) ×
    (alloc.vec.Vec (Option (zeroize.Zeroizing seed_engine.k.K)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (attempts, coins))
  | some a1 =>
    let i ← items.Order.sets { kits := b, count, short := b1 } p
    let (attempt, coin) ← stock.Attempt.of p x i a1
    let attempts1 ←
      alloc.vec.Vec.push attempts (some { attempt with load := a })
    let coins1 ← alloc.vec.Vec.push coins (some coin)
    ok (cont (iter1, attempts1, coins1))

/-- [frazil_large::party::{frazil_large::party::Party}::commit]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Bool) (count : Std.Usize)
  (b1 : Bool) (p : profile.Profile) (a : Array Std.U8 64#usize)
  (x : items.Nonces) (attempts : alloc.vec.Vec (Option stock.Attempt))
  (coins : alloc.vec.Vec (Option (zeroize.Zeroizing seed_engine.k.K))) :
  Result ((alloc.vec.Vec (Option stock.Attempt)) × (alloc.vec.Vec (Option
    (zeroize.Zeroizing seed_engine.k.K))))
  := do
  loop
    (fun (iter1, attempts1, coins1) => party.Party.commit_loop0.body b count b1
      p a x iter1 attempts1 coins1)
    (iter, attempts, coins)

/-- [frazil_large::party::{frazil_large::party::Party}::commit]: loop body 1:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.commit_loop1.body
  (b : Bool) (count : Std.Usize) (b1 : Bool) (p : profile.Profile)
  (x : items.Kits) (iter : core.ops.range.Range Std.Usize)
  (kits : alloc.vec.Vec (Option stock.Kit)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option stock.Kit))) (alloc.vec.Vec (Option stock.Kit)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kits)
  | some y =>
    let i ← items.Order.sets { kits := b, count, short := b1 } p
    let k ← stock.Kit.of p x i y
    let kits1 ← alloc.vec.Vec.push kits (some k)
    ok (cont (iter1, kits1))

/-- [frazil_large::party::{frazil_large::party::Party}::commit]: loop 1:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.commit_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Bool) (count : Std.Usize)
  (b1 : Bool) (p : profile.Profile) (x : items.Kits)
  (kits : alloc.vec.Vec (Option stock.Kit)) :
  Result (alloc.vec.Vec (Option stock.Kit))
  := do
  loop
    (fun (iter1, kits1) => party.Party.commit_loop1.body b count b1 p x iter1
      kits1)
    (iter, kits)

/-- [frazil_large::party::{frazil_large::party::Party}::commit]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.commit
  (self : party.Party) (made : items.Made) (fresh : Array Std.U8 48#usize) :
  Result ((alloc.vec.Vec Std.U8) × party.Party)
  := do
  match made.items with
  | items.Items.Nonces x =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.signer.layer
    let s := alloc.vec.Vec.deref v
    let out ←
      commit.send (self.signer.share, made.seat.profile) s (made.digest, x,
        made.order.count) fresh (alloc.vec.Vec.new Std.U8)
    let (attempts, coins) ←
      party.Party.commit_loop0 { start := 0#usize, «end» := made.order.count }
        made.order.kits made.order.count made.order.short made.seat.profile
        made.seat.load x (alloc.vec.Vec.new (Option stock.Attempt))
        (alloc.vec.Vec.new (Option (zeroize.Zeroizing seed_engine.k.K)))
    let v1 ←
      alloc.vec.Vec.push self.stock
        ({
           digest := made.digest,
           attempts,
           coins,
           kits := (alloc.vec.Vec.new (Option stock.Kit))
         } : stock.Held)
    let s1 := alloc.vec.Vec.deref out
    ct.open_slice core.marker.CopyU8 s1
    ok (out, { self with stock := v1 })
  | items.Items.Kits x =>
    let kits ←
      party.Party.commit_loop1 { start := 0#usize, «end» := made.order.count }
        made.order.kits made.order.count made.order.short made.seat.profile x
        (alloc.vec.Vec.new (Option stock.Kit))
    let v ←
      alloc.vec.Vec.push self.stock
        ({
           digest := made.digest,
           attempts := (alloc.vec.Vec.new (Option stock.Attempt)),
           coins :=
             (alloc.vec.Vec.new (Option (zeroize.Zeroizing seed_engine.k.K))),
           kits
         } : stock.Held)
    let s := alloc.vec.Vec.deref (alloc.vec.Vec.new Std.U8)
    ct.open_slice core.marker.CopyU8 s
    ok (alloc.vec.Vec.new Std.U8, { self with stock := v })
  | items.Items.Load ring turns =>
    let p ←
      large_engine.base.Planes.Insts.CoreCloneClone.clone
        large_engine.base.Small.Insts.CoreCloneClone
        large_engine.base.Small.Insts.Large_engineBaseBaseU32
        core.clone.CloneU32 ring
    let l ← stock.Load.new made.digest made.seat.profile p turns
    let v ← alloc.vec.Vec.push self.signer.loads l
    ok (alloc.vec.Vec.new Std.U8,
      { self with signer := { self.signer with loads := v } })

/-- [frazil_large::party::{frazil_large::party::Party}::knows]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.knows_loop.body
  (v : alloc.vec.Vec list.List) (first : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) v i
    let b ← party.names l first
    ok (cont (iter1, out || b))

/-- [frazil_large::party::{frazil_large::party::Party}::knows]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.knows_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec list.List)
  (first : Slice Std.U8) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => party.Party.knows_loop.body v first iter1 out1)
    (iter, out)

/-- [frazil_large::party::{frazil_large::party::Party}::knows]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.knows
  (self : party.Party) (first : Slice Std.U8) : Result Bool := do
  let o ← stock.Stock.batch self.stock first
  let b := core.option.Option.is_some o
  let o1 ← list.Signer.load self.signer first
  let b1 := core.option.Option.is_some o1
  let i := alloc.vec.Vec.len self.lists
  party.Party.knows_loop { start := 0#usize, «end» := i } self.lists first (b
    || b1)

/-- [frazil_large::party::{frazil_large::party::Party}::step]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.step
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
    let a := Array.repeat 32#usize 0#u8
    let note ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) note
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) fresh
        { «end» := 32#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a2 := to_slice_mut_back s2
    let note1 := deref_mut_back a2
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) note1
    let (r, batch2) ← batch.Batch.step batch1 reply a3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none =>
        let r1 ← batch.Batch.made batch2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s3 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
              val1.digest { «end» := 8#usize }
          let b ← party.Party.knows { self with work := o1 } s3
          if b
          then
            ok (core.result.Result.Err seed_engine.Abort.Used,
              { self with work := o1 })
          else
            let (v, self1) ←
              party.Party.commit { self with work := o1 } val1 fresh
            ok (core.result.Result.Ok v, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, { self with work := o1 })
      | some out =>
        ok (core.result.Result.Ok out, { self with work := (some batch2) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, { self with work := o1 })

/-- [frazil_large::party::{frazil_large::party::Party}::take]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.take_loop.body
  (message : Slice Std.U8) (a : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option stock.Attempt))
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option stock.Attempt)) × (core.result.Result Unit seed_engine.Abort))
    ((alloc.vec.Vec (Option stock.Attempt)) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, result))
  | some a1 =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (o1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          stock.Attempt)) v a1
      let i ← view.COMMITMENT * a1
      let i1 ← 8#usize + i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
          { start := i1 }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
          { «end» := view.COMMITMENT }
      let (result1, o2) ← party.commit_to o1 { batch := a, index := a1 } s1
      let v1 := index_mut_back o2
      ok (cont (iter1, v1, result1))
    else ok (cont (iter1, v, result))

/-- [frazil_large::party::{frazil_large::party::Party}::take]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.take_loop
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Option stock.Attempt))
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec (Option stock.Attempt)) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, v1, result1) => party.Party.take_loop.body message a iter1 v1
      result1)
    (iter, v, result)

/-- [frazil_large::party::{frazil_large::party::Party}::take]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.take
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
      let v := self.stock
      let (held, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          stock.Held) v b
      let i1 := Slice.len message
      let i2 := alloc.vec.Vec.len held.attempts
      let i3 ← view.COMMITMENT * i2
      let i4 ← 8#usize + i3
      if i1 != i4
      then
        let v1 := index_mut_back held
        ok (core.result.Result.Err seed_engine.Abort.Malformed,
          { self with stock := v1 })
      else
        let i5 := alloc.vec.Vec.len held.attempts
        let (v1, result) ←
          party.Party.take_loop { start := 0#usize, «end» := i5 } message
            held.digest held.attempts (core.result.Result.Ok ())
        let v2 := index_mut_back { held with attempts := v1 }
        ok (result, { self with stock := v2 })

/-- [frazil_large::party::{frazil_large::party::Party}::abandon]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.abandon (self : party.Party) : Result party.Party := do
  ok { self with salt := none, work := none }

/-- [frazil_large::party::{frazil_large::party::Party}::withdraw]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.withdraw (self : party.Party) : Result party.Party := do
  let v ← alloc.vec.Vec.clear Global self.lists
  party.Party.sweep { self with lists := v }

/-- [frazil_large::party::{frazil_large::party::Party}::discard]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.discard (self : party.Party) : Result party.Party := do
  let s ← stock.Stock.Insts.CoreDefaultDefault.default
  let v ← alloc.vec.Vec.clear Global self.lists
  if self.signer.share.group.profile.absent
  then
    let v1 ← alloc.vec.Vec.clear Global self.signer.loads
    ok
      {
        self
          with
          signer := { self.signer with loads := v1 },
          salt := none,
          work := none,
          stock := s,
          lists := v
      }
  else ok { self with salt := none, work := none, stock := s, lists := v }

/-- [frazil_large::party::{frazil_large::party::Party}::lend]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.lend
  (self : party.Party) (first : (Std.Usize × view.Name))
  (second : (Std.Usize × view.Name)) (positions : alloc.vec.Vec list.Position)
  :
  Result (party.Party × (alloc.vec.Vec list.Position))
  := do
  let v := self.stock
  let (i, n) := first
  let (h, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice stock.Held)
      v i
  let (o, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      stock.Attempt)) h.attempts n.index
  let (attempt, o1) := core.option.Option.take o
  let v1 := index_mut_back1 o1
  let v2 := index_mut_back { h with attempts := v1 }
  let (i1, n1) := second
  let (h1, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice stock.Held)
      v2 i1
  let (o2, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      stock.Kit)) h1.kits n1.index
  let (o3, o4) := core.option.Option.take o2
  match attempt with
  | none =>
    let v3 := index_mut_back3 o4
    let v4 := index_mut_back2 { h1 with kits := v3 }
    ok ({ self with stock := v4 }, positions)
  | some attempt1 =>
    match o3 with
    | none =>
      let v3 := index_mut_back3 o4
      let v4 := index_mut_back2 { h1 with kits := v3 }
      ok ({ self with stock := v4 }, positions)
    | some kit =>
      let positions1 ←
        alloc.vec.Vec.push positions
          ({ names := (Array.make 2#usize [ n, n1 ]), attempt := attempt1, kit
           } : list.Position)
      let v3 := index_mut_back3 o4
      let v4 := index_mut_back2 { h1 with kits := v3 }
      ok ({ self with stock := v4 }, positions1)

/-- [frazil_large::party::{frazil_large::party::Party}::holds_attempt]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.holds_attempt
  (self : party.Party) («at» : Std.Usize) (index : Std.Usize) :
  Result Bool
  := do
  let v := self.stock
  let h ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held) v
      «at»
  let s := alloc.vec.Vec.deref h.attempts
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option
      stock.Attempt)) s index
  match o with
  | none => ok false
  | some o1 =>
    match o1 with
    | none => ok false
    | some x =>
      let b ← alloc.vec.Vec.is_empty Global x.w
      if b
      then ok false
      else
        let s1 ← lift (Array.to_slice x.load)
        let o2 ← list.Signer.load self.signer s1
        ok (core.option.Option.is_some o2)

/-- [frazil_large::party::{frazil_large::party::Party}::find]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.find
  (self : party.Party) (b : Slice Std.U8) :
  Result (core.result.Result (Std.Usize × view.Name) seed_engine.Abort)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) b { «end» := 8#usize }
  let o ← stock.Stock.batch self.stock s
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used)
  | some «at» =>
    let v := self.stock
    let h ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held) v
        «at»
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := 8#usize }
    let i ← party.index s1
    ok (core.result.Result.Ok («at», { batch := h.digest, index := i }))

/-- [frazil_large::party::{frazil_large::party::Party}::look]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.look
  (self : party.Party) (b : Slice Std.U8) (kit : Bool)
  (found : alloc.vec.Vec (Std.Usize × view.Name)) :
  Result (Bool × (alloc.vec.Vec (Std.Usize × view.Name)))
  := do
  let r ← party.Party.find self b
  match r with
  | core.result.Result.Ok p =>
    let («at», item) := p
    let s := alloc.vec.Vec.deref found
    let b1 ←
      core.slice.Slice.contains (Pair.Insts.CoreCmpPartialEqPair
        core.cmp.PartialEqUsize view.Name.Insts.CoreCmpPartialEqName) s p
    let found1 ← alloc.vec.Vec.push found p
    let b2 ←
      if kit
      then
        do
        let v := self.stock
        let h ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            stock.Held) v «at»
        let s1 := alloc.vec.Vec.deref h.kits
        party.holds s1 item.index
      else party.Party.holds_attempt self «at» item.index
    ok ((¬ b1) && b2, found1)
  | core.result.Result.Err _ => ok (false, found)

/-- [frazil_large::party::{frazil_large::party::Party}::start]: loop body 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.start_loop0.body
  (i : Std.Usize) (t : large_engine.points.Terms) (a : Array Std.Usize 2#usize)
  (i1 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a4 : Array Std.U8 64#usize) (me : Std.Usize)
  (a5 : Array Std.U8 32#usize) (v1 : key.Vectors) (a6 : Array Std.U8 64#usize)
  (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a7 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (o : Option large_engine.keys.Salt)
  (a8 : Array Std.U8 64#usize) (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (o1 : Option batch.Batch) (v3 : alloc.vec.Vec stock.Held)
  (v4 : alloc.vec.Vec list.List) (i2 : Std.U64) (items1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (found : alloc.vec.Vec (Std.Usize × view.Name)) (free : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × view.Name)) × Bool) ((alloc.vec.Vec (Std.Usize × view.Name)) ×
    Bool))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (found, free))
  | some i3 =>
    let i4 ← 10#usize * i3
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) items1
        { start := i4 }
    let i5 ← i3 % 2#usize
    let (b4, found1) ←
      party.Party.look
        {
          signer :=
            {
              share :=
                {
                  group :=
                    {
                      profile :=
                        {
                          t := i,
                          terms := t,
                          panels := a,
                          digits := i1,
                          chain := b,
                          groups := b1,
                          absent := b2,
                          few := b3
                        },
                      setup := a1,
                      kid := a2,
                      pk := v,
                      t := a3,
                      a := m,
                      tr := a4
                    },
                  me,
                  own := a5,
                  vectors := v1,
                  keys := a6
                },
              keys := k,
              layer := z,
              table := ot,
              readers := a7,
              loads := v2,
              without := p
            },
          salt := o,
          drawn := a8,
          seen := z1,
          work := o1,
          stock := v3,
          lists := v4,
          used := i2
        } s (i5 = 1#usize) found
    ok (cont (iter1, found1, free && b4))

/-- [frazil_large::party::{frazil_large::party::Party}::start]: loop 0:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.start_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (t : large_engine.points.Terms) (a : Array Std.Usize 2#usize)
  (i1 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a4 : Array Std.U8 64#usize) (me : Std.Usize)
  (a5 : Array Std.U8 32#usize) (v1 : key.Vectors) (a6 : Array Std.U8 64#usize)
  (k : large_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (a7 : Array (Array Std.U64 8#usize) 5#usize) (v2 : alloc.vec.Vec stock.Load)
  (p : (Std.U64 × Std.U64)) (o : Option large_engine.keys.Salt)
  (a8 : Array Std.U8 64#usize) (z1 : zeroize.Zeroizing (Array Std.U8 64#usize))
  (o1 : Option batch.Batch) (v3 : alloc.vec.Vec stock.Held)
  (v4 : alloc.vec.Vec list.List) (i2 : Std.U64) (items1 : Slice Std.U8)
  (found : alloc.vec.Vec (Std.Usize × view.Name)) (free : Bool) :
  Result ((alloc.vec.Vec (Std.Usize × view.Name)) × Bool)
  := do
  loop
    (fun (iter1, found1, free1) => party.Party.start_loop0.body i t a i1 b b1
      b2 b3 a1 a2 v a3 m a4 me a5 v1 a6 k z ot a7 v2 p o a8 z1 o1 v3 v4 i2
      items1 iter1 found1 free1)
    (iter, found, free)

/-- [frazil_large::party::{frazil_large::party::Party}::start]: loop body 1:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop_body]
def _root_.frazil_large.party.Party.start_loop1.body
  (found : alloc.vec.Vec (Std.Usize × view.Name))
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (positions : alloc.vec.Vec list.Position) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × party.Party ×
    (alloc.vec.Vec list.Position)) (party.Party × (alloc.vec.Vec
    list.Position)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, positions))
  | some i =>
    let i1 ← 2#usize * i
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        view.Name)) found i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        view.Name)) found i3
    let (self1, positions1) ← party.Party.lend self p p1 positions
    ok (cont (iter1, self1, positions1))

/-- [frazil_large::party::{frazil_large::party::Party}::start]: loop 1:
    Source: 'frazil-large/src/party.rs' -/
@[rust_loop]
def _root_.frazil_large.party.Party.start_loop1
  (iter : core.ops.range.Range Std.Usize) (self : party.Party)
  (found : alloc.vec.Vec (Std.Usize × view.Name))
  (positions : alloc.vec.Vec list.Position) :
  Result (party.Party × (alloc.vec.Vec list.Position))
  := do
  loop
    (fun (iter1, self1, positions1) => party.Party.start_loop1.body found iter1
      self1 positions1)
    (iter, self, positions)

/-- [frazil_large::party::{frazil_large::party::Party}::start]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.start
  (self : party.Party) (approval : party.Approval) (b : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × party.Party ×
    (alloc.vec.Vec Std.U8))
  := do
  let i ←
    lift (UScalar.cast_fromBool .Usize self.signer.share.group.profile.chain)
  let head ← 10#usize * i
  let i1 := Slice.len b
  let i2 ← profile.Profile.set_bytes self.signer.share.group.profile
  let i3 ← head + i2
  let i4 ← lift (core.num.Usize.saturating_sub i1 i3)
  let n ← i4 / 20#usize
  if n = 0#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let (b1, b2, i5) ←
      if self.signer.share.group.profile.chain
      then ok (true, true, profile.MOST_POSITIONS)
      else ok (false, false, 1#usize)
    if n > i5
    then
      ok (core.result.Result.Err seed_engine.Abort.Malformed,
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
                                {
                                  self.signer.share.group.profile
                                    with
                                    chain := b1
                                }
                          }
                    }
              }
        }, out)
    else
      let i6 := Slice.len b
      let i7 ← 20#usize * n
      let i8 ← head + i7
      let i9 ←
        profile.Profile.set_bytes
          { self.signer.share.group.profile with chain := b2 }
      let i10 ← i8 + i9
      if i6 != i10
      then
        ok (core.result.Result.Err seed_engine.Abort.Malformed,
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
                                  {
                                    self.signer.share.group.profile
                                      with
                                      chain := b1
                                  }
                            }
                      }
                }
          }, out)
      else
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
            { start := head }
        let i11 ← 20#usize * n
        let (items1, set) ← core.slice.Slice.split_at s i11
        let o ←
          profile.Profile.signers
            { self.signer.share.group.profile with chain := b2 } set
        match o with
        | none =>
          ok (core.result.Result.Err seed_engine.Abort.Order,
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
                                    {
                                      self.signer.share.group.profile
                                        with
                                        chain := b1
                                    }
                              }
                        }
                  }
            }, out)
        | some signers =>
          let b3 ←
            Pair.Insts.CoreCmpPartialEqPair.eq
              (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
              (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
              approval.key (self.signer.share.group.kid,
              self.signer.share.group.tr)
          let approved : Bool ←
            if b3
            then
              alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
                core.cmp.PartialEqU8 approval.set set
            else ok false
          if approved
          then
            let s1 := alloc.vec.Vec.deref signers
            let b4 ←
              core.slice.Slice.contains core.cmp.PartialEqUsize s1
                self.signer.share.me
            if b4
            then
              let i12 := alloc.vec.Vec.len self.lists
              if i12 >= party.MOST_HELD
              then
                ok (core.result.Result.Err seed_engine.Abort.Order,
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
                                          {
                                            self.signer.share.group.profile
                                              with
                                              chain := b1
                                          }
                                    }
                              }
                        }
                  }, out)
              else
                let r ←
                  party.Party.find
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
                                            {
                                              self.signer.share.group.profile
                                                with
                                                chain := b1
                                            }
                                      }
                                }
                          }
                    } b
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let i13 ← 2#usize * n
                  let found :=
                    alloc.vec.Vec.with_capacity (Std.Usize × view.Name) i13
                  let («from», «name») := val
                  let v := self.stock
                  let h ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      stock.Held) v «from»
                  let s2 := alloc.vec.Vec.deref h.coins
                  let free ← party.holds s2 «name».index
                  let i14 ← 2#usize * n
                  let (found1, free1) ←
                    party.Party.start_loop0 { start := 0#usize, «end» := i14 }
                      self.signer.share.group.profile.t
                      self.signer.share.group.profile.terms
                      self.signer.share.group.profile.panels
                      self.signer.share.group.profile.digits b1
                      self.signer.share.group.profile.groups
                      self.signer.share.group.profile.absent
                      self.signer.share.group.profile.few
                      self.signer.share.group.setup self.signer.share.group.kid
                      self.signer.share.group.pk self.signer.share.group.t
                      self.signer.share.group.a self.signer.share.group.tr
                      self.signer.share.me self.signer.share.own
                      self.signer.share.vectors self.signer.share.keys
                      self.signer.keys self.signer.layer self.signer.table
                      self.signer.readers self.signer.loads self.signer.without
                      self.salt self.drawn self.seen self.work v self.lists
                      self.used items1 found free
                  let positions := alloc.vec.Vec.with_capacity list.Position n
                  let i15 ← if free1
                            then ok n
                            else ok 0#usize
                  let (self1, positions1) ←
                    party.Party.start_loop1 { start := 0#usize, «end» := i15 }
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
                                              {
                                                self.signer.share.group.profile
                                                  with
                                                  chain := b1
                                              }
                                        }
                                  }
                            }
                      } found1 positions
                  let (self2, coin) ←
                    if free1
                    then
                      do
                      let v1 := self1.stock
                      let (h1, index_mut_back) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice stock.Held) v1
                          «from»
                      let (o1, index_mut_back1) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (Option
                          (zeroize.Zeroizing seed_engine.k.K))) h1.coins
                          «name».index
                      let (coin1, o2) := core.option.Option.take o1
                      let v2 := index_mut_back1 o2
                      let v3 := index_mut_back { h1 with coins := v2 }
                      ok ({ self1 with stock := v3 }, coin1)
                    else ok (self1, none)
                  match coin with
                  | none =>
                    ok (core.result.Result.Err seed_engine.Abort.Used, self2,
                      out)
                  | some coin1 =>
                    let out1 ← alloc.vec.Vec.reserve Global out 32#usize
                    let (list1, out2) ←
                      list.List.start self2.signer (signers, approval.mu)
                        («name», coin1) positions1 out1
                    let v1 ← alloc.vec.Vec.push self2.lists list1
                    ok (core.result.Result.Ok (), { self2 with lists := v1 },
                      out2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r1 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame seed_engine.Abort) residual
                  ok (r1,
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
                                            {
                                              self.signer.share.group.profile
                                                with
                                                chain := b1
                                            }
                                      }
                                }
                          }
                    }, out)
            else
              ok (core.result.Result.Err seed_engine.Abort.Order,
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
                                        {
                                          self.signer.share.group.profile
                                            with
                                            chain := b1
                                        }
                                  }
                            }
                      }
                }, out)
          else
            ok (core.result.Result.Err seed_engine.Abort.Order,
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
                                      {
                                        self.signer.share.group.profile
                                          with
                                          chain := b1
                                      }
                                }
                          }
                    }
              }, out)

/-- [frazil_large::party::{frazil_large::party::Party}::sign]:
    Source: 'frazil-large/src/party.rs' -/
def _root_.frazil_large.party.Party.sign
  (self : party.Party) (approval : Option party.Approval)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    party.Party)
  := do
  let (r, self1) ← party.Party.settle self message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← val + 11#usize
    let i1 := Slice.len message
    if i <= i1
    then
      let kind ← Slice.index_usize message val
      let i2 ← val + 1#usize
      let b ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
          { start := i2 }
      let «open» ← party.Party.list self1 b
      let (self2, out, kind1, open1, result) ←
        match kind with
        | 0#uscalar =>
          do
          let (p, v, r1) ←
            match «open» with
            | none =>
              match approval with
              | none =>
                ok (self1, alloc.vec.Vec.new Std.U8, core.result.Result.Err
                  seed_engine.Abort.Order)
              | some approval1 =>
                do
                let (result1, self3, out1) ←
                  party.Party.start self1 approval1 b (alloc.vec.Vec.new
                    Std.U8)
                ok (self3, out1, result1)
            | some _ =>
              ok (self1, alloc.vec.Vec.new Std.U8, core.result.Result.Err
                seed_engine.Abort.Order)
          ok (p, v, 0#u8, «open», r1)
        | _ =>
          do
          let (p, v, i3, r1) ←
            match «open» with
            | none =>
              ok (self1, alloc.vec.Vec.new Std.U8, kind, core.result.Result.Err
                seed_engine.Abort.Used)
            | some i4 =>
              do
              let (v1, v2, r2) ←
                match kind with
                | 1#uscalar =>
                  do
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists i4
                  let s ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                      { start := 10#usize }
                  let (result1, l1, out1) ←
                    list.List.number l self1.signer s (alloc.vec.Vec.new
                      Std.U8)
                  let v3 := index_mut_back l1
                  ok (v3, out1, result1)
                | 2#uscalar =>
                  do
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists i4
                  let s ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                      { start := 10#usize }
                  let (result1, l1, out1) ←
                    list.List.release l self1.signer s (alloc.vec.Vec.new
                      Std.U8)
                  let v3 := index_mut_back l1
                  ok (v3, out1, result1)
                | _ =>
                  do
                  let (l, index_mut_back) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice list.List)
                      self1.lists i4
                  let s ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                      { start := 10#usize }
                  let (result1, l1, out1) ←
                    list.List.next l self1.signer s (alloc.vec.Vec.new Std.U8)
                  let v3 := index_mut_back l1
                  ok (v3, out1, result1)
              ok ({ self1 with lists := v1 }, v2, kind, r2)
          ok (p, v, i3, «open», r1)
      let (self3, ends) ←
        if kind1 = view.RELEASE
        then ok (self2, ¬ self2.signer.share.group.profile.chain)
        else ok (self2, false)
      let b1 ← core.result.Result.is_err result
      let b2 ← if b1
               then ok true
               else ok ends
      let self4 ←
        match open1 with
        | none => ok self3
        | some i3 =>
          if b2
          then
            do
            let (_, v) ← alloc.vec.Vec.remove Global self3.lists i3
            ok { self3 with lists := v }
          else ok self3
      let self5 ← party.Party.sweep self4
      let b3 ← core.result.Result.is_err result
      let out1 ←
        if b3
        then
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) out
        else ok out
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch result
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s := alloc.vec.Vec.deref out1
        ct.open_slice core.marker.CopyU8 s
        ok (core.result.Result.Ok out1, self5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r1, self5)
    else
      let i2 := Slice.len message
      if val < i2
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self1)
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

end frazil_large
