-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.AllocSrcVecMod
import Rust.ChainLocked.Funs.CoreSrcBorrow
import Rust.ChainLocked.Funs.CoreSrcSliceCmp
import Rust.ChainLocked.Funs.Forms
import Rust.ChainLocked.Funs.Maps
import Rust.ChainLocked.Funs.SchemeSrcKeys
import Rust.ChainLocked.Funs.Session
import Rust.ChainLocked.Funs.ZeroizeSrcLib
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.MapIter
import Rust.Std.Extra.MapMore
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.SortUnstable
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::held::VIEWS]
    Source: 'locked/src/held.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.held.VIEWS : Std.Usize := 32#usize

/-- [chain_locked::held::PROPOSALS]
    Source: 'locked/src/held.rs' -/
@[global_simps, irreducible] def _root_.chain_locked.held.PROPOSALS : Std.Usize := 3#usize

/-- [chain_locked::held::empty]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.empty_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option chain_scheme.keys.Signature)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option chain_scheme.keys.Signature))) (alloc.vec.Vec (Option
    chain_scheme.keys.Signature)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ => let out1 ← alloc.vec.Vec.push out none
              ok (cont (iter1, out1))

/-- [chain_locked::held::empty]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.empty_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option chain_scheme.keys.Signature)) :
  Result (alloc.vec.Vec (Option chain_scheme.keys.Signature))
  := do
  loop
    (fun (iter1, out1) => held.empty_loop.body iter1 out1)
    (iter, out)

/-- [chain_locked::held::empty]:
    Source: 'locked/src/held.rs' -/
@[reducible]
def _root_.chain_locked.held.empty
  (n : Std.Usize) :
  Result (alloc.vec.Vec (Option chain_scheme.keys.Signature))
  := do
  held.empty_loop { start := 0#usize, «end» := n } (alloc.vec.Vec.new (Option
    chain_scheme.keys.Signature))

/-- [chain_locked::held::{chain_locked::held::Gather}::new]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Gather.new
  (session1 : session.Session) (message : Slice Std.U8) :
  Result held.Gather
  := do
  let tab ← session.Session.tab session1
  let v ← held.empty session1.setting.n
  let kinds ←
    alloc.vec.Vec.push (alloc.vec.Vec.new held.Kind)
      ({ plain := v, done := none, unseen := none } : held.Kind)
  let v1 ← held.empty session1.setting.n
  let kinds1 ←
    alloc.vec.Vec.push kinds ({ plain := v1, done := none, unseen := none } :
      held.Kind)
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 message
  let r ← freshet.notarization.Rows.new session1.setting tab message
  let v3 ← held.empty session1.setting.n
  let s ← freshet.finalization.Shares.new session1.setting tab message
  ok { message := v2, rows := r, signed := v3, shares := s, kinds := kinds1 }

/-- [chain_locked::held::malformed]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.malformed
  (taken : core.result.Result Unit freshet.Abort) : Result Bool := do
  match taken with
  | core.result.Result.Ok _ => ok false
  | core.result.Result.Err a =>
    match a with
    | freshet.Abort.Malformed => ok true
    | freshet.Abort.Members => ok false
    | freshet.Abort.Table => ok false
    | freshet.Abort.View => ok false
    | freshet.Abort.Nonces => ok false
    | freshet.Abort.Message => ok false
    | freshet.Abort.Voted => ok false
    | freshet.Abort.Signature => ok false
    | freshet.Abort.Session => ok false
    | freshet.Abort.Dealers => ok false
    | freshet.Abort.Quorum => ok false
    | freshet.Abort.Opening => ok false
    | freshet.Abort.Columns => ok false

/-- [chain_locked::held::{chain_locked::held::Gather}::add]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Gather.add
  (self : held.Gather) (setting : freshet.setting.Setting) (kind : Std.Usize)
  (index : Std.Usize) (vote : held.Held) :
  Result (Bool × held.Gather)
  := do
  match vote with
  | held.Held.Plain signature =>
    let s ← chain_scheme.keys.Signature.Insts.CoreCloneClone.clone signature
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice held.Kind)
        self.kinds kind
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        chain_scheme.keys.Signature)) k.plain index
    let v := index_mut_back1 (some s)
    let v1 := index_mut_back { k with plain := v }
    ok (false, { self with kinds := v1 })
  | held.Held.Row signature row =>
    let i ← index + 1#usize
    let s := alloc.vec.Vec.deref row
    let (taken, r) ← freshet.notarization.Rows.add self.rows setting i s
    let b ← core.result.Result.is_ok taken
    let v ←
      if b
      then
        do
        let s1 ←
          chain_scheme.keys.Signature.Insts.CoreCloneClone.clone signature
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option chain_scheme.keys.Signature)) self.signed index
        ok (index_mut_back (some s1))
      else ok self.signed
    let b1 ← held.malformed taken
    ok (b1, { self with rows := r, signed := v })
  | held.Held.Share share =>
    let i ← index + 1#usize
    let s := alloc.vec.Vec.deref share
    let (r, s1) ← freshet.finalization.Shares.add self.shares setting i s
    let b ← held.malformed r
    ok (b, { self with shares := s1 })

/-- [chain_locked::held::{chain_locked::held::Gather}::chosen]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.Gather.chosen_loop.body
  (v : alloc.vec.Vec (Option chain_scheme.keys.Signature))
  (who : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option chain_scheme.keys.Signature)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option chain_scheme.keys.Signature))) (alloc.vec.Vec (Option
    chain_scheme.keys.Signature)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize who j
    let i1 ← i - 1#usize
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        chain_scheme.keys.Signature)) v i1
    let o2 ←
      core.option.Option.Insts.CoreCloneClone.clone
        chain_scheme.keys.Signature.Insts.CoreCloneClone o1
    let i2 ← Slice.index_usize who j
    let i3 ← i2 - 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        chain_scheme.keys.Signature)) out i3
    let out1 := index_mut_back o2
    ok (cont (iter1, out1))

/-- [chain_locked::held::{chain_locked::held::Gather}::chosen]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.Gather.chosen_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option chain_scheme.keys.Signature))
  (who : Slice Std.Usize)
  (out : alloc.vec.Vec (Option chain_scheme.keys.Signature)) :
  Result (alloc.vec.Vec (Option chain_scheme.keys.Signature))
  := do
  loop
    (fun (iter1, out1) => held.Gather.chosen_loop.body v who iter1 out1)
    (iter, out)

/-- [chain_locked::held::{chain_locked::held::Gather}::chosen]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Gather.chosen
  (self : held.Gather) (who : Slice Std.Usize) :
  Result (alloc.vec.Vec (Option chain_scheme.keys.Signature))
  := do
  let i := alloc.vec.Vec.len self.signed
  let out ← held.empty i
  let i1 := Slice.len who
  held.Gather.chosen_loop { start := 0#usize, «end» := i1 } self.signed who out

/-- [chain_locked::held::{chain_locked::held::Gather}::signs]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Gather.signs
  {K : Type} (extKeysInst : ext.Keys K) (self : held.Gather) (keys : K)
  (read : freshet.notarization.Claim) (i : Std.Usize) :
  Result Bool
  := do
  let i1 ← i - 1#usize
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      chain_scheme.keys.Signature)) self.signed i1
  match o with
  | none => ok false
  | some signature =>
    let i2 ← i - 1#usize
    let v ← freshet.notarization.Claim.statement read i
    let s := alloc.vec.Vec.deref v
    let s1 ←
      chain_scheme.keys.Signature.Insts.CoreConvertAsRefSliceU8.as_ref
        signature
    extKeysInst.verify keys i2 s s1

/-- [chain_locked::held::{chain_locked::held::Gather}::fixed]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.Gather.fixed_loop.body
  {K : Type} (extKeysInst : ext.Keys K) (v : alloc.vec.Vec Std.U8)
  (r : freshet.notarization.Rows)
  (v1 : alloc.vec.Vec (Option chain_scheme.keys.Signature))
  (s : freshet.finalization.Shares) (v2 : alloc.vec.Vec held.Kind) (keys : K)
  (setting : freshet.setting.Setting) (who : Slice Std.Usize)
  (read : freshet.notarization.Claim) (good : Bool) (j : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  if good
  then
    let i := Slice.len who
    if j < i
    then
      let i1 ← setting.f + 1#usize
      if j < i1
      then
        let i2 ← Slice.index_usize who j
        let good1 ←
          held.Gather.signs extKeysInst
            { message := v, rows := r, signed := v1, shares := s, kinds := v2 }
            keys read i2
        let j1 ← j + 1#usize
        ok (cont (good1, j1))
      else ok (done true)
    else ok (done true)
  else ok (done false)

/-- [chain_locked::held::{chain_locked::held::Gather}::fixed]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.Gather.fixed_loop
  {K : Type} (extKeysInst : ext.Keys K) (v : alloc.vec.Vec Std.U8)
  (r : freshet.notarization.Rows)
  (v1 : alloc.vec.Vec (Option chain_scheme.keys.Signature))
  (s : freshet.finalization.Shares) (v2 : alloc.vec.Vec held.Kind) (keys : K)
  (setting : freshet.setting.Setting) (who : Slice Std.Usize)
  (read : freshet.notarization.Claim) (good : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (good1, j1) => held.Gather.fixed_loop.body extKeysInst v r v1 s v2
      keys setting who read good1 j1)
    (good, j)

/-- [chain_locked::held::{chain_locked::held::Gather}::fixed]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Gather.fixed
  {K : Type} (extKeysInst : ext.Keys K) (self : held.Gather) (keys : K)
  (setting : freshet.setting.Setting) (head : Slice Std.U8)
  (who : Slice Std.Usize) :
  Result (Option freshet.notarization.Opened)
  := do
  let s := alloc.vec.Vec.deref self.message
  let r ← freshet.notarization.Claim.read setting s head
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let good ←
      held.Gather.fixed_loop extKeysInst self.message self.rows self.signed
        self.shares self.kinds keys setting who val true 0#usize
    if good
    then let o1 ← freshet.notarization.Claim.accept val
         ok (some o1)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      freshet.notarization.Opened residual

/-- [chain_locked::held::place]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.place_loop.body
  (held1 : Slice held.Gather) (message : Slice Std.U8) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len held1
  if «at» < i
  then
    let g ← Slice.index_usize held1 «at»
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        g.message ()
    let b ←
      core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
        core.cmp.PartialEqU8) s message
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [chain_locked::held::place]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.place_loop
  (held1 : Slice held.Gather) (message : Slice Std.U8) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => held.place_loop.body held1 message at1)
    «at»

/-- [chain_locked::held::place]:
    Source: 'locked/src/held.rs' -/
@[reducible]
def _root_.chain_locked.held.place
  (held1 : Slice held.Gather) (message : Slice Std.U8) : Result Std.Usize := do
  held.place_loop held1 message 0#usize

/-- [chain_locked::held::ranks]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.ranks_loop.body
  (strikes : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize strikes i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 256#u64 * i2
    let i4 ← lift (UScalar.cast .U64 i)
    let i5 ← i3 + i4
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [chain_locked::held::ranks]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.ranks_loop
  (iter : core.ops.range.Range Std.Usize) (strikes : Slice Std.U32)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => held.ranks_loop.body strikes iter1 out1)
    (iter, out)

/-- [chain_locked::held::ranks]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.ranks (strikes : Slice Std.U32) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len strikes
  held.ranks_loop { start := 0#usize, «end» := i } strikes (alloc.vec.Vec.new
    Std.U64)

/-- [chain_locked::held::order]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.order_loop.body
  (ranked : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        ranked k
    let i1 ← i % 256#u64
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← i2 + 1#usize
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [chain_locked::held::order]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.order_loop
  (iter : core.ops.range.Range Std.Usize) (ranked : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => held.order_loop.body ranked iter1 out1)
    (iter, out)

/-- [chain_locked::held::order]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.order
  (strikes : Slice Std.U32) : Result (alloc.vec.Vec Std.Usize) := do
  let ranked ← held.ranks strikes
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut ranked)
  let s1 ← core.slice.Slice.sort_unstable core.cmp.OrdU64 s
  let ranked1 := deref_mut_back s1
  let i := alloc.vec.Vec.len ranked1
  held.order_loop { start := 0#usize, «end» := i } ranked1 (alloc.vec.Vec.new
    Std.Usize)

/-- [chain_locked::held::strike]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.strike_loop.body
  (parties : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (strikes : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done strikes)
  | some k =>
    let i ← Slice.index_usize parties k
    let i1 ← i - 1#usize
    let i2 ← Slice.index_usize strikes i1
    let i3 ← lift (core.num.U32.saturating_add i2 1#u32)
    let i4 ← Slice.index_usize parties k
    let i5 ← i4 - 1#usize
    let s ← Slice.update strikes i5 i3
    ok (cont (iter1, s))

/-- [chain_locked::held::strike]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.strike_loop
  (iter : core.ops.range.Range Std.Usize) (strikes : Slice Std.U32)
  (parties : Slice Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, strikes1) => held.strike_loop.body parties iter1 strikes1)
    (iter, strikes)

/-- [chain_locked::held::strike]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.strike
  (strikes : Slice Std.U32) (parties : Slice Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len parties
  held.strike_loop { start := 0#usize, «end» := i } strikes parties

/-- [chain_locked::held::is]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.is
  (done1 : Option forms.Certificate) (certificate : forms.Certificate) :
  Result Bool
  := do
  match done1 with
  | none => ok false
  | some done2 =>
    forms.Certificate.Insts.CoreCmpPartialEqCertificate.eq done2 certificate

/-- [chain_locked::held::put]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.put
  {H : Type} (extHostInst : ext.Host H) (host : H)
  (message : Option (alloc.vec.Vec Std.U8)) :
  Result H
  := do
  match message with
  | none => ok host
  | some message1 =>
    let s := alloc.vec.Vec.deref message1
    extHostInst.put host s

/-- [chain_locked::held::put_all]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.put_all_loop.body
  {H : Type} (extHostInst : ext.Host H) (held1 : Slice held.Gather)
  (iter : core.ops.range.Range Std.Usize) (host : H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × H) H)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done host)
  | some «at» =>
    let g ← Slice.index_usize held1 «at»
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice held.Kind)
        g.kinds 0#usize
    let host1 ← held.put extHostInst host k.unseen
    let g1 ← Slice.index_usize held1 «at»
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice held.Kind)
        g1.kinds 1#usize
    let host2 ← held.put extHostInst host1 k1.unseen
    ok (cont (iter1, host2))

/-- [chain_locked::held::put_all]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.put_all_loop
  {H : Type} (extHostInst : ext.Host H) (iter : core.ops.range.Range Std.Usize)
  (host : H) (held1 : Slice held.Gather) :
  Result H
  := do
  loop
    (fun (iter1, host1) => held.put_all_loop.body extHostInst held1 iter1
      host1)
    (iter, host)

/-- [chain_locked::held::put_all]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.put_all
  {H : Type} (extHostInst : ext.Host H) (host : H) (held1 : Slice held.Gather)
  :
  Result H
  := do
  let i := Slice.len held1
  held.put_all_loop extHostInst { start := 0#usize, «end» := i } host held1

/-- [chain_locked::held::handed]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.handed
  (kind : Std.Usize) (head : Slice Std.U8) (done1 : Option forms.Certificate) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← core.option.Option.as_ref done1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let certificate ← forms.Certificate.bytes val
    let i ← lift (UScalar.cast .U8 kind)
    let i1 ← 2#u8 * i
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) i1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out head
    let s := alloc.vec.Vec.deref certificate
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
    ok (some out2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [chain_locked::held::{chain_locked::held::State}::new]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.State.new (n : Std.Usize) : Result held.State := do
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U64 (alloc.vec.Vec
      held.Gather)
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  ok { gathers := bm, strikes := v }

/-- [chain_locked::held::{chain_locked::held::State}::room]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.State.room
  (self : held.State) (view : Std.U64) : Result (Bool × held.State) := do
  let i ←
    alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal
      self.gathers
  if i < held.VIEWS
  then ok (true, self)
  else
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U64)
        core.cmp.OrdU64 core.cmp.OrdU64 self.gathers view
    if b
    then ok (true, self)
    else
      let v ← maps.keys self.gathers
      let oldest ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v
          0#usize
      let bm ←
        if oldest < view
        then
          do
          let (_, bm1) ←
            alloc.collections.btree.map.BTreeMap.remove
              core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U64)
              core.cmp.OrdU64 core.cmp.OrdU64 self.gathers oldest
          ok bm1
        else ok self.gathers
      ok (decide (oldest < view), { self with gathers := bm })

/-- [chain_locked::held::{chain_locked::held::State}::gather]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.State.gather
  (self : held.State) (session1 : session.Session) (view : Std.U64)
  (message : Slice Std.U8) :
  Result ((Option ((alloc.vec.Vec held.Gather) × Std.Usize)) × held.State)
  := do
  let (b, self1) ← held.State.room self view
  if b
  then
    let (o, bm) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
        self1.gathers view
    let held1 ←
      core.option.Option.unwrap_or_default
        (alloc.vec.Vec.Insts.CoreDefaultDefault held.Gather) o
    let s := alloc.vec.Vec.deref held1
    let «at» ← held.place s message
    let i := alloc.vec.Vec.len held1
    if «at» = i
    then
      let i1 ← held.PROPOSALS - 1#usize
      let held2 ← alloc.vec.Vec.truncate Global held1 i1
      let at1 := alloc.vec.Vec.len held2
      let g ← held.Gather.new session1 message
      let held3 ← alloc.vec.Vec.push held2 g
      ok (some (held3, at1), { self1 with gathers := bm })
    else ok (some (held1, «at»), { self1 with gathers := bm })
  else ok (none, self1)

/-- [chain_locked::held::{chain_locked::held::State}::knows]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.State.knows
  (self : held.State) (view : Std.U64) (message : Slice Std.U8)
  (finalize : Bool) (certificate : forms.Certificate) :
  Result (Bool × held.State)
  := do
  let (o, bm) ←
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
      self.gathers view
  match o with
  | none => ok (false, { self with gathers := bm })
  | some held1 =>
    let s := alloc.vec.Vec.deref held1
    let «at» ← held.place s message
    let kind ← lift (core.convert.num.FromUsizeBool.from finalize)
    let i := alloc.vec.Vec.len held1
    let found : Bool ←
      if «at» < i
      then
        do
        let g ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            held.Gather) held1 «at»
        let k ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice held.Kind)
            g.kinds kind
        held.is k.done certificate
      else ok false
    let held2 ←
      if found
      then
        do
        let (g, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            held.Gather) held1 «at»
        let (k, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            held.Kind) g.kinds kind
        let v := index_mut_back1 { k with unseen := none }
        ok (index_mut_back { g with kinds := v })
      else ok held1
    let (_, bm1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 bm view held2
    ok (found, { self with gathers := bm1 })

/-- [chain_locked::held::{chain_locked::held::State}::again]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.State.again_loop.body
  {H : Type} (extHostInst : ext.Host H)
  (iter : alloc.collections.btree.map.Values Std.U64 (alloc.vec.Vec
  held.Gather)) (host : H) :
  Result (ControlFlow ((alloc.collections.btree.map.Values Std.U64
    (alloc.vec.Vec held.Gather)) × H) H)
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
      iter
  match o with
  | none => ok (done host)
  | some held1 =>
    let s := alloc.vec.Vec.deref held1
    let host1 ← held.put_all extHostInst host s
    ok (cont (iter1, host1))

/-- [chain_locked::held::{chain_locked::held::State}::again]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.State.again_loop
  {H : Type} (extHostInst : ext.Host H)
  (iter : alloc.collections.btree.map.Values Std.U64 (alloc.vec.Vec
  held.Gather)) (host : H) :
  Result H
  := do
  loop
    (fun (iter1, host1) => held.State.again_loop.body extHostInst iter1 host1)
    (iter, host)

/-- [chain_locked::held::{chain_locked::held::State}::again]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.State.again
  {H : Type} (extHostInst : ext.Host H) (self : held.State) (host : H) :
  Result H
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.values core.core.clone.CloneGlobal
      self.gathers
  held.State.again_loop extHostInst iter host

/-- [chain_locked::held::{chain_locked::held::State}::settle]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.State.settle
  {H : Type} (extHostInst : ext.Host H) (self : held.State) (host : H)
  (view : Std.U64) :
  Result (held.State × H)
  := do
  let bm ← maps.keep self.gathers view none
  let host1 ← extHostInst.settle host view
  ok ({ self with gathers := bm }, host1)

/-- [chain_locked::held::{chain_locked::held::Scope}::new]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.new
  (session1 : alloc.sync.Arc session.Session) (domain : Array Std.U8 48#usize)
  (epoch : Std.U64) (coins : zeroize.Zeroizing (Array Std.U8 32#usize))
  (forms1 : Bool) :
  Result (Option held.Scope)
  := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global session1
  let v ← session.note domain epoch
  let named ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8
      s.carded.terms.note v
  if named
  then ok (some { session := session1, domain, epoch, coins, forms := forms1 })
  else ok none

/-- [chain_locked::held::{chain_locked::held::Scope}::message]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.message
  (self : held.Scope) (p : chain_core.vote.Proposal) :
  Result (alloc.vec.Vec Std.U8)
  := do
  session.message self.domain p

/-- [chain_locked::held::{chain_locked::held::Scope}::covers]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.covers
  (self : held.Scope) (epoch : Std.U64) (view : Std.U64) : Result Bool := do
  if epoch = self.epoch
  then
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
    let r ← freshet.table.Terms.place s.carded.terms view
    core.result.Result.is_ok r
  else ok false

/-- [chain_locked::held::{chain_locked::held::Scope}::signed]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.signed
  {H : Type} (extHostInst : ext.Host H) (self : held.Scope)
  (gather : held.Gather) (strikes : Slice Std.U32) (host : H) (view : Std.U64)
  (order : Slice Std.Usize) :
  Result ((Option forms.Certificate) × held.Gather × (Slice Std.U32) × H)
  := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
  let o ← core.option.Option.as_ref s.table
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o1, host1) ← extHostInst.opened host view
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ←
        alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 val1.message
          gather.message
      if b
      then ok (none, gather, strikes, host1)
      else
        let t ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global val
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.coins
        let (o2, s1) ←
          freshet.finalization.Shares.assemble gather.shares t val1.opened a
            order
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (bytes1, missed) := val2
          let s2 := alloc.vec.Vec.deref missed
          let strikes1 ← held.strike strikes s2
          let s3 ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
          let v ← freshet.lock.Tally.false_rows s1.tally s3.setting
          let s4 := alloc.vec.Vec.deref v
          let strikes2 ← held.strike strikes1 s4
          let b1 ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from bytes1
          ok (some (forms.Certificate.Signed b1), { gather with shares := s1 },
            strikes2, host1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o3 ←
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              forms.Certificate residual
          ok (o3, { gather with shares := s1 }, strikes, host1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          forms.Certificate residual
      ok (o2, gather, strikes, host1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        forms.Certificate residual
    ok (o1, gather, strikes, host)

/-- [chain_locked::held::{chain_locked::held::Scope}::salted]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.salted
  {K : Type} {H : Type} (extKeysInst : ext.Keys K) (extHostInst : ext.Host H)
  (self : held.Scope) (gather : held.Gather) (strikes : Slice Std.U32)
  (keys : K) (host : H) (view : Std.U64) (order : Slice Std.Usize) :
  Result ((Option forms.Certificate) × held.Gather × (Slice Std.U32) × H)
  := do
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
  let (o, r) ← freshet.notarization.Rows.open gather.rows s.setting order
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (head, who) := val
    let v ← freshet.lock.Tally.false_rows r.tally s.setting
    let s1 := alloc.vec.Vec.deref v
    let strikes1 ← held.strike strikes s1
    let s2 := alloc.vec.Vec.deref who
    let v1 ← held.Gather.chosen { gather with rows := r } s2
    let s3 := alloc.vec.Vec.deref v1
    let o1 ← extKeysInst.list keys s3
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s4 := alloc.vec.Vec.deref head
      let s5 := alloc.vec.Vec.deref who
      let o2 ←
        held.Gather.fixed extKeysInst { gather with rows := r } keys 
          s.setting s4 s5
      match o2 with
      | none =>
        let host1 ← extHostInst.fault host
        ok (none, { gather with rows := r }, strikes1, host1)
      | some opened =>
        let s6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) head { start := 64#usize }
        let b ← bytes.bytes.Bytes.copy_from_slice s6
        let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 gather.message
        let host1 ←
          extHostInst.«open» host view { message := v2, head, opened }
        ok (some (forms.Certificate.Salted val1 b), { gather with rows := r },
          strikes1, host1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          forms.Certificate residual
      ok (o2, { gather with rows := r }, strikes1, host)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        forms.Certificate residual
    ok (o1, { gather with rows := r }, strikes, host)

/-- [chain_locked::held::{chain_locked::held::Scope}::opens]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.opens
  {K : Type} {H : Type} (extKeysInst : ext.Keys K) (extHostInst : ext.Host H)
  (self : held.Scope) (gather : held.Gather) (strikes : Slice Std.U32)
  (keys : K) (host : H) (view : Std.U64) (order : Slice Std.Usize)
  (kind : Std.Usize) :
  Result ((Option forms.Certificate) × held.Gather × (Slice Std.U32) × H)
  := do
  if kind = 0#usize
  then
    held.Scope.salted extKeysInst extHostInst self gather strikes keys host
      view order
  else held.Scope.signed extHostInst self gather strikes host view order

/-- [chain_locked::held::{chain_locked::held::Scope}::make]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.make
  {K : Type} {H : Type} (extKeysInst : ext.Keys K) (extHostInst : ext.Host H)
  (self : held.Scope) (gather : held.Gather) (strikes : Slice Std.U32)
  (keys : K) (host : H) (view : Std.U64) (head : Slice Std.U8)
  (order : Slice Std.Usize) (kind : Std.Usize) :
  Result (held.Gather × (Slice Std.U32) × H)
  := do
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice held.Kind)
      gather.kinds kind
  let b := core.option.Option.is_some k.done
  if b
  then ok (gather, strikes, host)
  else
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice held.Kind)
        gather.kinds kind
    let s := alloc.vec.Vec.deref k1.plain
    let o ← extKeysInst.list keys s
    let (gather1, strikes1, host1, done1) ←
      match o with
      | none =>
        do
        let (done2, gather2, strikes2, host2) ←
          held.Scope.opens extKeysInst extHostInst self gather strikes keys
            host view order kind
        ok (gather2, strikes2, host2, done2)
      | some list =>
        ok (gather, strikes, host, some (forms.Certificate.List list))
    let unseen ← held.handed kind head done1
    let host2 ← held.put extHostInst host1 unseen
    let (k2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice held.Kind)
        gather1.kinds kind
    let v := index_mut_back { k2 with done := done1 }
    let (k3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice held.Kind)
        v kind
    let v1 := index_mut_back1 { k3 with unseen }
    ok ({ gather1 with kinds := v1 }, strikes1, host2)

/-- [chain_locked::held::{chain_locked::held::Scope}::form]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.form
  {K : Type} {H : Type} (extKeysInst : ext.Keys K) (extHostInst : ext.Host H)
  (self : held.Scope) (state : held.State) (keys : K) (host : H)
  (view : Std.U64) (message : Slice Std.U8) (head : Slice Std.U8) :
  Result (held.State × H)
  := do
  if self.forms
  then
    let (o, bm) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64
        state.gathers view
    match o with
    | none => ok ({ state with gathers := bm }, host)
    | some held1 =>
      let s := alloc.vec.Vec.deref held1
      let «at» ← held.place s message
      let i := alloc.vec.Vec.len held1
      let (v, host1, held2, last) ←
        if «at» < i
        then
          do
          let s1 := alloc.vec.Vec.deref state.strikes
          let order ← held.order s1
          let (g, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              held.Gather) held1 «at»
          let (s2, deref_mut_back) ←
            lift (alloc.vec.Vec.deref_mut state.strikes)
          let s3 := alloc.vec.Vec.deref order
          let (g1, s4, host2) ←
            held.Scope.make extKeysInst extHostInst self g s2 keys host view
              head s3 0#usize
          let held3 := index_mut_back g1
          let (g2, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              held.Gather) held3 «at»
          let v1 := deref_mut_back s4
          let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
          let s6 := alloc.vec.Vec.deref order
          let (g3, s7, host3) ←
            held.Scope.make extKeysInst extHostInst self g2 s5 keys host2 view
              head s6 1#usize
          let held4 := index_mut_back1 g3
          let g4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              held.Gather) held4 «at»
          let k ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              held.Kind) g4.kinds 1#usize
          let last1 := core.option.Option.is_some k.done
          let v2 := deref_mut_back1 s7
          ok (v2, host3, held4, last1)
        else ok (state.strikes, host, held1, false)
      let (_, bm1) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          core.cmp.OrdU64 bm view held2
      if last
      then
        held.State.settle extHostInst { gathers := bm1, strikes := v } host1
          view
      else ok ({ gathers := bm1, strikes := v }, host1)
  else ok (state, host)

/-- [chain_locked::held::{chain_locked::held::Scope}::hold]: loop body 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop_body]
def _root_.chain_locked.held.Scope.hold_loop.body
  (a : alloc.sync.Arc session.Session) (finalize : Bool)
  (votes : Slice (Std.Usize × held.Held)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (invalid : alloc.vec.Vec Std.Usize)
  (held1 : alloc.vec.Vec held.Gather) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec held.Gather)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec held.Gather)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (invalid, held1))
  | some k =>
    let (g, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        held.Gather) held1 «at»
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let i ← lift (core.convert.num.FromUsizeBool.from finalize)
    let (i1, _) ← Slice.index_usize votes k
    let (_, h) ← Slice.index_usize votes k
    let (b, g1) ← held.Gather.add g s.setting i i1 h
    if b
    then
      let (i2, _) ← Slice.index_usize votes k
      let invalid1 ← alloc.vec.Vec.push invalid i2
      let held2 := index_mut_back g1
      ok (cont (iter1, invalid1, held2))
    else let held2 := index_mut_back g1
         ok (cont (iter1, invalid, held2))

/-- [chain_locked::held::{chain_locked::held::Scope}::hold]: loop 0:
    Source: 'locked/src/held.rs' -/
@[rust_loop]
def _root_.chain_locked.held.Scope.hold_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc session.Session)
  (finalize : Bool) (votes : Slice (Std.Usize × held.Held))
  (invalid : alloc.vec.Vec Std.Usize) (held1 : alloc.vec.Vec held.Gather)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec held.Gather))
  := do
  loop
    (fun (iter1, invalid1, held2) => held.Scope.hold_loop.body a finalize votes
      «at» iter1 invalid1 held2)
    (iter, invalid, held1)

/-- [chain_locked::held::{chain_locked::held::Scope}::hold]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.hold
  {K : Type} {H : Type} (extKeysInst : ext.Keys K) (extHostInst : ext.Host H)
  (self : held.Scope) (state : held.State) (keys : K) (host : H)
  (p : chain_core.vote.Proposal) (head : Slice Std.U8) (finalize : Bool)
  (votes : Slice (Std.Usize × held.Held)) :
  Result ((alloc.vec.Vec Std.Usize) × held.State × H)
  := do
  let message ← held.Scope.message self p
  let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
  let s1 := alloc.vec.Vec.deref message
  let (o, state1) ← held.State.gather state s p.view s1
  match o with
  | none => ok (alloc.vec.Vec.new Std.Usize, state1, host)
  | some p1 =>
    let (held1, «at») := p1
    let i := Slice.len votes
    let (invalid, held2) ←
      held.Scope.hold_loop { start := 0#usize, «end» := i } self.session
        finalize votes (alloc.vec.Vec.new Std.Usize) held1 «at»
    let (_, bm) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 state1.gathers p.view held2
    let s2 := alloc.vec.Vec.deref message
    let (state2, host1) ←
      held.Scope.form extKeysInst extHostInst self
        { state1 with gathers := bm } keys host p.view s2 head
    ok (invalid, state2, host1)

/-- [chain_locked::held::{chain_locked::held::Scope}::passed]:
    Source: 'locked/src/held.rs' -/
def _root_.chain_locked.held.Scope.passed
  {K : Type} {H : Type} (extKeysInst : ext.Keys K) (extHostInst : ext.Host H)
  (self : held.Scope) (state : held.State) (keys : K) (host : H)
  (p : chain_core.vote.Proposal) (head : Slice Std.U8) (finalize : Bool)
  (certificate : forms.Certificate)
  (opened : Option ((alloc.vec.Vec Std.U8) × freshet.notarization.Opened)) :
  Result (held.State × H)
  := do
  if self.forms
  then
    let message ← held.Scope.message self p
    let kind ← lift (core.convert.num.FromUsizeBool.from finalize)
    let (host1, p1) ←
      match opened with
      | none => ok (host, p)
      | some p2 =>
        do
        let (head1, opened1) := p2
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 message
        let host2 ←
          extHostInst.«open» host p.view
            { message := v, head := head1, opened := opened1 }
        ok (host2, p)
    let s ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.session
    let s1 := alloc.vec.Vec.deref message
    let (o, state1) ← held.State.gather state s p1.view s1
    let state2 ←
      match o with
      | none => ok state1
      | some p2 =>
        do
        let (held1, «at») := p2
        let g ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            held.Gather) held1 «at»
        let k ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice held.Kind)
            g.kinds kind
        let b := core.option.Option.is_none k.done
        let held2 ←
          if b
          then
            do
            let c ← forms.Certificate.Insts.CoreCloneClone.clone certificate
            let (g1, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                held.Gather) held1 «at»
            let (k1, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                held.Kind) g1.kinds kind
            let v := index_mut_back1 { k1 with done := (some c) }
            ok (index_mut_back { g1 with kinds := v })
          else ok held1
        let (g1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            held.Gather) held2 «at»
        let (k1, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            held.Kind) g1.kinds kind
        let v := index_mut_back1 { k1 with unseen := none }
        let held3 := index_mut_back { g1 with kinds := v }
        let (_, bm) ←
          alloc.collections.btree.map.BTreeMap.insert
            core.core.clone.CloneGlobal core.cmp.OrdU64 state1.gathers 
            p1.view held3
        ok { state1 with gathers := bm }
    if finalize
    then held.State.settle extHostInst state2 host1 p1.view
    else
      let s2 := alloc.vec.Vec.deref message
      held.Scope.form extKeysInst extHostInst self state2 keys host1 
        p1.view s2 head
  else ok (state, host)

end chain_locked
