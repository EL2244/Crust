-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
import Rust.SeedEngineFirm.Funs.BundleFirm
import Rust.SeedEngineFirm.Funs.Firm
import Rust.SeedEngineFirm.Funs.FirmTally
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.SliceDefault
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- Trait implementation: [seed_engine::relay::firm::{impl core::default::Default for seed_engine::relay::firm::Desk}]
    Source: 'seed-engine/src/relay/firm.rs' -/
@[reducible]
def _root_.seed_engine.relay.firm.Desk.Insts.CoreDefaultDefault : core.default.Default
  relay.firm.Desk := {
  default := relay.firm.Desk.Insts.CoreDefaultDefault.default
}

/-- [seed_engine::relay::firm::named]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.named
  (bad : Std.U32) : Result (core.result.Result Unit firm.Fault) := do
  if bad = 0#u32
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (firm.Fault.Named bad))

/-- [seed_engine::relay::firm::append]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.append_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some v =>
    let (v1, index_mut_back) ← Slice.index_mut_usize replies v
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 bytes
    let s := index_mut_back v2
    ok (cont (iter1, s))

/-- [seed_engine::relay::firm::append]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.append_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (bytes : Slice Std.U8) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => relay.firm.append_loop.body bytes iter1 replies1)
    (iter, replies)

/-- [seed_engine::relay::firm::append]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.append
  (replies : Slice (alloc.vec.Vec Std.U8)) (bytes : Slice Std.U8) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len replies
  relay.firm.append_loop { start := 0#usize, «end» := i } replies bytes

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::lacks]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.lacks
  (self : relay.Relay) (r : Std.Usize) : Result Bool := do
  let more ← program.firm.Plan.appended self.plan r
  if more > 0#usize
  then let i := alloc.vec.Vec.len self.desk.appended
       ok (more != i)
  else ok false

/-- [seed_engine::relay::firm::added]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.added
  (plan : program.Plan) (load : program.firm.Load) :
  Result (Option Std.Usize)
  := do
  match load.carry with
  | program.firm.Carry.Packed _ => ok none
  | program.firm.Carry.Plain place =>
    if plan.run
    then
      let b ←
        core.cmp.PartialEq.ne.trait_default
          program.Ring.Insts.CoreCmpPartialEqRing load.ring program.Ring.Bit
      if b
      then ok (some place)
      else ok none
    else ok (some place)
  | program.firm.Carry.Bare _ => ok none
  | program.firm.Carry.List place => ok (some place)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::elements]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.elements_loop.body
  (p : program.Plan) (v : alloc.vec.Vec Std.Usize) (load : program.firm.Load)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.Usize)
  (sent : alloc.vec.Vec store.Data) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize) ×
    (alloc.vec.Vec store.Data) × Std.U32) ((Slice Std.Usize) × (alloc.vec.Vec
    store.Data) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», sent, bad))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i1 ← load.senders >>> i
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then
      let v1 ← Slice.index_usize messages j
      let i3 ← Slice.index_usize «at» j
      let i4 ← Slice.index_usize «at» j
      let i5 ← i4 + load.bytes
      let part ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v1 { start := i3, «end» := i5 }
      let i6 ← Slice.index_usize «at» j
      let i7 ← i6 + load.bytes
      let (_, index_mut_back) ← Slice.index_mut_usize «at» j
      let r ← bundle.firm.take p.terms load part
      match r with
      | core.result.Result.Ok x =>
        let sent1 ← alloc.vec.Vec.push sent x
        let s := index_mut_back i7
        ok (cont (iter1, s, sent1, bad))
      | core.result.Result.Err _ =>
        let i8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v j
        let i9 ← 1#u32 <<< i8
        let bad1 ← lift (bad ||| i9)
        let s := index_mut_back i7
        ok (cont (iter1, s, sent, bad1))
    else ok (cont (iter1, «at», sent, bad))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::elements]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.elements_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (load : program.firm.Load)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Slice Std.Usize)
  (sent : alloc.vec.Vec store.Data) (bad : Std.U32) :
  Result ((Slice Std.Usize) × (alloc.vec.Vec store.Data) × Std.U32)
  := do
  loop
    (fun (iter1, at1, sent1, bad1) => relay.firm.Relay.elements_loop.body p v
      load messages iter1 at1 sent1 bad1)
    (iter, «at», sent, bad)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::elements]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.elements
  (self : relay.Relay) (load : program.firm.Load)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Slice Std.Usize) :
  Result (((alloc.vec.Vec store.Data) × Std.U32) × (Slice Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.targets
  let (at1, sent, bad) ←
    relay.firm.Relay.elements_loop { start := 0#usize, «end» := i } self.plan
      self.targets load messages «at» (alloc.vec.Vec.new store.Data) 0#u32
  ok ((sent, bad), at1)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::summed]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.summed_loop.body
  (v : alloc.vec.Vec Std.Usize) (r : program.Ring) (i : Std.U32)
  (i1 : Std.Usize) (count : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.Usize)
  (sum : relay.Sum) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize) ×
    relay.Sum × Std.U32) ((Slice Std.Usize) × relay.Sum × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», sum, bad))
  | some j =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i3 ← i >>> i2
    let i4 ← lift (i3 &&& 1#u32)
    if i4 = 1#u32
    then
      let v1 ← Slice.index_usize messages j
      let i5 ← Slice.index_usize «at» j
      let i6 ← Slice.index_usize «at» j
      let i7 ← i6 + i1
      let part ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          v1 { start := i5, «end» := i7 }
      let i8 ← Slice.index_usize «at» j
      let i9 ← i8 + i1
      let s ← Slice.update «at» j i9
      let (r1, sum1) ← relay.Sum.add sum r count part
      let b ← core.result.Result.is_err r1
      let i10 ← lift (UScalar.cast_fromBool .U32 b)
      let i11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          j
      let i12 ← i10 <<< i11
      let bad1 ← lift (bad ||| i12)
      ok (cont (iter1, s, sum1, bad1))
    else ok (cont (iter1, «at», sum, bad))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::summed]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.summed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (r : program.Ring) (i : Std.U32) (i1 : Std.Usize) (count : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Slice Std.Usize)
  (sum : relay.Sum) (bad : Std.U32) :
  Result ((Slice Std.Usize) × relay.Sum × Std.U32)
  := do
  loop
    (fun (iter1, at1, sum1, bad1) => relay.firm.Relay.summed_loop.body v r i i1
      count messages iter1 at1 sum1 bad1)
    (iter, «at», sum, bad)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::summed]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.summed
  (self : relay.Relay) (load : program.firm.Load) (count : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Slice Std.Usize) :
  Result (((alloc.vec.Vec Std.U8) × Std.U32) × (Slice Std.Usize))
  := do
  let sum ← relay.Sum.new load.ring count
  let i := alloc.vec.Vec.len self.targets
  let (at1, sum1, bad) ←
    relay.firm.Relay.summed_loop { start := 0#usize, «end» := i } self.targets
      load.ring load.senders load.bytes count messages «at» sum 0#u32
  let v ← relay.Sum.encode sum1 load.ring
  ok ((v, bad), at1)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::show]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.show_loop.body
  (opened : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (shown : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) ×
    (Slice (alloc.vec.Vec Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, opened1) ← alloc.vec.Vec.pop Global opened
  match o with
  | none => ok (done shown)
  | some p =>
    let (place, bytes) := p
    let (v, index_mut_back) ← Slice.index_mut_usize shown place
    let shown1 := index_mut_back v
    let s ← Slice.update shown1 place bytes
    ok (cont (opened1, s))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::show]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.show_loop
  (opened : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (shown : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (opened1, shown1) => relay.firm.Relay.show_loop.body opened1 shown1)
    (opened, shown)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::show]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.show
  (self : relay.Relay) (p : (program.firm.Load × Std.U32))
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Slice Std.Usize)
  (shown : Slice (alloc.vec.Vec Std.U8)) :
  Result (Std.U32 × (Slice Std.Usize) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (load, bad) := p
  let o ← relay.firm.added self.plan load
  match o with
  | none =>
    let ((sent, more), at1) ← relay.firm.Relay.elements self load messages «at»
    let i ← lift (bad ||| more)
    if i = 0#u32
    then
      let s := alloc.vec.Vec.deref sent
      let opened ← bundle.firm.open self.plan load s
      let shown1 ← relay.firm.Relay.show_loop opened shown
      let i1 ← lift (bad ||| more)
      ok (i1, at1, shown1)
    else let i1 ← lift (bad ||| more)
         ok (i1, at1, shown)
  | some place =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps place
    let ((sum, more), at1) ←
      relay.firm.Relay.summed self load s.count messages «at»
    let (v, index_mut_back) ← Slice.index_mut_usize shown place
    let shown1 := index_mut_back v
    let shown2 ← Slice.update shown1 place sum
    let i ← lift (bad ||| more)
    ok (i, at1, shown2)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::show_all]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.show_all_loop.body
  (self : relay.Relay) (loads : Slice program.firm.Load)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.Usize)
  (shown : Slice (alloc.vec.Vec Std.U8)) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize) ×
    (Slice (alloc.vec.Vec Std.U8)) × Std.U32) (Std.U32 × (Slice Std.Usize) ×
    (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bad, «at», shown))
  | some i =>
    let l ← Slice.index_usize loads i
    let (bad1, at1, shown1) ←
      relay.firm.Relay.show self (l, bad) messages «at» shown
    ok (cont (iter1, at1, shown1, bad1))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::show_all]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.show_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (loads : Slice program.firm.Load) (messages : Slice (alloc.vec.Vec Std.U8))
  («at» : Slice Std.Usize) (shown : Slice (alloc.vec.Vec Std.U8))
  (bad : Std.U32) :
  Result (Std.U32 × (Slice Std.Usize) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, at1, shown1, bad1) => relay.firm.Relay.show_all_loop.body self
      loads messages iter1 at1 shown1 bad1)
    (iter, «at», shown, bad)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::show_all]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.show_all
  (self : relay.Relay) (loads : Slice program.firm.Load)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Slice Std.Usize)
  (shown : Slice (alloc.vec.Vec Std.U8)) :
  Result (Std.U32 × (Slice Std.Usize) × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len loads
  relay.firm.Relay.show_all_loop { start := 0#usize, «end» := i } self loads
    messages «at» shown 0#u32

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::missized]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.missized_loop.body
  (p : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (loads : Slice program.firm.Load) (tail : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let i := Slice.len loads
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i2 ← program.firm.Plan.load_at p loads i i1
    let len ← i2 + tail
    let v1 ← Slice.index_usize messages j
    let i3 := alloc.vec.Vec.len v1
    let i4 ← lift (UScalar.cast_fromBool .U32 (i3 != len))
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i6 ← i4 <<< i5
    let bad1 ← lift (bad ||| i6)
    ok (cont (iter1, bad1))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::missized]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.missized_loop
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (loads : Slice program.firm.Load)
  (tail : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8)) (bad : Std.U32)
  :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => relay.firm.Relay.missized_loop.body p v loads tail
      messages iter1 bad1)
    (iter, bad)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::missized]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.missized
  (self : relay.Relay) (loads : Slice program.firm.Load) (tail : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.U32
  := do
  let i := alloc.vec.Vec.len self.targets
  relay.firm.Relay.missized_loop { start := 0#usize, «end» := i } self.plan
    self.targets loads tail messages 0#u32

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::shown]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.shown
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.Usize)) firm.Fault)
  := do
  let loads ← program.firm.Plan.loads self.plan self.next
  let (tail, _) ← program.firm.Plan.tails self.plan self.next
  let b ← relay.firm.Relay.lacks self self.next
  if b
  then ok (core.result.Result.Err firm.Fault.Order)
  else
    let s := alloc.vec.Vec.deref loads
    let i ← relay.firm.Relay.missized self s tail messages
    let r ← relay.firm.named i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := alloc.vec.Vec.len self.targets
      let «at» ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i1
      let i2 := alloc.vec.Vec.len self.plan.steps
      let shown ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) i2
      let s1 := alloc.vec.Vec.deref loads
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «at»)
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut shown)
      let (i3, s4, s5) ← relay.firm.Relay.show_all self s1 messages s2 s3
      let r1 ← relay.firm.named i3
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let shown1 := deref_mut_back1 s5
        let at1 := deref_mut_back s4
        ok (core.result.Result.Ok (shown1, at1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.Usize))
          (core.convert.FromSame firm.Fault) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.Usize))
        (core.convert.FromSame firm.Fault) residual

/-- [seed_engine::relay::firm::others]: loop body 1:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.others_loop0_loop0.body
  (parts : Slice (alloc.vec.Vec Std.U8)) (v : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != v
    then
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) out v
      let v2 ← Slice.index_usize parts j
      let s := alloc.vec.Vec.deref v2
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
      let out1 := index_mut_back v3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::relay::firm::others]: loop 1:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.others_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => relay.firm.others_loop0_loop0.body parts v iter1
      out1)
    (iter, out)

/-- [seed_engine::relay::firm::others]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.others_loop0.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let i := Slice.len parts
    let out1 ←
      relay.firm.others_loop0_loop0 { start := 0#usize, «end» := i } parts out
        v
    ok (cont (iter1, out1))

/-- [seed_engine::relay::firm::others]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.others_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => relay.firm.others_loop0.body parts iter1 out1)
    (iter, out)

/-- [seed_engine::relay::firm::others]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.others
  (parts : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len parts
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) i
  let i1 := Slice.len parts
  relay.firm.others_loop0 { start := 0#usize, «end» := i1 } parts out

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::listed]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.listed_loop.body
  (self : relay.Relay) (rings : Slice program.Ring)
  (tails : Slice (alloc.vec.Vec Std.U8)) (name1 : Array Std.U8 64#usize)
  (view : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) (relay.Relay
    × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, bad))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.targets j
    let v ← Slice.index_usize tails j
    let s := alloc.vec.Vec.deref v
    let a ← firm.tally.commit name1 view i s
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.desk.commits j
    let opens ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a1
    let b : Bool ←
      if opens
      then
        do
        let v1 ← Slice.index_usize tails j
        let s1 := alloc.vec.Vec.deref v1
        let r ← firm.tally.elements rings s1
        core.result.Result.is_ok r
      else ok false
    let i1 ← lift (UScalar.cast_fromBool .U32 (¬ b))
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.targets j
    let i3 ← i1 <<< i2
    let bad1 ← lift (bad ||| i3)
    ok (cont (iter1, bad1))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::listed]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.listed_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (rings : Slice program.Ring) (tails : Slice (alloc.vec.Vec Std.U8))
  (name1 : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  (bad : Std.U32) :
  Result (relay.Relay × Std.U32)
  := do
  loop
    (fun (iter1, bad1) => relay.firm.Relay.listed_loop.body self rings tails
      name1 view iter1 bad1)
    (iter, bad)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::listed]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.listed
  (self : relay.Relay)
  (p : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)))
  (rings : Slice program.Ring) (tails : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit firm.Fault) × relay.Relay)
  := do
  let (name1, view) := p
  let i := Slice.len tails
  let (self1, bad) ←
    relay.firm.Relay.listed_loop { start := 0#usize, «end» := i } self rings
      tails name1 view 0#u32
  let r ← relay.firm.named bad
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← firm.tally.cancels rings tails
    match r1 with
    | core.result.Result.Ok b =>
      if b
      then
        ok (core.result.Result.Ok (),
          { self1 with desk := { self1.desk with passed := (some true) } })
      else
        ok (core.result.Result.Ok (),
          { self1 with desk := { self1.desk with passed := (some false) } })
    | core.result.Result.Err _ =>
      ok (core.result.Result.Ok (),
        { self1 with desk := { self1.desk with passed := (some false) } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame firm.Fault) residual
    ok (r1, self1)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::lists]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.lists_loop.body
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some v =>
    let (v1, index_mut_back) ← Slice.index_mut_usize replies v
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) lists v
    let s := alloc.vec.Vec.deref v2
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    let s1 := index_mut_back v3
    ok (cont (iter1, s1))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::lists]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.lists_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => relay.firm.Relay.lists_loop.body lists iter1
      replies1)
    (iter, replies)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::lists]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.lists
  (self : relay.Relay) (p : (Std.Usize × Std.Usize))
  (tails : Slice (alloc.vec.Vec Std.U8))
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit firm.Fault) × relay.Relay × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let (r, check1) := p
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.desk.views 0#usize
  let s ← program.firm.Plan.tallies self.plan
  let t ← Slice.index_usize s check1
  let name1 ← firm.tally.name a t.name check1
  let i ← r - 2#usize
  let view ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.desk.views i
  let v ← program.firm.Plan.rings_of self.plan check1
  let s1 := alloc.vec.Vec.deref v
  let (r1, self1) ← relay.firm.Relay.listed self (name1, view) s1 tails
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let lists ← relay.firm.others tails
    let b ← program.firm.Plan.is_audit self1.plan
    let i1 ← if b
             then ok 0#usize
             else ok (Slice.len replies)
    let replies1 ←
      relay.firm.Relay.lists_loop { start := 0#usize, «end» := i1 } replies
        lists
    ok (core.result.Result.Ok (), self1, replies1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame firm.Fault) residual
    ok (r2, self1, replies)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::pass]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.pass_loop.body
  (v : alloc.vec.Vec Std.Usize) (shown : Slice Std.U8) (step : program.Step)
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done replies)
  | some v1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        v1
    let i1 ← program.Step.replied step i
    if i1 > 0#usize
    then
      let (v2, index_mut_back) ← Slice.index_mut_usize replies v1
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 shown
      let s := index_mut_back v3
      ok (cont (iter1, s))
    else ok (cont (iter1, replies))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::pass]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.pass_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (shown : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (step : program.Step) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, replies1) => relay.firm.Relay.pass_loop.body v shown step
      iter1 replies1)
    (iter, replies)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::pass]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.pass
  (self : relay.Relay) (place : Std.Usize) (shown : Slice Std.U8)
  (chain : mldsa.keccak.Xof) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (relay.Relay × mldsa.keccak.Xof × (Slice (alloc.vec.Vec Std.U8)))
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let chain1 ← mldsa.keccak.Xof.absorb chain shown
  let i := Slice.len replies
  let replies1 ←
    relay.firm.Relay.pass_loop { start := 0#usize, «end» := i } self.targets
      shown replies step
  let r ← store.Data.decode step.ring step.count shown
  match r with
  | core.result.Result.Ok data =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.publics)
    let s1 ← relay.keep s step.public data
    let v := deref_mut_back s1
    ok ({ self with publics := v }, chain1, replies1)
  | core.result.Result.Err _ => ok (self, chain1, replies1)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::rooted]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.rooted_loop.body
  (tails : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) v j
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let v1 ← Slice.index_usize tails j
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let v2 := index_mut_back a1
    ok (cont (iter1, v2))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::rooted]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.rooted_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (tails : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, v1) => relay.firm.Relay.rooted_loop.body tails iter1 v1)
    (iter, v)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::rooted]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.rooted
  (self : relay.Relay) (name1 : Array Std.U8 64#usize)
  (tails : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Array Std.U8 64#usize) × relay.Relay)
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len tails
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let i1 := Slice.len tails
  let v1 ←
    relay.firm.Relay.rooted_loop { start := 0#usize, «end» := i1 } v tails
  let s := alloc.vec.Vec.deref v1
  let a1 ← firm.tally.root name1 self.g s
  ok (a1, { self with desk := { self.desk with commits := v1 } })

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::places_firm]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.places_firm_loop0.body
  (p : program.Plan) (v : alloc.vec.Vec Std.Usize) (r : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (tails : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (replies, tails))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i1 ← program.Plan.replied p r i
    let v1 := alloc.vec.Vec.with_capacity Std.U8 i1
    let replies1 ← alloc.vec.Vec.push replies v1
    let v2 ← Slice.index_usize messages j
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        «at» j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v2 { start := i2 }
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let tails1 ← alloc.vec.Vec.push tails v3
    ok (cont (iter1, replies1, tails1))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::places_firm]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.places_firm_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (r : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : alloc.vec.Vec Std.Usize)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (tails : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, replies1, tails1) => relay.firm.Relay.places_firm_loop0.body p
      v r messages «at» iter1 replies1 tails1)
    (iter, replies, tails)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::places_firm]: loop body 1:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.places_firm_loop1.body
  (r : Std.Usize) (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (chain : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relay.Relay ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × mldsa.keccak.Xof) (relay.Relay ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, replies, chain))
  | some i =>
    let i1 ← r - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.plan.rounds i1
    let place ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) shown place
    let s := alloc.vec.Vec.deref v1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut replies)
    let (self1, chain1, s2) ← relay.firm.Relay.pass self place s chain s1
    let replies1 := deref_mut_back s2
    ok (cont (iter1, self1, replies1, chain1))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::places_firm]: loop 1:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.places_firm_loop1
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay) (r : Std.Usize)
  (shown : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (chain : mldsa.keccak.Xof) :
  Result (relay.Relay × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, self1, replies1, chain1) =>
      relay.firm.Relay.places_firm_loop1.body r shown iter1 self1 replies1
      chain1)
    (iter, self, replies, chain)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::places_firm]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.places_firm
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    firm.Fault) × relay.Relay)
  := do
  let t := alloc.vec.Vec.len self.targets
  let r ← relay.firm.Relay.shown self messages
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (shown, «at») := val
    let replies := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) t
    let chain ← hash.chain self.next self.g
    let (replies1, tails) ←
      relay.firm.Relay.places_firm_loop0 { start := 0#usize, «end» := t }
        self.plan self.targets self.next messages «at» replies
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    let i ← self.next - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.plan.rounds i
    let i1 := alloc.vec.Vec.len v
    let (self1, replies2, chain1) ←
      relay.firm.Relay.places_firm_loop1 { start := 0#usize, «end» := i1 } self
        self.next shown replies1 chain
    let more ← program.firm.Plan.appended self1.plan self.next
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        self1.desk.appended { «end» := more }
    let chain2 ← mldsa.keccak.Xof.absorb chain1 s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut replies2)
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        self1.desk.appended { «end» := more }
    let s3 ← relay.firm.append s1 s2
    let v1 ←
      alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec core.clone.CloneU8)
        messages
    let v2 ← alloc.vec.Vec.push self1.desk.log v1
    let o ← program.firm.Plan.commit_in self1.plan self.next
    let (self2, replies3) ←
      match o with
      | none =>
        let replies4 := deref_mut_back s3
        ok ({ self1 with desk := { self1.desk with log := v2 } }, replies4)
      | some check1 =>
        do
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) self1.desk.views 0#usize
        let s4 ← program.firm.Plan.tallies self1.plan
        let t1 ← Slice.index_usize s4 check1
        let name1 ← firm.tally.name a t1.name check1
        let replies4 := deref_mut_back s3
        let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut replies4)
        let s6 := alloc.vec.Vec.deref tails
        let (a1, self3) ←
          relay.firm.Relay.rooted
            { self1 with desk := { self1.desk with log := v2 } } name1 s6
        let s7 ← lift (Array.to_slice a1)
        let s8 ← relay.firm.append s5 s7
        let replies5 := deref_mut_back1 s8
        ok (self3, replies5)
    let (a, _) ← hash.close chain2
    let v3 ← alloc.vec.Vec.push self2.desk.views a
    let o1 ← program.firm.Plan.reveal_in self2.plan self.next
    match o1 with
    | none =>
      ok (core.result.Result.Ok replies3,
        { self2 with g := a, desk := { self2.desk with views := v3 } })
    | some check1 =>
      let s4 := alloc.vec.Vec.deref tails
      let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut replies3)
      let (r1, self3, s6) ←
        relay.firm.Relay.lists
          { self2 with g := a, desk := { self2.desk with views := v3 } }
          (self.next, check1) s4 s5
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let replies4 := deref_mut_back1 s6
        ok (core.result.Result.Ok replies4, self3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            firm.Fault) residual
        ok (r2, self3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        firm.Fault) residual
    ok (r1, self)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::sized]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.sized_loop.body
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    let i1 ← lift (UScalar.cast_fromBool .U32 (i != len))
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.targets j
    let i3 ← i1 <<< i2
    let bad1 ← lift (bad ||| i3)
    ok (cont (iter1, bad1))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::sized]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.sized_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => relay.firm.Relay.sized_loop.body self messages len
      iter1 bad1)
    (iter, bad)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::sized]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.sized
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) :
  Result (core.result.Result Unit firm.Fault)
  := do
  let i := Slice.len messages
  let bad ←
    relay.firm.Relay.sized_loop { start := 0#usize, «end» := i } self messages
      len 0#u32
  relay.firm.named bad

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::locks]: loop body 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.relay.firm.Relay.locks_loop.body
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) (relay.Relay
    × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, bad))
  | some j =>
    let s ← program.firm.Plan.locks self.plan
    let p ← Slice.index_usize s j
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps p
    match s1.public with
    | none => ok (cont (iter1, bad))
    | some note =>
      let bytes := alloc.vec.Vec.with_capacity Std.U8 64#usize
      let d ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
          self.publics note
      let s2 ← store.Data.words d
      let bytes1 ← wire.put_bits bytes s2 512#usize
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) self.desk.views 0#usize
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.targets j
      let v ← Slice.index_usize messages j
      let s3 := alloc.vec.Vec.deref v
      let a1 ← firm.tally.lock a i s3
      let opens ←
        alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq Global
          core.cmp.PartialEqU8 bytes1 a1
      let i1 ← lift (UScalar.cast_fromBool .U32 (¬ opens))
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.targets j
      let i3 ← i1 <<< i2
      let bad1 ← lift (bad ||| i3)
      ok (cont (iter1, bad1))

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::locks]: loop 0:
    Source: 'seed-engine/src/relay/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.relay.firm.Relay.locks_loop
  (iter : core.ops.range.Range Std.Usize) (self : relay.Relay)
  (messages : Slice (alloc.vec.Vec Std.U8)) (bad : Std.U32) :
  Result (relay.Relay × Std.U32)
  := do
  loop
    (fun (iter1, bad1) => relay.firm.Relay.locks_loop.body self messages iter1
      bad1)
    (iter, bad)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::locks]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.locks
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    firm.Fault) × relay.Relay)
  := do
  let r ← relay.firm.Relay.sized self messages 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len messages
    let (self1, bad) ←
      relay.firm.Relay.locks_loop { start := 0#usize, «end» := i } self
        messages 0#u32
    let r1 ← relay.firm.named bad
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ← relay.firm.others messages
      ok (core.result.Result.Ok v, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          firm.Fault) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        firm.Fault) residual
    ok (r1, self)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::join]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.join
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    firm.Fault) × relay.Relay)
  := do
  let name1 ← firm.tally.name self.g 0#usize firm.tally.JOIN
  let r ← relay.firm.Relay.sized self messages 64#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← alloc.vec.Vec.is_empty Global self.desk.commits
    if b
    then
      let (a, self1) ← relay.firm.Relay.rooted self name1 messages
      let s ← lift (Array.to_slice a)
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let i := Slice.len messages
      let v1 ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v
          i
      ok (core.result.Result.Ok v1, self1)
    else
      let v ←
        alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec
          core.clone.CloneU8) messages
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U8))) self.desk.log 0#usize
      let v1 := index_mut_back v
      let s ← lift (Array.to_slice (Array.make 1#usize [ program.Ring.K ]))
      let (r1, self1) ←
        relay.firm.Relay.listed
          { self with desk := { self.desk with log := v1 } } (name1, 
          self.g) s messages
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v2 ← relay.firm.others messages
        ok (core.result.Result.Ok v2, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            firm.Fault) residual
        ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        firm.Fault) residual
    ok (r1, self)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::round_firm]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.round_firm
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    firm.Fault) × relay.Relay)
  := do
  let i ← program.Plan.impl.rounds self.plan
  let «end» ← i + 1#usize
  let b ← program.firm.Plan.is_firm self.plan
  if b
  then
    let i1 := Slice.len messages
    let i2 := alloc.vec.Vec.len self.targets
    if i1 != i2
    then ok (core.result.Result.Err firm.Fault.Order, self)
    else
      let i3 ← lift (UScalar.cast_fromBool .Usize self.plan.run)
      let i4 ← «end» - i3
      if self.next > i4
      then ok (core.result.Result.Err firm.Fault.Order, self)
      else
        let b1 ← alloc.vec.Vec.is_empty Global self.desk.views
        let (v, v1) ←
          if b1
          then
            do
            let v2 ← alloc.vec.Vec.push self.desk.views self.g
            let v3 ←
              alloc.vec.Vec.push self.desk.log (alloc.vec.Vec.new
                (alloc.vec.Vec Std.U8))
            ok (v2, v3)
          else ok (self.desk.views, self.desk.log)
        let first ← alloc.vec.Vec.is_empty Global self.desk.commits
        let (self1, joins, out) ←
          if self.next = 0#usize
          then
            do
            let (out1, self2) ←
              relay.firm.Relay.join
                {
                  self
                    with
                    desk :=
                      { self.desk with views := v, log := v1, passed := none }
                } messages
            ok (self2, true, out1)
          else
            do
            let (r, r1) ←
              if self.next < «end»
              then
                do
                let (out1, self2) ←
                  relay.firm.Relay.places_firm
                    {
                      self
                        with
                        desk :=
                          {
                            self.desk
                              with
                              views := v, log := v1, passed := none
                          }
                    } messages
                ok (self2, out1)
              else
                do
                let (out1, self2) ←
                  relay.firm.Relay.locks
                    {
                      self
                        with
                        desk :=
                          {
                            self.desk
                              with
                              views := v, log := v1, passed := none
                          }
                    } messages
                ok (self2, out1)
            ok (r, false, r1)
        let first1 ← if joins
                     then ok first
                     else ok false
        let i5 ← lift (UScalar.cast_fromBool .Usize (¬ first1))
        let i6 ← self1.next + i5
        let b2 ← core.result.Result.is_err out
        if b2
        then ok (out, { self1 with next := core.num.Usize.MAX })
        else
          let b3 ←
            core.option.Option.Insts.CoreCmpPartialEqOption.eq
              core.cmp.PartialEqBool self1.desk.passed (some false)
          if b3
          then ok (out, { self1 with next := core.num.Usize.MAX })
          else ok (out, { self1 with next := i6 })
  else ok (core.result.Result.Err firm.Fault.Order, self)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::round_with]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.round_with
  (self : relay.Relay) (messages : Slice (alloc.vec.Vec Std.U8))
  (bytes : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    firm.Fault) × relay.Relay)
  := do
  let b ← core.slice.Slice.is_empty bytes
  if b
  then ok (core.result.Result.Err firm.Fault.Order, self)
  else
    let i := Slice.len bytes
    let i1 ← program.firm.Plan.appended self.plan self.next
    if i != i1
    then ok (core.result.Result.Err firm.Fault.Order, self)
    else
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes
      relay.firm.Relay.round_firm
        { self with desk := { self.desk with appended := v } } messages

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::appended]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.appended
  (self : relay.Relay) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.desk.appended)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::give_public]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.give_public
  (self : relay.Relay) (p : program.Public) (bits : alloc.vec.Vec Std.U64) :
  Result relay.Relay
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  massert s.given
  let i := alloc.vec.Vec.len bits
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  let i1 ← core.num.Usize.div_ceil s1.count 64#usize
  massert (i = i1)
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  let d ← firm.cleared bits s2.count
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.publics p
  let v := index_mut_back d
  ok { self with publics := v }

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::give_picks]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.give_picks
  (self : relay.Relay) (p : program.Picks) (lanes1 : alloc.vec.Vec Std.U32) :
  Result relay.Relay
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  massert s.given
  let i := alloc.vec.Vec.len lanes1
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Shown)
      self.plan.publics p
  massert (i = s1.count)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.publics p
  let v := index_mut_back (store.Data.Residues lanes1)
  ok { self with publics := v }

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::into_parts]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.into_parts
  (self : relay.Relay) :
  Result (program.Plan × (alloc.vec.Vec store.Data) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  ok (self.plan, self.publics, self.desk.views, self.desk.log)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::passed]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.passed (self : relay.Relay) : Result (Option Bool) := do
  ok self.desk.passed

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::views]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.views
  (self : relay.Relay) : Result (Slice (Array Std.U8 64#usize)) := do
  ok (alloc.vec.Vec.deref self.desk.views)

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::message]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.message
  (self : relay.Relay) (r : Std.Usize) (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i ← j % 32#usize
  let i1 ← 1#u32 <<< i
  let i2 ← i1 - 1#u32
  let i3 ← lift (self.plan.parties.preparers &&& i2)
  let i4 ← core.num.U32.count_ones i3
  let rank ← lift (UScalar.cast .Usize i4)
  let (d, sent) ←
    if j < 32#usize
    then
      do
      let i5 ← self.plan.parties.preparers >>> j
      let i6 ← lift (i5 &&& 1#u32)
      if i6 = 1#u32
      then let i7 := alloc.vec.Vec.len self.desk.log
           ok (self.desk, decide (r < i7))
      else ok (self.desk, false)
    else ok (self.desk, false)
  if sent
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U8))) d.log r
    let i5 := alloc.vec.Vec.len v
    if rank < i5
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U8))) d.log r
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v1 rank
      ok (alloc.vec.Vec.deref v2)
    else Shared0Slice.Insts.CoreDefaultDefault.default Std.U8
  else Shared0Slice.Insts.CoreDefaultDefault.default Std.U8

/-- [seed_engine::relay::firm::{seed_engine::relay::Relay}::public]:
    Source: 'seed-engine/src/relay/firm.rs' -/
def _root_.seed_engine.relay.firm.Relay.public
  (self : relay.Relay) (p : program.Public) : Result store.Data := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
    self.publics p

end seed_engine
