-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRun.Types
import Rust.FrazilRun.Funs.Batch
import Rust.FrazilRun.Funs.Fixed
import Rust.FrazilRun.Funs.Party
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.Keep
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : frazil.Ext]

/-- [frazil::coordinator::levers::zero]: loop body 1:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.levers.zero_loop0_loop0.body
  (parts : Slice (alloc.vec.Vec Std.U8)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize parts j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [frazil::coordinator::levers::zero]: loop 1:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.levers.zero_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (out : Std.U8) (j : Std.Usize) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => coordinator.levers.zero_loop0_loop0.body parts j
      iter1 out1)
    (iter, out)

/-- [frazil::coordinator::levers::zero]: loop body 0:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.levers.zero_loop0.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize parts j
    let i := alloc.vec.Vec.len v
    let out1 ←
      coordinator.levers.zero_loop0_loop0 { start := 0#usize, «end» := i }
        parts out j
    ok (cont (iter1, out1))

/-- [frazil::coordinator::levers::zero]: loop 0:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.levers.zero_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => coordinator.levers.zero_loop0.body parts iter1 out1)
    (iter, out)

/-- [frazil::coordinator::levers::zero]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.zero
  (parts : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len parts
  let out ←
    coordinator.levers.zero_loop0 { start := 0#usize, «end» := i } parts 0#u8
  ok (out = 0#u8)

/-- [frazil::coordinator::levers::behind]: loop body 0:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.levers.behind_loop.body
  (rests : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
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
    let whole ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
    let v ← Slice.index_usize rests j
    let s := alloc.vec.Vec.deref v
    let whole1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 whole s
    let out1 ← alloc.vec.Vec.push out whole1
    ok (cont (iter1, out1))

/-- [frazil::coordinator::levers::behind]: loop 0:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.levers.behind_loop
  (iter : core.ops.range.Range Std.Usize)
  (rests : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.levers.behind_loop.body rests len iter1
      out1)
    (iter, out)

/-- [frazil::coordinator::levers::behind]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.behind
  (rests : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len rests
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len rests
  coordinator.levers.behind_loop { start := 0#usize, «end» := i1 } rests len
    out

/-- [frazil::coordinator::levers::{frazil::coordinator::Run}::cuts]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Run.cuts (self : coordinator.Run) : Result Bool := do
  if self.index
  then let b ← alloc.vec.Vec.is_empty Global self.shown
       ok (¬ b)
  else ok false

/-- [frazil::coordinator::{frazil::coordinator::Run}::parts]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Run.parts
  (self : coordinator.Run) (p : profile.Profile) :
  Result coordinator.Parts
  := do
  let three ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
  let (bodies, masks) ←
    if three
    then do
         let i ← self.named - self.opened
         ok (i, self.asked)
    else ok (self.asked, 0#usize)
  let b ← if self.opened = 0#usize
          then ok (bodies > 0#usize)
          else ok false
  let i ← lift (UScalar.cast_fromBool .Usize b)
  let keys ← p.t * i
  let i1 ← profile.Profile.impl.late p
  let i2 ← i1 + 1#usize
  let b1 ← if three
           then ok (bodies > 0#usize)
           else ok false
  let i3 ← lift (UScalar.cast_fromBool .Usize b1)
  let keepers ← i2 * i3
  let i4 ← 32#usize * keys
  let i5 ← seed_engine.large.Six.BYTES * keepers
  let i6 ← i4 + i5
  ok { bodies, masks, keys, keepers, first := i6 }

/-- [frazil::coordinator::levers::{frazil::coordinator::Run}::cut_bytes]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Run.cut_bytes
  (self : coordinator.Run) (p : profile.Profile) : Result Std.Usize := do
  let x ← coordinator.Run.parts self p
  let b ← alloc.vec.Vec.is_empty Global self.due
  if b
  then
    let i ← view.head_bytes p self.zeros
    let i1 ← i * x.bodies
    let i2 ← x.first + i1
    let i3 ← seed_engine.wire.bytes x.masks 49#usize
    i2 + i3
  else let i ← profile.Profile.bundles p
       seed_engine.wire.bytes i 23#usize

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::index_first]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Coordinator.index_first
  (self : coordinator.Coordinator) (on : Bool) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let b ← levers.Profile.pulls self.group.profile levers.INDEX
  if b
  then ok (core.result.Result.Ok (), { self with index := on })
  else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::formed]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Coordinator.formed
  (self : coordinator.Coordinator) (first : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← rule.FORM
  let b ← rule.holds self.without i
  view.formed self.group.profile first (self.index && b)

/-- [frazil::coordinator::entry_bytes]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.entry_bytes
  (p : profile.Profile) (kind : Std.U8) : Result Std.Usize := do
  if kind = view.SHOW
  then let i ← view.key_bytes p
       12#usize + i
  else
    let i ← lift (UScalar.cast_fromBool .Usize (kind = view.SPEND))
    11#usize + i

/-- [frazil::coordinator::ahead]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.ahead_loop.body
  (p : profile.Profile) (run : Slice Std.U8) («at» : Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  let i := Slice.len run
  if «at» < i
  then
    if count < party.MOST_ENTRIES
    then
      let i1 ← Slice.index_usize run «at»
      let i2 ← coordinator.entry_bytes p i1
      let at1 ← «at» + i2
      let count1 ← count + 1#usize
      ok (cont (at1, count1))
    else ok (done «at»)
  else ok (done «at»)

/-- [frazil::coordinator::ahead]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.ahead_loop
  (p : profile.Profile) (run : Slice Std.U8) («at» : Std.Usize)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (at1, count1) => coordinator.ahead_loop.body p run at1 count1)
    («at», count)

/-- [frazil::coordinator::ahead]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.ahead
  (p : profile.Profile) (run : Slice Std.U8) : Result Std.Usize := do
  let «at» ← coordinator.ahead_loop p run 0#usize 0#usize
  let i := Slice.len run
  if «at» < i
  then ok «at»
  else ok (Slice.len run)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::pay]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.pay
  (self : coordinator.Coordinator) (j : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × coordinator.Coordinator)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.owed j
  let s := alloc.vec.Vec.deref v
  let «at» ← coordinator.ahead self.group.profile s
  let (v1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.U8)) self.owed j
  let (rest, v2) ← alloc.vec.Vec.split_off core.core.clone.CloneGlobal v1 «at»
  let v3 := index_mut_back v2
  let (v4, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.U8)) v3 j
  let (v5, v6) := core.mem.replace v4 rest
  let v7 := index_mut_back1 v6
  ok (v5, { self with owed := v7 })

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::send]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.send_loop.body
  (entry : Slice Std.U8) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let (next, self1) ← coordinator.Coordinator.pay self i1
    let next1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 next entry
    let out1 ← alloc.vec.Vec.push out next1
    ok (cont (iter1, self1, out1))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::send]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.send_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (entry : Slice Std.U8) (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  loop
    (fun (iter1, self1, out1) => coordinator.Coordinator.send_loop.body entry
      all iter1 self1 out1)
    (iter, self, out)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::send]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.send
  (self : coordinator.Coordinator) (signers : Std.U32) (entry : Slice Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let all ← seed_engine.program.members signers
  let i := alloc.vec.Vec.len all
  coordinator.Coordinator.send_loop { start := 0#usize, «end» := i } self entry
    all (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [frazil::coordinator::number]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.number_loop.body
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (batch1 : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := alloc.vec.Vec.len batches
  if «at» < i
  then
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) batches «at»
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a batch1
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [frazil::coordinator::number]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.number_loop
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (batch1 : Array Std.U8 64#usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => coordinator.number_loop.body batches batch1 at1)
    «at»

/-- [frazil::coordinator::number]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.number
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (batch1 : Array Std.U8 64#usize) :
  Result (Std.Usize × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let «at» ← coordinator.number_loop batches batch1 0#usize
  let i := alloc.vec.Vec.len batches
  if «at» = i
  then let batches1 ← alloc.vec.Vec.push batches batch1
       ok («at», batches1)
  else ok («at», batches)

/-- [frazil::coordinator::items]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.items_loop.body
  (p : profile.Profile) (positions : Slice (view.Name × view.Name))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    view.Name)) (alloc.vec.Vec view.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (n, _) ← Slice.index_usize positions i
    let out1 ← alloc.vec.Vec.push out n
    let b ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
    if b
    then
      let (_, n1) ← Slice.index_usize positions i
      let out2 ← alloc.vec.Vec.push out1 n1
      ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [frazil::coordinator::items]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.items_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (positions : Slice (view.Name × view.Name)) (out : alloc.vec.Vec view.Name) :
  Result (alloc.vec.Vec view.Name)
  := do
  loop
    (fun (iter1, out1) => coordinator.items_loop.body p positions iter1 out1)
    (iter, out)

/-- [frazil::coordinator::items]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.items
  (p : profile.Profile) (coin : view.Name)
  (positions : Slice (view.Name × view.Name)) :
  Result (alloc.vec.Vec view.Name)
  := do
  let i := Slice.len positions
  let i1 ← 2#usize * i
  let i2 ← 1#usize + i1
  let out := alloc.vec.Vec.with_capacity view.Name i2
  let out1 ← alloc.vec.Vec.push out coin
  let i3 := Slice.len positions
  coordinator.items_loop { start := 0#usize, «end» := i3 } p positions out1

/-- [frazil::coordinator::list_entry]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.list_entry_loop0.body
  (items1 : alloc.vec.Vec view.Name) (iter : core.ops.range.Range Std.Usize)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (tail : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec (Array Std.U8
    64#usize)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (batches, tail))
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice view.Name)
        items1 i
    let («at», batches1) ← coordinator.number batches n.batch
    let i1 ← lift (UScalar.cast .U8 «at»)
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice view.Name)
        items1 i
    let i2 ← lift (UScalar.cast .U8 n1.index)
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice view.Name)
        items1 i
    let i3 ← n2.index >>> 8#i32
    let i4 ← lift (UScalar.cast .U8 i3)
    let s ← lift (Array.to_slice (Array.make 3#usize [ i1, i2, i4 ]))
    let tail1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tail s
    ok (cont (iter1, batches1, tail1))

/-- [frazil::coordinator::list_entry]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.list_entry_loop0
  (iter : core.ops.range.Range Std.Usize) (items1 : alloc.vec.Vec view.Name)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (tail : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, batches1, tail1) => coordinator.list_entry_loop0.body items1
      iter1 batches1 tail1)
    (iter, batches, tail)

/-- [frazil::coordinator::list_entry]: loop body 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.list_entry_loop1.body
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) batches b
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 8#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [frazil::coordinator::list_entry]: loop 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.list_entry_loop1
  (iter : core.ops.range.Range Std.Usize)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.list_entry_loop1.body batches iter1 out1)
    (iter, out)

/-- [frazil::coordinator::list_entry]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.list_entry
  (p : profile.Profile) (signers : Std.U32) (coin : view.Name)
  (positions : Slice (view.Name × view.Name)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let items1 ← coordinator.items p coin positions
  let i := Slice.len positions
  let i1 ← lift (UScalar.cast .U8 i)
  let tail ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) i1
  let i2 := alloc.vec.Vec.len items1
  let (batches, tail1) ←
    coordinator.list_entry_loop0 { start := 0#usize, «end» := i2 } items1
      (alloc.vec.Vec.new (Array Std.U8 64#usize)) tail
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) view.LIST
  let a ← lift (core.num.U32.to_le_bytes signers)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i3 := alloc.vec.Vec.len batches
  let i4 ← lift (UScalar.cast .U8 i3)
  let out2 ← alloc.vec.Vec.push out1 i4
  let i5 := alloc.vec.Vec.len batches
  let out3 ←
    coordinator.list_entry_loop1 { start := 0#usize, «end» := i5 } batches out2
  let s1 := alloc.vec.Vec.deref tail1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s1

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::send_list]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Coordinator.send_list
  (self : coordinator.Coordinator) (signers : Std.U32) (coin : view.Name)
  (positions : Slice (view.Name × view.Name)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let list1 ← coordinator.list_entry self.group.profile signers coin positions
  let (b, i) ←
    if self.index
    then ok (true, view.INDEX_LIST)
    else ok (false, view.LIST)
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
      list1 0#usize
  let list2 := index_mut_back i
  let s := alloc.vec.Vec.deref list2
  coordinator.Coordinator.send { self with index := b } signers s

/-- [frazil::coordinator::keeper_key]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.keeper_key_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : seed_engine.large.Six)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.large.Six
    × Bool) (seed_engine.large.Six × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, good))
  | some j =>
    let v ← Slice.index_usize answers j
    let i ← «at» + seed_engine.large.Six.BYTES
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i }
    let r ← seed_engine.large.Six.decode s
    match r with
    | core.result.Result.Ok term =>
      let sum1 ← seed_engine.large.Six.plus sum term
      ok (cont (iter1, sum1, good))
    | core.result.Result.Err _ => ok (cont (iter1, sum, false))

/-- [frazil::coordinator::keeper_key]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.keeper_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (sum : seed_engine.large.Six) (good : Bool) :
  Result (seed_engine.large.Six × Bool)
  := do
  loop
    (fun (iter1, sum1, good1) => coordinator.keeper_key_loop.body answers «at»
      iter1 sum1 good1)
    (iter, sum, good)

/-- [frazil::coordinator::keeper_key]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.keeper_key
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (core.result.Result seed_engine.large.Six seed_engine.Abort)
  := do
  let sum ← seed_engine.large.Six.Insts.CoreDefaultDefault.default
  let i := Slice.len answers
  let (sum1, good) ←
    coordinator.keeper_key_loop { start := 0#usize, «end» := i } answers «at»
      sum true
  if good
  then ok (core.result.Result.Ok sum1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [frazil::coordinator::{frazil::coordinator::Run}::keeper]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Run.keeper
  (self : coordinator.Run) (answers : Slice (alloc.vec.Vec Std.U8))
  (g : Std.Usize) («at» : Std.Usize) (without : Std.U64) :
  Result (Bool × coordinator.Run)
  := do
  let r ← coordinator.keeper_key answers «at»
  match r with
  | core.result.Result.Ok sum =>
    let i ← rule.KEEPER_KEY
    let b ← rule.holds without i
    let key1 ←
      if b
      then seed_engine.large.Six.encode sum (alloc.vec.Vec.new Std.U8)
      else ok (alloc.vec.Vec.new Std.U8)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.chains g
    let s := alloc.vec.Vec.deref key1
    let a1 ← view.kept a s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) self.chains g
    let v := index_mut_back a1
    ok (true, { self with chains := v })
  | core.result.Result.Err _ => ok (false, self)

/-- [frazil::coordinator::{frazil::coordinator::Run}::keepers]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Run.keepers_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Run)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Run ×
    Bool) (Bool × coordinator.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, self))
  | some g =>
    let i1 ← 32#usize * i
    let i2 ← seed_engine.large.Six.BYTES * g
    let i3 ← i1 + i2
    let (b, self1) ← coordinator.Run.keeper self answers g i3 without
    ok (cont (iter1, self1, good && b))

/-- [frazil::coordinator::{frazil::coordinator::Run}::keepers]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Run.keepers_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Run)
  (answers : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (without : Std.U64)
  (good : Bool) :
  Result (Bool × coordinator.Run)
  := do
  loop
    (fun (iter1, self1, good1) => coordinator.Run.keepers_loop.body answers i
      without iter1 self1 good1)
    (iter, self, good)

/-- [frazil::coordinator::{frazil::coordinator::Run}::keepers]:
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Run.keepers
  (self : coordinator.Run) (answers : Slice (alloc.vec.Vec Std.U8))
  (x : coordinator.Parts) (without : Std.U64) :
  Result (Bool × coordinator.Run)
  := do
  coordinator.Run.keepers_loop { start := 0#usize, «end» := x.keepers } self
    answers x.keys without true

/-- [frazil::coordinator::xor]: loop body 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.xor_loop0_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize messages j
    let i1 ← «at» + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i
    let i4 ← lift (i3 ^^^ i2)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [frazil::coordinator::xor]: loop 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.xor_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.xor_loop0_loop0.body messages «at» j
      iter1 out1)
    (iter, out)

/-- [frazil::coordinator::xor]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.xor_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      coordinator.xor_loop0_loop0 { start := 0#usize, «end» := len } messages
        «at» out j
    ok (cont (iter1, out1))

/-- [frazil::coordinator::xor]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.xor_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (len : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.xor_loop0.body messages «at» len iter1
      out1)
    (iter, out)

/-- [frazil::coordinator::xor]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.xor
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let i := Slice.len messages
  coordinator.xor_loop0 { start := 0#usize, «end» := i } messages «at» len out

/-- [frazil::coordinator::{frazil::coordinator::Run}::start]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Run.start_loop.body
  (all : Slice Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8))
  (without : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Run)
    coordinator.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let i ← 32#usize * l
    let b ← rule.holds without rule.COIN_KEY
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← 32#usize * i1
    let key1 ← coordinator.xor answers i i2
    let (_, b1) := self.sealed
    if b1
    then
      let i3 ← Slice.index_usize all l
      let s := alloc.vec.Vec.deref key1
      let a ← view.chain self.d i3 s
      let v ← alloc.vec.Vec.push self.chains a
      ok (cont (iter1, { self with chains := v }))
    else
      let i3 ← Slice.index_usize all l
      let s := alloc.vec.Vec.deref key1
      let a ← view.chain self.first i3 s
      let v ← alloc.vec.Vec.push self.chains a
      ok (cont (iter1, { self with chains := v }))

/-- [frazil::coordinator::{frazil::coordinator::Run}::start]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Run.start_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Run)
  (all : Slice Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8))
  (without : Std.U64) :
  Result coordinator.Run
  := do
  loop
    (fun (iter1, self1) => coordinator.Run.start_loop.body all answers without
      iter1 self1)
    (iter, self)

/-- [frazil::coordinator::{frazil::coordinator::Run}::start]:
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Run.start
  (self : coordinator.Run) (all : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (without : Std.U64) :
  Result coordinator.Run
  := do
  coordinator.Run.start_loop { start := 0#usize, «end» := count } self all
    answers without

/-- [frazil::coordinator::add_terms]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.add_terms_loop.body
  (terms : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize sums i
    let i2 ← Slice.index_usize terms i
    let i3 ← seed_engine.large.add i1 i2
    let s ← Slice.update sums i i3
    ok (cont (iter1, s))

/-- [frazil::coordinator::add_terms]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.add_terms_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U64)
  (terms : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, sums1) => coordinator.add_terms_loop.body terms iter1 sums1)
    (iter, sums)

/-- [frazil::coordinator::add_terms]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.add_terms
  (sums : Slice Std.U64) (terms : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len sums
  coordinator.add_terms_loop { start := 0#usize, «end» := i } sums terms

/-- [frazil::coordinator::masked]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.masked_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec Std.U64) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) ((alloc.vec.Vec Std.U64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, good))
  | some j =>
    let v ← Slice.index_usize answers j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := «at» }
    let r ← seed_engine.large.take s count
    match r with
    | core.result.Result.Ok terms =>
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
      let s2 := alloc.vec.Vec.deref terms
      let s3 ← coordinator.add_terms s1 s2
      let sums1 := deref_mut_back s3
      ok (cont (iter1, sums1, good))
    | core.result.Result.Err _ => ok (cont (iter1, sums, false))

/-- [frazil::coordinator::masked]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.masked_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) (sums : alloc.vec.Vec Std.U64) (good : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, sums1, good1) => coordinator.masked_loop.body answers «at»
      count iter1 sums1 good1)
    (iter, sums, good)

/-- [frazil::coordinator::masked]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.masked
  (answers : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let sums ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let i := Slice.len answers
  let (sums1, good) ←
    coordinator.masked_loop { start := 0#usize, «end» := i } answers «at» count
      sums true
  let s := alloc.vec.Vec.deref sums1
  let reply ← seed_engine.wire.put_wide (alloc.vec.Vec.new Std.U8) s 49#usize
  if good
  then ok (core.result.Result.Ok reply)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::finish]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.finish_loop0.body
  (picked : view.Picked) (z : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (view.Picked × (Array (Array Std.U32 256#usize)
    5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (picked, sum))
  | some i =>
    let i1 ← Slice.index_usize z i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        picked.shift i
    let i3 ← mldsa.ring.add i1 i2
    let i4 ← i / 256#usize
    let i5 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize sum i4
    let a1 ← Array.update a i5 i3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::finish]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (picked : view.Picked)
  (z : Slice Std.U32) (sum : Array (Array Std.U32 256#usize) 5#usize) :
  Result (view.Picked × (Array (Array Std.U32 256#usize) 5#usize))
  := do
  loop
    (fun (iter1, sum1) => coordinator.Coordinator.finish_loop0.body picked z
      iter1 sum1)
    (iter, sum)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::finish]: loop body 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.finish_loop1.body
  (picked : view.Picked) (iter : core.ops.range.Range Std.Usize)
  (high : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (view.Picked × (Array (Array Std.U32 256#usize)
    6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (picked, high))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        picked.pick.w1 i
    let i2 ← i / 256#usize
    let i3 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize high i2
    let i4 ← lift (UScalar.cast .U32 i1)
    let a1 ← Array.update a i3 i4
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::finish]: loop 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.finish_loop1
  (iter : core.ops.range.Range Std.Usize) (picked : view.Picked)
  (high : Array (Array Std.U32 256#usize) 6#usize) :
  Result (view.Picked × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, high1) => coordinator.Coordinator.finish_loop1.body picked
      iter1 high1)
    (iter, high)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::finish]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.finish
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize)
  (picked : view.Picked) (z : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let a := Array.repeat 256#usize 0#u32
  let sum := Array.repeat 5#usize a
  let a1 := Array.repeat 256#usize 0#u32
  let high := Array.repeat 6#usize a1
  let i ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let (picked1, sum1) ←
    coordinator.Coordinator.finish_loop0 { start := 0#usize, «end» := i1 }
      picked z sum
  let i2 ← Array.index_usize profile.PLACES 1#usize
  let (picked2, high1) ←
    coordinator.Coordinator.finish_loop1 { start := 0#usize, «end» := i2 }
      picked1 high
  let s ← lift (Array.to_slice picked2.pick.ctilde)
  let s1 ← lift (Array.to_slice sum1)
  let s2 ← lift (Array.to_slice high1)
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (good, s4) ← mldsa.verify.PublicKey.assemble self.verifier s s1 s2 s3
  if good
  then
    let out1 := deref_mut_back s4
    let s5 := alloc.vec.Vec.deref out1
    let b ← mldsa.verify.PublicKey.verify_mu self.verifier mu s5
    if b
    then ok (some out1)
    else ok none
  else ok none

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::find]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.find_loop.body
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (b : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.batches
  if b < i
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Stored) self.batches b
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 s.digest
        digest
    if b1
    then let b2 ← b + 1#usize
         ok (cont b2)
    else ok (done b)
  else ok (done b)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::find]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.find_loop
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (b : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun b1 => coordinator.Coordinator.find_loop.body self digest b1)
    b

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::find]:
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Coordinator.find
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  coordinator.Coordinator.find_loop self digest 0#usize

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::kept]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.kept
  (self : coordinator.Coordinator) («name» : view.Name) :
  Result (Option coordinator.Kept)
  := do
  let b ← coordinator.Coordinator.find self «name».batch
  let i := alloc.vec.Vec.len self.batches
  if b < i
  then
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Stored) self.batches b
    let i1 := alloc.vec.Vec.len s.attempts
    if «name».index < i1
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          coordinator.Stored) self.batches b
      let o ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          coordinator.Kept)) s1.attempts «name».index
      core.option.Option.as_ref o
    else ok none
  else ok none

/-- [frazil::coordinator::{frazil::coordinator::Run}::unlock]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Run.unlock_loop.body
  (self : coordinator.Run) (i : Std.Usize) (all : Slice Std.Usize)
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (points : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some j =>
    let (b, _) := self.sealed
    let (_, n) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        view.Name)) self.positions i
    let i1 ← Slice.index_usize all j
    let v ← Slice.index_usize keys j
    let s := alloc.vec.Vec.deref v
    let (v1, index_mut_back) ← Slice.index_mut_usize points j
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let s2 ← sealed.lock (b, n) self.d (i, i1) s s1
    let v2 := deref_mut_back s2
    let s3 := index_mut_back v2
    ok (cont (iter1, s3))

/-- [frazil::coordinator::{frazil::coordinator::Run}::unlock]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Run.unlock_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Run)
  (i : Std.Usize) (all : Slice Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (points : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, points1) => coordinator.Run.unlock_loop.body self i all keys
      iter1 points1)
    (iter, points)

/-- [frazil::coordinator::{frazil::coordinator::Run}::unlock]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Run.unlock
  (self : coordinator.Run) (i : Std.Usize) (all : Slice Std.Usize)
  (keys : Slice (alloc.vec.Vec Std.U8)) (points : Slice (alloc.vec.Vec Std.U8))
  :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i1 := Slice.len points
  coordinator.Run.unlock_loop { start := 0#usize, «end» := i1 } self i all keys
    points

/-- [frazil::coordinator::{frazil::coordinator::Run}::unwrap]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Run.unwrap_loop.body
  (self : coordinator.Run) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bodies)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.chains j
    let (v, index_mut_back) ← Slice.index_mut_usize bodies j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← view.wrap self.d i a s
    let v1 := deref_mut_back s1
    let s2 := index_mut_back v1
    ok (cont (iter1, s2))

/-- [frazil::coordinator::{frazil::coordinator::Run}::unwrap]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Run.unwrap_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Run)
  (i : Std.Usize) (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, bodies1) => coordinator.Run.unwrap_loop.body self i iter1
      bodies1)
    (iter, bodies)

/-- [frazil::coordinator::{frazil::coordinator::Run}::unwrap]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Run.unwrap
  (self : coordinator.Run) (i : Std.Usize)
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i1 := Slice.len bodies
  coordinator.Run.unwrap_loop { start := 0#usize, «end» := i1 } self i bodies

/-- [frazil::coordinator::cut]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.cut_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize messages j
    let i ← «at» + len
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [frazil::coordinator::cut]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.cut_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (len : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.cut_loop.body messages «at» len iter1
      out1)
    (iter, out)

/-- [frazil::coordinator::cut]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.cut
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize)
  (len : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len messages
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len messages
  coordinator.cut_loop { start := 0#usize, «end» := i1 } messages «at» len out

/-- [frazil::coordinator::add_lane]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.add_lane_loop.body
  (lanes : Std.Usize) (s : Std.Usize) (weight : Std.U32)
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some t =>
    let i ← lanes * t
    let i1 ← i + s
    let i2 ← Slice.index_usize z i1
    let i3 ← Slice.index_usize values t
    let i4 ← mldsa.ring.mul weight i3
    let i5 ← mldsa.ring.add i2 i4
    let i6 ← lanes * t
    let i7 ← i6 + s
    let s1 ← Slice.update z i7 i5
    ok (cont (iter1, s1))

/-- [frazil::coordinator::add_lane]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.add_lane_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.U32)
  (lanes : Std.Usize) (s : Std.Usize) (weight : Std.U32)
  (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, z1) => coordinator.add_lane_loop.body lanes s weight values
      iter1 z1)
    (iter, z)

/-- [frazil::coordinator::add_lane]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.add_lane
  (z : Slice Std.U32) (lanes : Std.Usize) (s : Std.Usize) (weight : Std.U32)
  (values : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i ← Array.index_usize profile.PLACES 0#usize
  let i1 ← i - s
  let i2 ← core.num.Usize.div_ceil i1 lanes
  coordinator.add_lane_loop { start := 0#usize, «end» := i2 } z lanes s weight
    values

/-- [frazil::coordinator::add_point]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.add_point_loop.body
  (p : profile.Profile) (signers : Std.U32) (j : Std.Usize)
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some s =>
    let i ← profile.Profile.lanes p
    let i1 ← s + 1#usize
    let i2 ← seed_engine.fq.lagrange_at signers j i1
    let s1 := alloc.vec.Vec.deref values
    let z1 ← coordinator.add_lane z i s i2 s1
    ok (cont (iter1, z1))

/-- [frazil::coordinator::add_point]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.add_point_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (signers : Std.U32) (j : Std.Usize) (z : Slice Std.U32)
  (values : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, z1) => coordinator.add_point_loop.body p signers j values
      iter1 z1)
    (iter, z)

/-- [frazil::coordinator::add_point]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.add_point
  (p : profile.Profile) (signers : Std.U32) (j : Std.Usize)
  (point : Slice Std.U8) (z : Slice Std.U32) :
  Result (Bool × (Slice Std.U32))
  := do
  let i ← profile.Profile.bundles p
  let r ← seed_engine.wire.take_residues point i
  match r with
  | core.result.Result.Ok values =>
    let i1 ← profile.Profile.lanes p
    let z1 ←
      coordinator.add_point_loop { start := 0#usize, «end» := i1 } p signers j
        z values
    ok (true, z1)
  | core.result.Result.Err _ => ok (false, z)

/-- [frazil::coordinator::response]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.response_loop0.body
  (p : profile.Profile) (signers : Std.U32)
  (points : Slice (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.U32)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, good))
  | some j =>
    if good
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all j
      let v ← Slice.index_usize points j
      let s := alloc.vec.Vec.deref v
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
      let (good1, s2) ← coordinator.add_point p signers i s s1
      let z1 := deref_mut_back s2
      ok (cont (iter1, z1, good1))
    else ok (cont (iter1, z, false))

/-- [frazil::coordinator::response]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.response_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (signers : Std.U32) (points : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) (z : alloc.vec.Vec Std.U32) (good : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, z1, good1) => coordinator.response_loop0.body p signers points
      all iter1 z1 good1)
    (iter, z, good)

/-- [frazil::coordinator::response]: loop body 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.response_loop1.body
  (z : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (most : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done most)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) z i
    let i2 ← mldsa.ring.centre i1
    let i3 ← core.num.I32.unsigned_abs i2
    let most1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU32 most i3
    ok (cont (iter1, most1))

/-- [frazil::coordinator::response]: loop 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.response_loop1
  (iter : core.ops.range.Range Std.Usize) (z : alloc.vec.Vec Std.U32)
  (most : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, most1) => coordinator.response_loop1.body z iter1 most1)
    (iter, most)

/-- [frazil::coordinator::response]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.response
  (p : profile.Profile) (signers : Std.U32)
  (points : Slice (alloc.vec.Vec Std.U8)) (e : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let all ← seed_engine.program.members signers
  let z ← alloc.slice.Slice.to_vec core.clone.CloneU32 e
  let i := alloc.vec.Vec.len all
  let (z1, good) ←
    coordinator.response_loop0 { start := 0#usize, «end» := i } p signers
      points all z true
  let i1 := alloc.vec.Vec.len z1
  let most ←
    coordinator.response_loop1 { start := 0#usize, «end» := i1 } z1 0#u32
  if good
  then let i2 ← 1#u32 <<< 21#i32
       if most < i2
       then ok (some z1)
       else ok none
  else ok none

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::open_rests]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Coordinator.open_rests
  (self : coordinator.Coordinator) (run : coordinator.Run) (signers : Std.U32)
  (mu : Array Std.U8 64#usize) (rests : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result coordinator.Read seed_engine.Abort)
  := do
  let i ← run.opened - 1#usize
  let (n, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      view.Name)) run.positions i
  let o ← coordinator.Coordinator.kept self n
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used)
  | some kept =>
    let terms ← view.head_bytes self.group.profile 0#usize
    let i1 ← profile.Profile.bundles self.group.profile
    let len ← seed_engine.wire.bytes i1 23#usize
    let i2 ← terms + run.zeros
    let whole ← coordinator.levers.behind rests i2
    let i3 ← rule.REST_CHAIN
    let b ← rule.holds self.without i3
    let whole1 ←
      if b
      then
        do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut whole)
        let s1 ← coordinator.Run.unwrap run i s
        ok (deref_mut_back s1)
      else ok whole
    let s := alloc.vec.Vec.deref whole1
    let i4 ← run.zeros + len
    let locked ← coordinator.cut s terms i4
    let v ← seed_engine.program.members signers
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref run.due
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut locked)
    let s4 ← coordinator.Run.unlock run i s1 s2 s3
    let locked1 := deref_mut_back s4
    let s5 := alloc.vec.Vec.deref locked1
    let v1 ← coordinator.cut s5 run.zeros len
    let s6 := alloc.vec.Vec.deref v1
    let s7 := alloc.vec.Vec.deref kept.e
    let o1 ← coordinator.response self.group.profile signers s6 s7
    match o1 with
    | none => ok (core.result.Result.Ok (coordinator.Read.Rest none))
    | some z =>
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice view.Picked)
          run.picks i
      let s8 := alloc.vec.Vec.deref z
      let o2 ← coordinator.Coordinator.finish self mu p s8
      ok (core.result.Result.Ok (coordinator.Read.Rest o2))

/-- [frazil::coordinator::sums_of]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.sums_of_loop.body
  (bodies : Slice (alloc.vec.Vec Std.U8))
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
    let i ← 32#usize * j
    let v ← coordinator.xor bodies i 32#usize
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [frazil::coordinator::sums_of]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.sums_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.sums_of_loop.body bodies iter1 out1)
    (iter, out)

/-- [frazil::coordinator::sums_of]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.sums_of
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len bodies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len bodies
  coordinator.sums_of_loop { start := 0#usize, «end» := i1 } bodies out

/-- [frazil::coordinator::of_signers]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.of_signers_loop.body
  (keys : Slice (Array Std.U8 64#usize)) (all : Slice Std.Usize)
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
    let i ← Slice.index_usize all j
    let a ← Slice.index_usize keys i
    let s ← lift (Array.to_slice a)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [frazil::coordinator::of_signers]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.of_signers_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : Slice (Array Std.U8 64#usize)) (all : Slice Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.of_signers_loop.body keys all iter1 out1)
    (iter, out)

/-- [frazil::coordinator::of_signers]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.of_signers
  (keys : Slice (Array Std.U8 64#usize)) (all : Slice Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len all
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len all
  coordinator.of_signers_loop { start := 0#usize, «end» := i1 } keys all out

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::keys]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.keys
  (self : coordinator.Coordinator) (p : (view.Name × coordinator.Kept))
  (all : Slice Std.Usize) (terms : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let («name», kept) := p
  match kept.left with
  | none =>
    let keys ← coordinator.sums_of terms
    let v ←
      alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8)
        keys
    ok (some (v, keys))
  | some left =>
    let o ←
      garble.open self.group («name».batch, «name».index) left terms
        self.without
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ← Array.index_usize val 0#usize
      let s := alloc.vec.Vec.deref v
      let v1 ← coordinator.of_signers s all
      let v2 ← Array.index_usize val 1#usize
      let s1 := alloc.vec.Vec.deref v2
      let v3 ← coordinator.of_signers s1 all
      ok (some (v1, v3))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
        Std.U8))) residual

/-- [frazil::coordinator::{frazil::coordinator::Run}::reject]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Run.reject_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Run)
    coordinator.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let v ← Slice.index_usize keys j
    let i := alloc.vec.Vec.len v
    let i1 ← rule.REJECT_KEY
    let b ← rule.holds without i1
    let i2 ← lift (UScalar.cast_fromBool .Usize b)
    let len ← i * i2
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) self.chains j
    let v1 ← Slice.index_usize keys j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v1 { «end» := len }
    let a1 ← view.rejected a s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) self.chains j
    let v2 := index_mut_back a1
    ok (cont (iter1, { self with chains := v2 }))

/-- [frazil::coordinator::{frazil::coordinator::Run}::reject]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Run.reject_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Run)
  (keys : Slice (alloc.vec.Vec Std.U8)) (without : Std.U64) :
  Result coordinator.Run
  := do
  loop
    (fun (iter1, self1) => coordinator.Run.reject_loop.body keys without iter1
      self1)
    (iter, self)

/-- [frazil::coordinator::{frazil::coordinator::Run}::reject]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Run.reject
  (self : coordinator.Run) (keys : Slice (alloc.vec.Vec Std.U8))
  (without : Std.U64) :
  Result coordinator.Run
  := do
  let i := Slice.len keys
  coordinator.Run.reject_loop { start := 0#usize, «end» := i } self keys
    without

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::open_head]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Coordinator.open_head
  (self : coordinator.Coordinator) (run : coordinator.Run) (signers : Std.U32)
  (heads : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    seed_engine.Abort) × coordinator.Coordinator × coordinator.Run)
  := do
  let all ← seed_engine.program.members signers
  let terms ← view.head_bytes self.group.profile 0#usize
  let («name», _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      view.Name)) run.positions run.opened
  let i ← run.opened + 1#usize
  let i1 ← self.counts.tested + 1#u64
  let o ←
    coordinator.Coordinator.kept
      { self with counts := { self.counts with tested := i1 } } «name»
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Used,
      { self with counts := { self.counts with tested := i1 } },
      { run with opened := i })
  | some kept =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut heads)
    let s1 ← coordinator.Run.unwrap { run with opened := i } run.opened s
    let s2 := alloc.vec.Vec.deref all
    let heads1 := deref_mut_back s1
    let s3 := alloc.vec.Vec.deref heads1
    let v ← coordinator.cut s3 0#usize terms
    let s4 := alloc.vec.Vec.deref v
    let o1 ←
      coordinator.Coordinator.keys
        { self with counts := { self.counts with tested := i1 } } («name»,
        kept) s2 s4
    match o1 with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Test,
        { self with counts := { self.counts with tested := i1 } },
        { run with opened := i })
    | some p =>
      let (reject, keys) := p
      let s5 := alloc.vec.Vec.deref heads1
      let zeros ← coordinator.cut s5 terms run.zeros
      let s6 := alloc.vec.Vec.deref all
      let s7 := alloc.vec.Vec.deref keys
      let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut zeros)
      let s9 ←
        coordinator.Run.unlock { run with opened := i } run.opened s6 s7 s8
      let zeros1 := deref_mut_back1 s9
      let s10 := alloc.vec.Vec.deref zeros1
      let b ← coordinator.levers.zero s10
      if b
      then
        let i2 ← self.counts.passed + 1#u64
        ok (core.result.Result.Ok (some keys),
          { self with counts := { self.counts with tested := i1, passed := i2 }
          }, { run with opened := i })
      else
        let s11 := alloc.vec.Vec.deref reject
        let run1 ←
          coordinator.Run.reject { run with opened := i } s11 self.without
        ok (core.result.Result.Ok none,
          { self with counts := { self.counts with tested := i1 } }, run1)

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::open_heads]: loop body 0:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.levers.Coordinator.open_heads_loop.body
  (signers : Std.U32) (answers : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (found : core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × coordinator.Run × (core.result.Result (Option
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) seed_engine.Abort))
    ((core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    seed_engine.Abort) × coordinator.Coordinator × coordinator.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, self, run))
  | some b =>
    let (found1, iter2, b1) ←
      match found with
      | core.result.Result.Ok o1 =>
        do
        let b2 ← match o1 with
                 | none => ok true
                 | some _ => ok false
        ok (found, iter1, b2)
      | core.result.Result.Err _ => ok (found, iter1, false)
    if b1
    then
      let i1 ← each * b
      let i2 ← i + i1
      let v ← coordinator.cut answers i2 each
      let (found2, self1, run1) ←
        coordinator.levers.Coordinator.open_head self run signers v
      ok (cont (iter2, self1, run1, found2))
    else ok (cont (iter2, self, run, found1))

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::open_heads]: loop 0:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.levers.Coordinator.open_heads_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (run : coordinator.Run) (signers : Std.U32)
  (answers : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (each : Std.Usize)
  (found : core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  seed_engine.Abort) :
  Result ((core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    seed_engine.Abort) × coordinator.Coordinator × coordinator.Run)
  := do
  loop
    (fun (iter1, self1, run1, found1) =>
      coordinator.levers.Coordinator.open_heads_loop.body signers answers i
      each iter1 self1 run1 found1)
    (iter, self, run, found)

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::open_heads]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Coordinator.open_heads
  (self : coordinator.Coordinator) (run : coordinator.Run) (signers : Std.U32)
  (answers : Slice (alloc.vec.Vec Std.U8)) (x : coordinator.Parts) :
  Result ((core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    seed_engine.Abort) × coordinator.Coordinator × coordinator.Run)
  := do
  let each ← view.head_bytes self.group.profile run.zeros
  coordinator.levers.Coordinator.open_heads_loop
    { start := 0#usize, «end» := x.bodies } self run signers answers 
    x.first each (core.result.Result.Ok none)

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::read_cut]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Coordinator.read_cut
  (self : coordinator.Coordinator) (run : coordinator.Run) (signers : Std.U32)
  (mu : Array Std.U8 64#usize) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Read seed_engine.Abort) ×
    coordinator.Coordinator × coordinator.Run)
  := do
  let b ← alloc.vec.Vec.is_empty Global run.due
  if b
  then
    let x ← coordinator.Run.parts run self.group.profile
    let i ← lift (UScalar.cast .U64 x.bodies)
    let i1 ← self.counts.bodies + i
    let i2 ← lift (UScalar.cast .U64 x.masks)
    let i3 ← self.counts.masked + i2
    let v ← seed_engine.program.members signers
    let s := alloc.vec.Vec.deref v
    let run1 ← coordinator.Run.start run s answers x.keys self.without
    let (b1, run2) ← coordinator.Run.keepers run1 answers x self.without
    if b1
    then
      let i4 ← view.head_bytes self.group.profile run2.zeros
      let i5 ← i4 * x.bodies
      let «end» ← x.first + i5
      let (r, self1, run3) ←
        coordinator.levers.Coordinator.open_heads
          { self with counts := { self.counts with masked := i3, bodies := i1 }
          } run2 signers answers x
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | none =>
          let r1 ← coordinator.masked answers «end» x.masks
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (coordinator.Read.Reply val1), self1,
              run3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                coordinator.Read (core.convert.FromSame seed_engine.Abort)
                residual
            ok (r2, self1, run3)
        | some keys =>
          ok (core.result.Result.Ok (coordinator.Read.Due keys), self1, run3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Read (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self1, run3)
    else
      ok (core.result.Result.Err seed_engine.Abort.Malformed,
        { self with counts := { self.counts with masked := i3, bodies := i1 } },
        run2)
  else
    let r ←
      coordinator.levers.Coordinator.open_rests self run signers mu answers
    ok (r, self, run)

/-- [frazil::coordinator::append]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.append
  (out : alloc.vec.Vec Std.U8) (parts : Slice (Slice Std.U8))
  («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parts
  if «from» < i
  then
    let s ← Slice.index_usize parts «from»
    let _ ← Slice.index_usize parts «from»
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let i1 ← «from» + 1#usize
    coordinator.append out1 parts i1
  else ok out
partial_fixpoint

/-- [frazil::coordinator::entry]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.entry
  (kind : Std.U8) («name» : view.Name) (rest : Slice (Slice Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) kind
  let out1 ← view.Name.put «name» 8#usize out
  coordinator.append out1 rest 0#usize

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::ask_rests]: loop body 0:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.levers.Coordinator.ask_rests_loop.body
  (n : view.Name) (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) (position : Array Std.U8 1#usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    let (next, self1) ← coordinator.Coordinator.pay self i
    let s ← lift (Array.to_slice position)
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) keys j
    let s1 := alloc.vec.Vec.deref v
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let v1 ← coordinator.entry view.RESPOND n s2
    let s3 := alloc.vec.Vec.deref v1
    let next1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 next s3
    let out1 ← alloc.vec.Vec.push out next1
    ok (cont (iter1, self1, out1))

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::ask_rests]: loop 0:
    Source: 'frazil/src/coordinator/levers.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.levers.Coordinator.ask_rests_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (n : view.Name) (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) (position : Array Std.U8 1#usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, self1, out1) =>
      coordinator.levers.Coordinator.ask_rests_loop.body n keys all position
      iter1 self1 out1)
    (iter, self, out)

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::ask_rests]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Coordinator.ask_rests
  (self : coordinator.Coordinator) (run : coordinator.Run) (signers : Std.U32)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let all ← seed_engine.program.members signers
  let i ← run.opened - 1#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 := alloc.vec.Vec.len all
  let (self1, out) ←
    coordinator.levers.Coordinator.ask_rests_loop
      { start := 0#usize, «end» := i2 } self run.coin keys all
      (Array.make 1#usize [ i1 ]) (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  ok (coordinator.Turn.Step out,
    { self1 with run := (some { run with due := keys }) })

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::owe_drop]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.owe_drop_loop.body
  (owed : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v j
    let s := alloc.vec.Vec.deref owed
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    let v3 := index_mut_back v2
    ok (cont (iter1, v3))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::owe_drop]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.owe_drop_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (owed : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.owe_drop_loop.body owed iter1
      v1)
    (iter, v)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::owe_drop]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.owe_drop
  (self : coordinator.Coordinator) («name» : view.Name) :
  Result coordinator.Coordinator
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 3#u8 ]))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let owed ← coordinator.entry view.SPEND «name» s1
  let i := alloc.vec.Vec.len self.owed
  let v ←
    coordinator.Coordinator.owe_drop_loop { start := 0#usize, «end» := i }
      self.owed owed
  ok { self with owed := v }

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::spend]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.spend
  (self : coordinator.Coordinator) (kind : Std.Usize) («name» : view.Name) :
  Result coordinator.Coordinator
  := do
  let b ← coordinator.Coordinator.find self «name».batch
  let i := alloc.vec.Vec.len self.batches
  if b < i
  then
    let i1 ← Array.index_usize self.counts.spent kind
    let i2 ← i1 + 1#u64
    let (_, index_mut_back) ← Array.index_mut_usize self.counts.spent kind
    let (s, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Stored) self.batches b
    let i3 ← s.open - 1#usize
    let v ←
      if kind = 0#usize
      then
        do
        let v1 := index_mut_back1 { s with «open» := i3 }
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            coordinator.Stored) v1 b
        let i4 := alloc.vec.Vec.len s1.attempts
        if «name».index < i4
        then
          let (s2, index_mut_back2) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              coordinator.Stored) v1 b
          let (_, index_mut_back3) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Option coordinator.Kept)) s2.attempts «name».index
          let v2 := index_mut_back3 none
          ok (index_mut_back2 { s2 with attempts := v2 })
        else ok v1
      else ok (index_mut_back1 { s with «open» := i3 })
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Stored) v b
    if s1.open = 0#usize
    then
      let (_, v1) ← alloc.vec.Vec.remove Global v b
      let a := index_mut_back i2
      coordinator.Coordinator.owe_drop
        { self with counts := { self.counts with spent := a }, batches := v1 }
        «name»
    else
      let a := index_mut_back i2
      ok { self with counts := { self.counts with spent := a }, batches := v }
  else ok self

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::three]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.three
  (self : coordinator.Coordinator) : Result Bool := do
  profile.Form.Insts.CoreCmpPartialEqForm.eq self.group.profile.form
    profile.Form.Three

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::spend_at]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.spend_at
  (self : coordinator.Coordinator) (run : coordinator.Run) (i : Std.Usize)
  (keep : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let (self1, run1) ←
    if i < keep
    then
      do
      let (n, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
          view.Name)) run.positions i
      let self2 ← coordinator.Coordinator.spend self 0#usize n
      ok (self2, run)
    else ok (self, run)
  let b ← coordinator.Coordinator.three self1
  if b
  then
    if i < keep
    then
      let (_, n) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
          view.Name)) run1.positions i
      coordinator.Coordinator.spend self1 1#usize n
    else
      let i1 ← run1.named + run1.asked
      if i < i1
      then
        let (_, n) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name
            × view.Name)) run1.positions i
        coordinator.Coordinator.spend self1 1#usize n
      else ok self1
  else ok self1

/-- [frazil::coordinator::put_first]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.put_first
  (free : alloc.vec.Vec view.Name) (names : alloc.vec.Vec view.Name) :
  Result (alloc.vec.Vec view.Name)
  := do
  let s := alloc.vec.Vec.deref free
  alloc.vec.Vec.extend_from_slice view.Name.Insts.CoreCloneClone names s

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::end]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.end_loop0.body
  (v : alloc.vec.Vec (view.Name × view.Name)) (masked : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (three : Bool)
  (attempts : alloc.vec.Vec view.Name) (kits : alloc.vec.Vec view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    view.Name) × (alloc.vec.Vec view.Name)) ((alloc.vec.Vec view.Name) ×
    (alloc.vec.Vec view.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (attempts, kits))
  | some i =>
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        view.Name)) v i
    let attempts1 ← alloc.vec.Vec.push attempts n
    if three
    then
      if i >= masked
      then
        let (_, n1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name
            × view.Name)) v i
        let kits1 ← alloc.vec.Vec.push kits n1
        ok (cont (iter1, true, attempts1, kits1))
      else ok (cont (iter1, true, attempts1, kits))
    else ok (cont (iter1, false, attempts1, kits))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::end]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.end_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (view.Name × view.Name)) (three : Bool)
  (masked : Std.Usize) (attempts : alloc.vec.Vec view.Name)
  (kits : alloc.vec.Vec view.Name) :
  Result ((alloc.vec.Vec view.Name) × (alloc.vec.Vec view.Name))
  := do
  loop
    (fun (iter1, three1, attempts1, kits1) =>
      coordinator.Coordinator.end_loop0.body v masked iter1 three1 attempts1
      kits1)
    (iter, three, attempts, kits)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::end]: loop body 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.end_loop1.body
  (n : view.Name) (v : alloc.vec.Vec (view.Name × view.Name))
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v3 : alloc.vec.Vec view.Picked) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (p : (Bool × Bool)) (b : Bool) (i3 : Std.Usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (keep : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i4 ← count - 1#usize
    let i5 ← i4 - k
    let self1 ←
      coordinator.Coordinator.spend_at self
        {
          coin := n,
          positions := v,
          first := a,
          d := a1,
          shown := v1,
          chains := v2,
          picks := v3,
          named := i,
          asked := i1,
          opened := i2,
          sealed := p,
          index := b,
          zeros := i3,
          due := v4
        } i5 keep
    ok (cont (iter1, self1))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::end]: loop 1:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.end_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (n : view.Name) (v : alloc.vec.Vec (view.Name × view.Name))
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v3 : alloc.vec.Vec view.Picked) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (p : (Bool × Bool)) (b : Bool) (i3 : Std.Usize)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (keep : Std.Usize)
  (count : Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.end_loop1.body n v a a1 v1
      v2 v3 i i1 i2 p b i3 v4 keep count iter1 self1)
    (iter, self)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::end]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.end
  (self : coordinator.Coordinator) (run : coordinator.Run) (keep : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let three ← coordinator.Coordinator.three self
  let count := alloc.vec.Vec.len run.positions
  let masked ← run.named + run.asked
  let (attempts, kits) ←
    coordinator.Coordinator.end_loop0 { start := keep, «end» := count }
      run.positions three masked (alloc.vec.Vec.new view.Name)
      (alloc.vec.Vec.new view.Name)
  let (v, index_mut_back) ← Array.index_mut_usize self.free 0#usize
  let v1 ← coordinator.put_first v attempts
  let a := index_mut_back v1
  let (v2, index_mut_back1) ← Array.index_mut_usize a 1#usize
  let v3 ← coordinator.put_first v2 kits
  let a1 := index_mut_back1 v3
  let self1 ←
    coordinator.Coordinator.end_loop1 { start := 0#usize, «end» := count }
      { self with free := a1 } run.coin run.positions run.first run.d 
      run.shown run.chains run.picks run.named run.asked run.opened run.sealed
      run.index run.zeros run.due keep count
  coordinator.Coordinator.spend self1 2#usize run.coin

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::position]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.position
  (self : coordinator.Coordinator)
  (positions : alloc.vec.Vec (view.Name × view.Name))
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) :
  Result (Bool × coordinator.Coordinator × (alloc.vec.Vec (view.Name ×
    view.Name)) × (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)))
  := do
  let (v, index_mut_back) ← Array.index_mut_usize self.free 0#usize
  let (attempt, v1) ← alloc.vec.Vec.remove Global v 0#usize
  let a := index_mut_back v1
  let b ← coordinator.Coordinator.three { self with free := a }
  let (a1, kit) ←
    if b
    then
      do
      let (v2, index_mut_back1) ← Array.index_mut_usize a 1#usize
      let (kit1, v3) ← alloc.vec.Vec.remove Global v2 0#usize
      let a2 := index_mut_back1 v3
      ok (a2, kit1)
    else ok (a, attempt)
  let o ← coordinator.Coordinator.kept { self with free := a1 } attempt
  match o with
  | none => ok (false, { self with free := a1 }, positions, digests)
  | some kept =>
    let digests1 ← alloc.vec.Vec.push digests (kept.d, kit)
    let positions1 ← alloc.vec.Vec.push positions (attempt, kit)
    ok (true, { self with free := a1 }, positions1, digests1)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::free]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.impl.free
  (self : coordinator.Coordinator) : Result (Array Std.Usize 3#usize) := do
  let v ← Array.index_usize self.free 0#usize
  let i := alloc.vec.Vec.len v
  let v1 ← Array.index_usize self.free 1#usize
  let i1 := alloc.vec.Vec.len v1
  let v2 ← Array.index_usize self.free 2#usize
  let i2 := alloc.vec.Vec.len v2
  ok (Array.make 3#usize [ i, i1, i2 ])

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::resume]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.resume_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (positions : alloc.vec.Vec (view.Name × view.Name))
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) (held : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (view.Name × view.Name)) ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) × Bool)
    (coordinator.Coordinator × (alloc.vec.Vec (view.Name × view.Name)) ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, positions, digests, held))
  | some _ =>
    if held
    then
      let (held1, self1, positions1, digests1) ←
        coordinator.Coordinator.position self positions digests
      ok (cont (iter1, self1, positions1, digests1, held1))
    else ok (cont (iter1, self, positions, digests, false))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::resume]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.resume_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (positions : alloc.vec.Vec (view.Name × view.Name))
  (digests : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) (held : Bool)
  :
  Result (coordinator.Coordinator × (alloc.vec.Vec (view.Name × view.Name)) ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) × Bool)
  := do
  loop
    (fun (iter1, self1, positions1, digests1, held1) =>
      coordinator.Coordinator.resume_loop.body iter1 self1 positions1 digests1
      held1)
    (iter, self, positions, digests, held)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::resume]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.resume
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let b := core.option.Option.is_none self.run
  match self.task with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some p =>
    if b
    then
      let (signers, mu) := p
      let free ← coordinator.Coordinator.impl.free self
      let i ← Array.index_usize free 0#usize
      let i1 ←
        core.cmp.Ord.min.trait_default core.cmp.OrdUsize self.schedule.length i
      let b1 ← coordinator.Coordinator.three self
      let i2 ←
        if b1
        then Array.index_usize free 1#usize
        else Array.index_usize free 0#usize
      let count ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
      if count < self.schedule.least
      then ok (core.result.Result.Ok coordinator.Turn.Empty, self)
      else
        let i3 ← Array.index_usize free 2#usize
        if i3 = 0#usize
        then ok (core.result.Result.Ok coordinator.Turn.Empty, self)
        else
          let (v, index_mut_back) ← Array.index_mut_usize self.free 2#usize
          let (coin, v1) ← alloc.vec.Vec.remove Global v 0#usize
          let a := index_mut_back v1
          let (self1, positions, digests, held) ←
            coordinator.Coordinator.resume_loop
              { start := 0#usize, «end» := count } { self with free := a }
              (alloc.vec.Vec.new (view.Name × view.Name)) (alloc.vec.Vec.new
              ((Array Std.U8 64#usize) × view.Name)) true
          if held
          then
            let s := alloc.vec.Vec.deref digests
            let first ← view.list self1.group signers mu coin s
            let first1 ← coordinator.levers.Coordinator.formed self1 first
            let s1 := alloc.vec.Vec.deref positions
            let (out, self2) ←
              coordinator.levers.Coordinator.send_list self1 signers coin s1
            let b2 ← sealed.Profile.sealed self2.group.profile
            let b3 ← sealed.Profile.sealed self2.group.profile
            let b4 : Bool ←
              if b3
              then do
                   let i4 ← rule.TAGS
                   rule.holds self2.without i4
              else ok false
            let i4 ← rule.ZEROS
            let b5 ← rule.holds self2.without i4
            let i5 ← lift (UScalar.cast_fromBool .Usize b5)
            let i6 ← view.ZEROS * i5
            let i7 ← self2.counts.lists + 1#u64
            ok (core.result.Result.Ok (coordinator.Turn.List out),
              {
                self2
                  with
                  counts := { self2.counts with lists := i7 },
                  run :=
                    (some
                      {
                        coin,
                        positions,
                        first := first1,
                        d := first1,
                        shown := (alloc.vec.Vec.new Std.U8),
                        chains := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
                        picks := (alloc.vec.Vec.new view.Picked),
                        named := 0#usize,
                        asked := 0#usize,
                        opened := 0#usize,
                        sealed := (b2, b4),
                        index := self2.index,
                        zeros := i6,
                        due := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                      })
              })
          else ok (core.result.Result.Err seed_engine.Abort.Used, self1)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [frazil::coordinator::levers::{frazil::coordinator::Coordinator}::responded]:
    Source: 'frazil/src/coordinator/levers.rs' -/
def _root_.frazil.coordinator.levers.Coordinator.responded
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (signature : Option (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let self1 ← coordinator.Coordinator.end self run run.opened
  match signature with
  | none => coordinator.Coordinator.resume self1
  | some signature1 =>
    ok (core.result.Result.Ok (coordinator.Turn.Signed signature1),
      { self1 with task := none })

/-- [frazil::coordinator::{impl core::clone::Clone for frazil::coordinator::Schedule}::clone]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Schedule.Insts.CoreCloneClone.clone
  (self : coordinator.Schedule) : Result coordinator.Schedule := do
  ok self

/-- Trait implementation: [frazil::coordinator::{impl core::clone::Clone for frazil::coordinator::Schedule}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Schedule.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Schedule := {
  clone := coordinator.Schedule.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::coordinator::{impl core::marker::Copy for frazil::coordinator::Schedule}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Schedule.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Schedule := {
  cloneInst := coordinator.Schedule.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::coordinator::{impl core::marker::StructuralPartialEq for frazil::coordinator::Schedule}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Schedule.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Schedule := {
}

/-- [frazil::coordinator::{impl core::cmp::PartialEq<frazil::coordinator::Schedule> for frazil::coordinator::Schedule}::eq]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Schedule.Insts.CoreCmpPartialEqSchedule.eq
  (self : coordinator.Schedule) (other : coordinator.Schedule) :
  Result Bool
  := do
  if self.width = other.width
  then
    if self.ahead = other.ahead
    then
      if self.length = other.length
      then ok (self.least = other.least)
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil::coordinator::{impl core::cmp::PartialEq<frazil::coordinator::Schedule> for frazil::coordinator::Schedule}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Schedule.Insts.CoreCmpPartialEqSchedule :
  core.cmp.PartialEq coordinator.Schedule coordinator.Schedule := {
  eq := coordinator.Schedule.Insts.CoreCmpPartialEqSchedule.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Schedule.Insts.CoreCmpPartialEqSchedule
}

/-- [frazil::coordinator::{impl core::cmp::Eq for frazil::coordinator::Schedule}::assert_fields_are_eq]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Schedule.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Schedule) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::coordinator::{impl core::cmp::Eq for frazil::coordinator::Schedule}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Schedule.Insts.CoreCmpEq : core.cmp.Eq coordinator.Schedule
  := {
  partialEqInst := coordinator.Schedule.Insts.CoreCmpPartialEqSchedule
  assert_fields_are_eq :=
    coordinator.Schedule.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil::coordinator::{frazil::coordinator::Schedule}::fits]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Schedule.fits (self : coordinator.Schedule) : Result Bool := do
  let steps : Bool ←
    if 0#usize < self.width
    then
      if self.width <= profile.MOST_POSITIONS
      then ok (self.ahead <= profile.MOST_POSITIONS)
      else ok false
    else ok false
  if steps
  then
    if 0#usize < self.least
    then
      if self.least <= self.length
      then ok (self.length <= profile.MOST_POSITIONS)
      else ok false
    else ok false
  else ok false

/-- [frazil::coordinator::{impl core::clone::Clone for frazil::coordinator::Counts}::clone]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Counts.Insts.CoreCloneClone.clone
  (self : coordinator.Counts) : Result coordinator.Counts := do
  ok self

/-- Trait implementation: [frazil::coordinator::{impl core::clone::Clone for frazil::coordinator::Counts}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Counts.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Counts := {
  clone := coordinator.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::coordinator::{impl core::marker::Copy for frazil::coordinator::Counts}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Counts.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Counts := {
  cloneInst := coordinator.Counts.Insts.CoreCloneClone
}

/-- [frazil::coordinator::{impl core::default::Default for frazil::coordinator::Counts}::default]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Counts.Insts.CoreDefaultDefault.default
  : Result coordinator.Counts := do
  let a ← core.default.DefaultArray.default 3#usize core.default.DefaultU64
  ok
    {
      lists := (core.default.DefaultU64.default),
      masked := (core.default.DefaultU64.default),
      bodies := (core.default.DefaultU64.default),
      tested := (core.default.DefaultU64.default),
      passed := (core.default.DefaultU64.default),
      spent := a
    }

/-- Trait implementation: [frazil::coordinator::{impl core::default::Default for frazil::coordinator::Counts}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Counts.Insts.CoreDefaultDefault : core.default.Default
  coordinator.Counts := {
  default := coordinator.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil::coordinator::{impl core::marker::StructuralPartialEq for frazil::coordinator::Counts}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Counts := {
}

/-- [frazil::coordinator::{impl core::cmp::PartialEq<frazil::coordinator::Counts> for frazil::coordinator::Counts}::eq]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : coordinator.Counts) (other : coordinator.Counts) : Result Bool := do
  if self.lists = other.lists
  then
    if self.masked = other.masked
    then
      if self.bodies = other.bodies
      then
        if self.tested = other.tested
        then
          if self.passed = other.passed
          then
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
              self.spent other.spent
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil::coordinator::{impl core::cmp::PartialEq<frazil::coordinator::Counts> for frazil::coordinator::Counts}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Counts.Insts.CoreCmpPartialEqCounts : core.cmp.PartialEq
  coordinator.Counts coordinator.Counts := {
  eq := coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [frazil::coordinator::{impl core::cmp::Eq for frazil::coordinator::Counts}::assert_fields_are_eq]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::coordinator::{impl core::cmp::Eq for frazil::coordinator::Counts}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Counts.Insts.CoreCmpEq : core.cmp.Eq coordinator.Counts := {
  partialEqInst := coordinator.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq :=
    coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil::coordinator::{impl core::clone::Clone for frazil::coordinator::Parts}::clone]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Parts.Insts.CoreCloneClone.clone
  (self : coordinator.Parts) : Result coordinator.Parts := do
  ok self

/-- Trait implementation: [frazil::coordinator::{impl core::clone::Clone for frazil::coordinator::Parts}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Parts.Insts.CoreCloneClone : core.clone.Clone coordinator.Parts
  := {
  clone := coordinator.Parts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::coordinator::{impl core::marker::Copy for frazil::coordinator::Parts}]
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.Parts.Insts.CoreMarkerCopy : core.marker.Copy coordinator.Parts
  := {
  cloneInst := coordinator.Parts.Insts.CoreCloneClone
}

/-- [frazil::coordinator::sized]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.sized_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    ok (cont (iter1, good && (i = len)))

/-- [frazil::coordinator::sized]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.sized_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => coordinator.sized_loop.body messages len iter1
      good1)
    (iter, good)

/-- [frazil::coordinator::sized]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.sized
  (messages : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (len : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len messages
  let i1 := Slice.len messages
  coordinator.sized_loop { start := 0#usize, «end» := i1 } messages len (i =
    count)

/-- [frazil::coordinator::table_bytes]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.table_bytes
  (p : profile.Profile) (order : items.Order) (attempt : Std.Usize)
  (j : Std.Usize) :
  Result Std.Usize
  := do
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
  if b
  then ok 0#usize
  else garble.sent_bytes p order.turn attempt j

/-- [frazil::coordinator::commit_bytes]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.commit_bytes_loop.body
  (p : profile.Profile) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (b : Bool) (i3 : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize)) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i4 ← commit.sent_bytes p a j
    let i5 ← Array.index_usize out 0#usize
    let i6 ← i5 + i4
    let out1 ← Array.update out 0#usize i6
    let i7 ←
      coordinator.table_bytes p
        { attempts := i, kits := i1, coins := i2, short := b, turn := i3 } a j
    let i8 ← Array.index_usize out1 1#usize
    let i9 ← i8 + i7
    let a1 ← Array.update out1 1#usize i9
    ok (cont (iter1, a1))

/-- [frazil::coordinator::commit_bytes]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.commit_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize) (j : Std.Usize)
  (out : Array Std.Usize 2#usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.commit_bytes_loop.body p i i1 i2 b i3 j
      iter1 out1)
    (iter, out)

/-- [frazil::coordinator::commit_bytes]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.commit_bytes
  (p : profile.Profile) (order : items.Order) (j : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  let out := Array.repeat 2#usize 0#usize
  coordinator.commit_bytes_loop { start := 0#usize, «end» := order.attempts } p
    order.attempts order.kits order.coins order.short order.turn j out

/-- [frazil::coordinator::starts]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.starts_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (order : items.Order)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × Bool) ((alloc.vec.Vec (Array Std.Usize 2#usize)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let bytes ←
      coordinator.commit_bytes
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
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } order j
    let v ← Slice.index_usize messages j
    let i10 := alloc.vec.Vec.len v
    let i11 ← Array.index_usize bytes 0#usize
    let i12 ← Array.index_usize bytes 1#usize
    let i13 ← i11 + i12
    let i14 ← Array.index_usize bytes 0#usize
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ 0#usize, i14 ] : Array
        Std.Usize 2#usize)
    ok (cont (iter1, out1, good && (i10 = i13)))

/-- [frazil::coordinator::starts]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.starts_loop
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (order : items.Order) (messages : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) (good : Bool) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => coordinator.starts_loop.body f i i1 i2 i3 a i4
      r i5 i6 b s i7 i8 b1 g i9 order messages iter1 out1 good1)
    (iter, out, good)

/-- [frazil::coordinator::starts]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.starts
  (p : profile.Profile) (order : items.Order)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let i := Slice.len messages
  if i != p.n
  then ok none
  else
    let out := alloc.vec.Vec.with_capacity (Array Std.Usize 2#usize) p.n
    let (out1, good) ←
      coordinator.starts_loop { start := 0#usize, «end» := p.n } p.form 
        p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late
        p.seeds p.cheaters p.signers p.firm p.guards p.levers order messages
        out true
    if good
    then ok (some out1)
    else ok none

/-- [frazil::coordinator::next_parts]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.next_parts_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (attempt : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (order : items.Order)
  (iter : core.ops.range.Range Std.Usize)
  («at» : Slice (Array Std.Usize 2#usize))
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (tables1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((Slice (Array Std.Usize 2#usize))
    × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», sums, tables1))
  | some j =>
    let a1 ← Slice.index_usize «at» j
    let x ← Array.index_usize a1 0#usize
    let a2 ← Slice.index_usize «at» j
    let y ← Array.index_usize a2 1#usize
    let first ←
      commit.sent_bytes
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
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } attempt j
    let second ←
      coordinator.table_bytes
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
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } order attempt j
    let v ← Slice.index_usize messages j
    let i10 ← x + first
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := x, «end» := i10 }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let sums1 ← alloc.vec.Vec.push sums v1
    let v2 ← Slice.index_usize messages j
    let i11 ← y + second
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v2 { start := y, «end» := i11 }
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    let tables2 ← alloc.vec.Vec.push tables1 v3
    let i12 ← x + first
    let i13 ← y + second
    let s3 ←
      Slice.update «at» j (Array.make 2#usize [ i12, i13 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, s3, sums1, tables2))

/-- [frazil::coordinator::next_parts]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.next_parts_loop
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r : profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : profile.Seeds) (i7 : Std.Usize)
  (i8 : Std.U32) (b1 : Bool) (g : sealed.Guards) (i9 : Std.U8)
  (attempt : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  («at» : Slice (Array Std.Usize 2#usize)) (order : items.Order)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (tables1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((Slice (Array Std.Usize 2#usize)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, at1, sums1, tables2) => coordinator.next_parts_loop.body f i
      i1 i2 i3 a i4 r i5 i6 b s i7 i8 b1 g i9 attempt messages order iter1 at1
      sums1 tables2)
    (iter, «at», sums, tables1)

/-- [frazil::coordinator::next_parts]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.next_parts
  (p : profile.Profile) (p1 : (items.Order × Std.Usize))
  (messages : Slice (alloc.vec.Vec Std.U8))
  («at» : Slice (Array Std.Usize 2#usize)) :
  Result (((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) × (Slice (Array Std.Usize 2#usize)))
  := do
  let (order, attempt) := p1
  let sums := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) p.n
  let tables1 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) p.n
  let (at1, sums1, tables2) ←
    coordinator.next_parts_loop { start := 0#usize, «end» := p.n } p.form 
      p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late 
      p.seeds p.cheaters p.signers p.firm p.guards p.levers attempt messages
      «at» order sums tables1
  ok ((sums1, tables2), at1)

/-- [frazil::coordinator::left]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.left
  (p : profile.Profile) (turn : Std.Usize) (attempt : Std.Usize)
  (tables1 : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option garble.Left) seed_engine.Abort)
  := do
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
  if b
  then ok (core.result.Result.Ok none)
  else
    let r ← garble.keep p turn attempt tables1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (some val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option garble.Left) (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil::coordinator::keep]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.keep_loop.body
  (w : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (wide : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) w i
    let i2 ← lift (UScalar.cast .U32 i1)
    let wide1 ← alloc.vec.Vec.push wide i2
    ok (cont (iter1, wide1))

/-- [frazil::coordinator::keep]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.keep_loop
  (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec Std.U16)
  (wide : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, wide1) => coordinator.keep_loop.body w iter1 wide1)
    (iter, wide)

/-- [frazil::coordinator::keep]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.keep
  (group : key.Group) (p : (view.Name × Std.Usize))
  (p1 : ((Slice (alloc.vec.Vec Std.U8)) × (Slice (alloc.vec.Vec Std.U8))))
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result coordinator.Kept seed_engine.Abort) ×
    (alloc.vec.Vec Std.U8))
  := do
  let («name», turn) := p
  let (sums, tables1) := p1
  let r ← commit.add group «name».index sums
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (e, w) := val
    let r1 ← coordinator.left group.profile turn «name».index tables1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := alloc.vec.Vec.len w
      let wide := alloc.vec.Vec.with_capacity Std.U32 i
      let «from» := alloc.vec.Vec.len out
      let i1 := alloc.vec.Vec.len w
      let wide1 ←
        coordinator.keep_loop { start := 0#usize, «end» := i1 } w wide
      let s := alloc.vec.Vec.deref wide1
      let out1 ← seed_engine.wire.put_values out s 14#usize
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) out1 { start := «from» }
      let a ← view.attempt «name» s1
      ok (core.result.Result.Ok { e, w, d := a, left := val1 }, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Kept (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.Kept (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, out)

/-- [frazil::coordinator::keep_all]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.keep_all_loop.body
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a4 : Array Std.U8 64#usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (digest : Array Std.U8 64#usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  («at» : alloc.vec.Vec (Array Std.Usize 2#usize))
  (attempts : alloc.vec.Vec (Option coordinator.Kept))
  (refused : Option seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec
    (Option coordinator.Kept)) × (Option seed_engine.Abort)) ((alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Option coordinator.Kept)) × (Option
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, attempts, refused))
  | some a5 =>
    let b1 := core.option.Option.is_none refused
    if b1
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «at»)
      let ((sums, tables1), s1) ←
        coordinator.next_parts p
          ({ attempts := i, kits := i1, coins := i2, short := b, turn := i3 },
          a5) messages s
      let s2 := alloc.vec.Vec.deref sums
      let s3 := alloc.vec.Vec.deref tables1
      let (r, out1) ←
        coordinator.keep
          {
            profile := p,
            holders := a,
            setup := a1,
            kid := a2,
            pk := v,
            t := a3,
            a := m,
            tr := a4
          } ({ batch := digest, index := a5 }, i3) (s2, s3) out
      match r with
      | core.result.Result.Ok kept =>
        let attempts1 ← alloc.vec.Vec.push attempts (some kept)
        let at1 := deref_mut_back s1
        ok (cont (iter1, out1, at1, attempts1, refused))
      | core.result.Result.Err why =>
        let at1 := deref_mut_back s1
        ok (cont (iter1, out1, at1, attempts, some why))
    else ok (cont (iter1, out, «at», attempts, refused))

/-- [frazil::coordinator::keep_all]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.keep_all_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a3 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a4 : Array Std.U8 64#usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) (digest : Array Std.U8 64#usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (b : Bool) (i3 : Std.Usize)
  («at» : alloc.vec.Vec (Array Std.Usize 2#usize))
  (attempts : alloc.vec.Vec (Option coordinator.Kept))
  (refused : Option seed_engine.Abort) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Option coordinator.Kept)) ×
    (Option seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, at1, attempts1, refused1) =>
      coordinator.keep_all_loop.body p a a1 a2 v a3 m a4 messages digest i i1
      i2 b i3 iter1 out1 at1 attempts1 refused1)
    (iter, out, «at», attempts, refused)

/-- [frazil::coordinator::keep_all]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.keep_all
  (group : key.Group) (p : ((Array Std.U8 64#usize) × items.Order))
  (messages : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec (Option coordinator.Kept))
    seed_engine.Abort) × (alloc.vec.Vec Std.U8))
  := do
  let (digest, order) := p
  let o ← coordinator.starts group.profile order messages
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed, out)
  | some «at» =>
    let (out1, attempts, refused) ←
      coordinator.keep_all_loop { start := 0#usize, «end» := order.attempts }
        group.profile group.holders group.setup group.kid group.pk group.t
        group.a group.tr messages out digest order.attempts order.kits
        order.coins order.short order.turn «at» (alloc.vec.Vec.new (Option
        coordinator.Kept)) none
    match refused with
    | none => ok (core.result.Result.Ok attempts, out1)
    | some why => ok (core.result.Result.Err why, out1)

/-- [frazil::coordinator::name_all]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.name_all_loop.body
  (digest : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (free : alloc.vec.Vec view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    view.Name)) (alloc.vec.Vec view.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done free)
  | some index =>
    let free1 ←
      alloc.vec.Vec.push free ({ batch := digest, index } : view.Name)
    ok (cont (iter1, free1))

/-- [frazil::coordinator::name_all]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.name_all_loop
  (iter : core.ops.range.Range Std.Usize) (free : alloc.vec.Vec view.Name)
  (digest : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec view.Name)
  := do
  loop
    (fun (iter1, free1) => coordinator.name_all_loop.body digest iter1 free1)
    (iter, free)

/-- [frazil::coordinator::name_all]:
    Source: 'frazil/src/coordinator.rs' -/
@[reducible]
def _root_.frazil.coordinator.name_all
  (free : alloc.vec.Vec view.Name) (digest : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec view.Name)
  := do
  coordinator.name_all_loop { start := 0#usize, «end» := count } free digest

/-- [frazil::coordinator::waits]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.waits
  (found : core.result.Result (Option coordinator.Passed) seed_engine.Abort) :
  Result Bool
  := do
  match found with
  | core.result.Result.Ok o =>
    match o with
    | none => ok true
    | some _ => ok false
  | core.result.Result.Err _ => ok false

/-- [frazil::coordinator::{frazil::coordinator::Run}::bytes]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Run.bytes
  (self : coordinator.Run) (p : profile.Profile) : Result Std.Usize := do
  let b ← coordinator.levers.Run.cuts self
  if b
  then coordinator.levers.Run.cut_bytes self p
  else
    let x ← coordinator.Run.parts self p
    let b1 ← alloc.vec.Vec.is_empty Global self.shown
    if b1
    then ok 64#usize
    else
      let i ← view.body_bytes p
      let i1 ← i * x.bodies
      let i2 ← x.first + i1
      let i3 ← seed_engine.wire.bytes x.masks 49#usize
      i2 + i3

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::of]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.of
  (group : key.Group) (terms : seed_engine.keys.Terms)
  (schedule : coordinator.Schedule) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  let s := alloc.vec.Vec.deref group.pk
  let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
  | some verifier =>
    if group.profile.firm
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let b ← profile.Profile.valid group.profile
      if b
      then
        let b1 ← profile.Profile.fits group.profile terms
        if b1
        then
          let b2 ← coordinator.Schedule.fits schedule
          if b2
          then
            let g ← key.Group.Insts.CoreCloneClone.clone group
            let ot ← view.offsets group
            let c ← coordinator.Counts.Insts.CoreDefaultDefault.default
            let v ←
              alloc.vec.from_elem (core.clone.CloneallocvecVec
                core.clone.CloneU8) (alloc.vec.Vec.new Std.U8) terms.n
            ok (core.result.Result.Ok
              {
                group := g,
                terms,
                table := ot,
                verifier,
                schedule,
                counts := c,
                batches := (alloc.vec.Vec.new coordinator.Stored),
                free :=
                  (Array.make 3#usize [
                    alloc.vec.Vec.new view.Name, alloc.vec.Vec.new view.Name,
                    alloc.vec.Vec.new view.Name
                    ]),
                owed := v,
                work := none,
                turn := 0#usize,
                task := none,
                run := none,
                held := (alloc.vec.Vec.new Std.U8),
                without := 0#u64,
                index := false
              })
          else ok (core.result.Result.Err seed_engine.Abort.Order)
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::new]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.new
  (group : key.Group) (terms : seed_engine.keys.Terms)
  (schedule : coordinator.Schedule) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  let b ← profile.Profile.fixed group.profile
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else coordinator.Coordinator.of group terms schedule

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::for_signers]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.for_signers
  (group : key.Group) (terms : seed_engine.keys.Terms)
  (schedule : coordinator.Schedule) (names : fixed.Names) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  let b ← profile.Profile.valid group.profile
  if b
  then
    let b1 ← profile.Profile.serves group.profile names.signers
    if b1
    then
      let group1 ← key.Group.Insts.CoreCloneClone.clone group
      let r ←
        coordinator.Coordinator.of
          {
            group1
              with
              profile := { group1.profile with signers := names.signers }
          } terms schedule
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v ← fixed.Names.encode names
        ok (core.result.Result.Ok { val with held := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Coordinator (core.convert.FromSame seed_engine.Abort)
          residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::for_named]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.for_named
  (group : key.Group) (terms : seed_engine.keys.Terms)
  (schedule : coordinator.Schedule) (signers : Std.U32) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  let r ← coordinator.Coordinator.new group terms schedule
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ←
      sealed.Profile.with_guards group.profile (sealed.Guards.Signers signers)
    let b ←
      sealed.Guards.Insts.CoreCmpPartialEqGuards.eq group.profile.guards
        (sealed.Guards.Signers 0#u32)
    let good : Bool ←
      if b
      then if signers != 0#u32
           then profile.Profile.valid p
           else ok false
      else ok false
    if good
    then
      ok (core.result.Result.Ok
        { val with group := { val.group with profile := p } })
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      coordinator.Coordinator (core.convert.FromSame seed_engine.Abort)
      residual

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::schedule]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.impl.schedule
  (self : coordinator.Coordinator) : Result coordinator.Schedule := do
  ok self.schedule

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::reschedule]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.reschedule
  (self : coordinator.Coordinator) (schedule : coordinator.Schedule) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let b ← coordinator.Schedule.fits schedule
  if b
  then ok (core.result.Result.Ok (), { self with schedule })
  else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::order]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.order
  (self : coordinator.Coordinator) (attempts : Std.Usize) (short : Bool) :
  Result items.Order
  := do
  let free ← coordinator.Coordinator.impl.free self
  let i ← Array.index_usize free 0#usize
  let i1 ← attempts + i
  let i2 ← i1 + 1#usize
  let used ← lift (core.num.Usize.saturating_sub i2 self.schedule.least)
  let i3 ← used * 5#usize
  let i4 ← self.schedule.width + self.schedule.ahead
  let i5 ← i3 * i4
  let i6 ← core.num.Usize.div_ceil i5 8#usize
  let kits ← i6 + self.schedule.least
  let b ← coordinator.Coordinator.three self
  let kits1 ←
    if b
    then
      do
      let i7 ← Array.index_usize free 1#usize
      let i8 ← lift (core.num.Usize.saturating_sub kits i7)
      let i9 ← core.num.Usize.div_ceil i8 self.terms.slots
      i9 * self.terms.slots
    else ok 0#usize
  let i7 ← used * 5#usize
  let i8 ← core.num.Usize.div_ceil i7 8#usize
  let i9 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i8 1#usize
  let i10 ← Array.index_usize free 2#usize
  let coins ← lift (core.num.Usize.saturating_sub i9 i10)
  let i11 ← Array.index_usize items.MOST 1#usize
  let i12 ← i11 / self.terms.slots
  let i13 ← i12 * self.terms.slots
  let i14 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize kits1 i13
  let i15 ← Array.index_usize items.MOST 2#usize
  let i16 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize coins i15
  ok { attempts, kits := i14, coins := i16, short, turn := self.turn }

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::ask]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.ask_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some j =>
    let (v, self1) ← coordinator.Coordinator.pay self j
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, self1, out1))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::ask]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.ask_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  loop
    (fun (iter1, self1, out1) => coordinator.Coordinator.ask_loop.body iter1
      self1 out1)
    (iter, self, out)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::ask]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.ask
  (self : coordinator.Coordinator) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.owed
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := alloc.vec.Vec.len self.owed
  coordinator.Coordinator.ask_loop { start := 0#usize, «end» := i1 } self out

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::request]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.request_loop.body
  (salts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) all j
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let v ← Slice.index_usize salts j
    let s1 := alloc.vec.Vec.deref v
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let all1 := index_mut_back a1
    ok (cont (iter1, all1))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::request]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.request_loop
  (iter : core.ops.range.Range Std.Usize)
  (salts : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, all1) => coordinator.Coordinator.request_loop.body salts iter1
      all1)
    (iter, all)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::request]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.request
  (self : coordinator.Coordinator) (order : items.Order)
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len salts
  let all ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let b ← coordinator.sized salts self.group.profile.n 64#usize
  if b
  then
    let all1 ←
      coordinator.Coordinator.request_loop
        { start := 0#usize, «end» := self.group.profile.n } salts all
    let body ← items.Order.encode order
    let r ← sealed.body self.group.profile body
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← profile.Profile.all self.group.profile
      let r1 ← batch.plan self.group.profile self.terms order
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s := alloc.vec.Vec.deref self.held
        let a1 ←
          seed_engine.name.Request.name
            {
              kid := self.group.kid,
              setup := self.group.setup,
              preparers := i1,
              outsiders := 0#u32,
              body := val,
              salts := all1
            } s
        let r2 ← seed_engine.relay.Relay.new val1 a1
        let v ←
          seed_engine.name.Request.encode
            {
              kid := self.group.kid,
              setup := self.group.setup,
              preparers := i1,
              outsiders := 0#u32,
              body := val,
              salts := all1
            }
        ok (core.result.Result.Ok v, { self with work := (some (r2, order)) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::batch]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.batch
  (self : coordinator.Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some p =>
    let (relay, o) := p
    let (r, relay1) ← seed_engine.relay.Relay.round relay messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← seed_engine.relay.Relay.ended relay1
      ok (core.result.Result.Ok (val, b),
        { self with work := (some (relay1, o)) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
          (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, { self with work := (some (relay1, o)) })

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::repeats]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.repeats_loop.body
  (v : alloc.vec.Vec coordinator.Stored) (digest : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Stored) v b
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
        { «end» := 8#usize }
    let b1 ← stock.begins s.digest s1
    ok (cont (iter1, out || b1))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::repeats]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.repeats_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.Stored) (digest : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.repeats_loop.body v digest
      iter1 out1)
    (iter, out)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::repeats]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.repeats
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.batches
  coordinator.Coordinator.repeats_loop { start := 0#usize, «end» := i }
    self.batches digest false

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::add]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.add
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (order : items.Order) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
      { «end» := 8#usize }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let (r, out1) ← coordinator.keep_all self.group (digest, order) messages out
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (v, index_mut_back) ← Array.index_mut_usize self.free 0#usize
    let v1 ← coordinator.name_all v digest order.attempts
    let a := index_mut_back v1
    let (v2, index_mut_back1) ← Array.index_mut_usize a 1#usize
    let v3 ← coordinator.name_all v2 digest order.kits
    let a1 := index_mut_back1 v3
    let (v4, index_mut_back2) ← Array.index_mut_usize a1 2#usize
    let v5 ← coordinator.name_all v4 digest order.coins
    let i ← order.attempts + order.kits
    let i1 ← i + order.coins
    let v6 ←
      alloc.vec.Vec.push self.batches
        ({ digest, attempts := val, «open» := i1 } : coordinator.Stored)
    let b ← profile.Profile.spreads self.group.profile
    let (p, p1, step) ←
      if b
      then
        do
        let i2 ← 2#usize * self.group.profile.f
        let step1 ← i2 + 1#usize
        ok (self.group.profile, self.group.profile, step1)
      else ok (self.group.profile, self.group.profile, 0#usize)
    let a2 := index_mut_back2 v5
    let b1 ←
      coordinator.Coordinator.three
        {
          self
            with
            group := { self.group with profile := p },
            batches := v6,
            free := a2
        }
    let step1 ←
      if b1
      then ok step
      else
        do
        let i2 ← profile.Profile.impl.late p1
        let i3 ← i2 + 1#usize
        order.attempts * i3
    let i2 ← order.turn + step1
    let i3 ← i2 % p1.n
    ok (core.result.Result.Ok out1,
      {
        self
          with
          group := { self.group with profile := p },
          batches := v6,
          free := a2,
          turn := i3
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::committed]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.committed
  (self : coordinator.Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with work := o1 })
  | some p =>
    let (relay, order) := p
    let b ← seed_engine.relay.Relay.ended relay
    if b
    then
      let digest ← seed_engine.relay.Relay.digest relay
      let b1 ← coordinator.Coordinator.repeats { self with work := o1 } digest
      if b1
      then
        ok (core.result.Result.Err seed_engine.Abort.Used,
          { self with work := o1 })
      else
        let (out, self1) ←
          coordinator.Coordinator.add { self with work := o1 } digest order
            messages
        let b2 ← core.result.Result.is_err out
        if b2
        then
          let self2 ←
            coordinator.Coordinator.owe_drop self1
              { batch := digest, index := 0#usize }
          ok (out, self2)
        else ok (out, self1)
    else
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with work := o1 })

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::fail]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.fail
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none => ok { self with work := o1 }
  | some p =>
    let (relay, _) := p
    let b ← seed_engine.relay.Relay.ended relay
    if b
    then
      let digest ← seed_engine.relay.Relay.digest relay
      let b1 ← coordinator.Coordinator.repeats { self with work := o1 } digest
      if b1
      then ok { self with work := o1 }
      else
        coordinator.Coordinator.owe_drop { self with work := o1 }
          { batch := digest, index := 0#usize }
    else ok { self with work := o1 }

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::discard]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.discard
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) self.terms.n
  ok
    {
      self
        with
        batches := (alloc.vec.Vec.new coordinator.Stored),
        free :=
          (Array.make 3#usize [
            alloc.vec.Vec.new view.Name, alloc.vec.Vec.new view.Name,
            alloc.vec.Vec.new view.Name
            ]),
        owed := v,
        work := none,
        task := none,
        run := none
    }

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::signers]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.signers
  (self : coordinator.Coordinator) : Result (alloc.vec.Vec Std.Usize) := do
  match self.task with
  | none => ok (alloc.vec.Vec.new Std.Usize)
  | some p => let (signers, _) := p
              seed_engine.program.members signers

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::show]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.show_loop.body
  (run : coordinator.Run) (keys : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) (coordinator.Coordinator × coordinator.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, run))
  | some i =>
    let i1 ← run.opened - 1#usize
    let i2 ← lift (UScalar.cast .U8 i1)
    let s ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
    let v ← Slice.index_usize keys i
    let s1 := alloc.vec.Vec.deref v
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let owed ← coordinator.entry view.SHOW run.coin s2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) self.owed i3
    let s3 := alloc.vec.Vec.deref owed
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s3
    let v3 := index_mut_back v2
    ok (cont (iter1, { self with owed := v3 }))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::show]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.show_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (run : coordinator.Run) (keys : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec Std.Usize) :
  Result (coordinator.Coordinator × coordinator.Run)
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.show_loop.body run keys all
      iter1 self1)
    (iter, self)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::show]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.show
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result coordinator.Coordinator
  := do
  let all ← coordinator.Coordinator.signers self
  let i := alloc.vec.Vec.len all
  let (self1, run1) ←
    coordinator.Coordinator.show_loop { start := 0#usize, «end» := i } self run
      keys all
  coordinator.Coordinator.end self1 run1 run1.opened

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::close]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.close_loop.body
  (all : alloc.vec.Vec Std.Usize) (owed : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        i
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) self.owed i1
    let s := alloc.vec.Vec.deref owed
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let v2 := index_mut_back v1
    ok (cont (iter1, { self with owed := v2 }))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::close]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.close_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (all : alloc.vec.Vec Std.Usize) (owed : alloc.vec.Vec Std.U8) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.close_loop.body all owed
      iter1 self1)
    (iter, self)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::close]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.close
  (self : coordinator.Coordinator) (run : coordinator.Run) :
  Result coordinator.Coordinator
  := do
  let b ← alloc.vec.Vec.is_empty Global run.due
  if b
  then
    let all ← coordinator.Coordinator.signers self
    let s ← lift (Array.to_slice (Std.Array.empty (Slice Std.U8)))
    let owed ← coordinator.entry view.CLOSE run.coin s
    let i := alloc.vec.Vec.len all
    let self1 ←
      coordinator.Coordinator.close_loop { start := 0#usize, «end» := i } self
        all owed
    let i1 := alloc.vec.Vec.len run.positions
    coordinator.Coordinator.end self1 run i1
  else
    let s := alloc.vec.Vec.deref run.due
    coordinator.Coordinator.show self run s

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::abandon]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.abandon
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (o, o1) := core.option.Option.take self.run
  match o with
  | none => ok { self with run := o1 }
  | some run => coordinator.Coordinator.close { self with run := o1 } run

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::begin]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.begin
  (self : coordinator.Coordinator) (signers : Std.U32) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let o ← mldsa.hash.mu self.group.tr ctx message
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  | some mu =>
    let b ← profile.Profile.fixed self.group.profile
    let (p, p1, other) ←
      if b
      then
        ok (self.group.profile, self.group.profile, signers !=
          self.group.profile.signers)
      else ok (self.group.profile, self.group.profile, false)
    let i ← profile.Profile.all p1
    let i1 ← lift (~~~ i)
    let i2 ← lift (signers &&& i1)
    if i2 != 0#u32
    then
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with group := { self.group with profile := p } })
    else
      let i3 ← core.num.U32.count_ones signers
      let i4 ← lift (UScalar.cast .Usize i3)
      if i4 != p1.t
      then
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with group := { self.group with profile := p } })
      else
        if other
        then
          ok (core.result.Result.Err seed_engine.Abort.Order,
            { self with group := { self.group with profile := p } })
        else
          let i5 ← sealed.Profile.named p1
          if i5 != 0#u32
          then
            let i6 ← sealed.Profile.named p1
            if i6 != signers
            then
              let i7 ← rule.NAMED
              let b1 ← rule.holds self.without i7
              if b1
              then
                ok (core.result.Result.Err seed_engine.Abort.Order,
                  { self with group := { self.group with profile := p } })
              else
                let self1 ←
                  coordinator.Coordinator.abandon
                    { self with group := { self.group with profile := p } }
                coordinator.Coordinator.resume
                  { self1 with task := (some (signers, mu)) }
            else
              let self1 ←
                coordinator.Coordinator.abandon
                  { self with group := { self.group with profile := p } }
              coordinator.Coordinator.resume
                { self1 with task := (some (signers, mu)) }
          else
            let self1 ←
              coordinator.Coordinator.abandon
                { self with group := { self.group with profile := p } }
            coordinator.Coordinator.resume
              { self1 with task := (some (signers, mu)) }

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::open]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.open
  (self : coordinator.Coordinator) (run : coordinator.Run) (signers : Std.U32)
  (mu : Array Std.U8 64#usize) (bodies : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  :
  Result ((core.result.Result (Option coordinator.Passed) seed_engine.Abort) ×
    coordinator.Coordinator × coordinator.Run)
  := do
  let all ← seed_engine.program.members signers
  let («name», _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      view.Name)) run.positions run.opened
  let i ← profile.Profile.bundles self.group.profile
  let len ← seed_engine.wire.bytes i 23#usize
  let i1 ← run.opened + 1#usize
  let i2 ← self.counts.tested + 1#u64
  let o ←
    coordinator.Coordinator.kept
      { self with counts := { self.counts with tested := i2 } } «name»
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Used,
      { self with counts := { self.counts with tested := i2 } },
      { run with opened := i1 })
  | some kept =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bodies)
    let s1 ← coordinator.Run.unwrap { run with opened := i1 } run.opened s
    let i3 ← view.body_bytes self.group.profile
    let terms ← i3 - len
    let s2 := alloc.vec.Vec.deref all
    let bodies1 := deref_mut_back s1
    let s3 := alloc.vec.Vec.deref bodies1
    let v ← coordinator.cut s3 0#usize terms
    let s4 := alloc.vec.Vec.deref v
    let o1 ←
      coordinator.Coordinator.keys
        { self with counts := { self.counts with tested := i2 } } («name»,
        kept) s2 s4
    match o1 with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Test,
        { self with counts := { self.counts with tested := i2 } },
        { run with opened := i1 })
    | some p =>
      let (reject, keys) := p
      let s5 := alloc.vec.Vec.deref bodies1
      let points ← coordinator.cut s5 terms len
      let s6 := alloc.vec.Vec.deref all
      let s7 := alloc.vec.Vec.deref keys
      let (s8, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut points)
      let s9 ←
        coordinator.Run.unlock { run with opened := i1 } run.opened s6 s7 s8
      let points1 := deref_mut_back1 s9
      let s10 := alloc.vec.Vec.deref points1
      let s11 := alloc.vec.Vec.deref kept.e
      let o2 ← coordinator.response self.group.profile signers s10 s11
      match o2 with
      | none =>
        let s12 := alloc.vec.Vec.deref reject
        let run1 ←
          coordinator.Run.reject { run with opened := i1 } s12 self.without
        ok (core.result.Result.Ok none,
          { self with counts := { self.counts with tested := i2 } }, run1)
      | some z =>
        let p1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            view.Picked) run.picks run.opened
        let s12 := alloc.vec.Vec.deref z
        let signature ←
          coordinator.Coordinator.finish
            { self with counts := { self.counts with tested := i2 } } mu p1 s12
        let i4 ← self.counts.passed + 1#u64
        ok (core.result.Result.Ok (some { keys, signature }),
          { self with counts := { self.counts with tested := i2, passed := i4 }
          }, { run with opened := i1 })

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::open_all]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.open_all_loop.body
  (signers : Std.U32) (mu : Array Std.U8 64#usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (run : coordinator.Run)
  (found : core.result.Result (Option coordinator.Passed) seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × coordinator.Run × (core.result.Result (Option
    coordinator.Passed) seed_engine.Abort)) ((core.result.Result (Option
    coordinator.Passed) seed_engine.Abort) × coordinator.Coordinator ×
    coordinator.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (found, self, run))
  | some b =>
    let b1 ← coordinator.waits found
    if b1
    then
      let i1 ← each * b
      let i2 ← i + i1
      let v ← coordinator.cut answers i2 each
      let (found1, self1, run1) ←
        coordinator.Coordinator.open self run signers mu v
      ok (cont (iter1, self1, run1, found1))
    else ok (cont (iter1, self, run, found))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::open_all]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.open_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (run : coordinator.Run) (signers : Std.U32) (mu : Array Std.U8 64#usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (each : Std.Usize)
  (found : core.result.Result (Option coordinator.Passed) seed_engine.Abort) :
  Result ((core.result.Result (Option coordinator.Passed) seed_engine.Abort) ×
    coordinator.Coordinator × coordinator.Run)
  := do
  loop
    (fun (iter1, self1, run1, found1) =>
      coordinator.Coordinator.open_all_loop.body signers mu answers i each
      iter1 self1 run1 found1)
    (iter, self, run, found)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::open_all]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.open_all
  (self : coordinator.Coordinator) (run : coordinator.Run) (signers : Std.U32)
  (mu : Array Std.U8 64#usize) (answers : Slice (alloc.vec.Vec Std.U8))
  (x : coordinator.Parts) :
  Result ((core.result.Result (Option coordinator.Passed) seed_engine.Abort) ×
    coordinator.Coordinator × coordinator.Run)
  := do
  let each ← view.body_bytes self.group.profile
  coordinator.Coordinator.open_all_loop { start := 0#usize, «end» := x.bodies }
    self run signers mu answers x.first each (core.result.Result.Ok none)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::read]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.read
  (self : coordinator.Coordinator) (run : coordinator.Run) (signers : Std.U32)
  (mu : Array Std.U8 64#usize) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Read seed_engine.Abort) ×
    coordinator.Coordinator × coordinator.Run)
  := do
  let i ← coordinator.Run.bytes run self.group.profile
  let b ← coordinator.sized answers self.group.profile.t i
  if b
  then
    let b1 ← coordinator.levers.Run.cuts run
    if b1
    then coordinator.levers.Coordinator.read_cut self run signers mu answers
    else
      let b2 ← alloc.vec.Vec.is_empty Global run.shown
      if b2
      then
        let v ← coordinator.xor answers 0#usize 64#usize
        let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
        ok (core.result.Result.Ok (coordinator.Read.Reply v1), self,
          { run with shown := v })
      else
        let x ← coordinator.Run.parts run self.group.profile
        let i1 ← lift (UScalar.cast .U64 x.bodies)
        let i2 ← self.counts.bodies + i1
        let i3 ← lift (UScalar.cast .U64 x.masks)
        let i4 ← self.counts.masked + i3
        let v ← seed_engine.program.members signers
        let s := alloc.vec.Vec.deref v
        let run1 ← coordinator.Run.start run s answers x.keys self.without
        let (b3, run2) ← coordinator.Run.keepers run1 answers x self.without
        if b3
        then
          let (r, self1, run3) ←
            coordinator.Coordinator.open_all
              {
                self
                  with
                  counts := { self.counts with masked := i4, bodies := i2 }
              } run2 signers mu answers x
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            match val with
            | none =>
              let i5 ← view.body_bytes self.group.profile
              let i6 ← i5 * x.bodies
              let i7 ← x.first + i6
              let r1 ← coordinator.masked answers i7 x.masks
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (coordinator.Read.Reply val1), self1,
                  run3)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    coordinator.Read (core.convert.FromSame seed_engine.Abort)
                    residual
                ok (r2, self1, run3)
            | some passed =>
              ok (core.result.Result.Ok (coordinator.Read.Passed passed),
                self1, run3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                coordinator.Read (core.convert.FromSame seed_engine.Abort)
                residual
            ok (r1, self1, run3)
        else
          ok (core.result.Result.Err seed_engine.Abort.Malformed,
            {
              self
                with
                counts := { self.counts with masked := i4, bodies := i2 }
            }, run2)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed, self, run)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::pick]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.pick
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (mu : Array Std.U8 64#usize) (i : Std.Usize) :
  Result (Option view.Picked)
  := do
  let (n, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      view.Name)) run.positions i
  let o ← coordinator.Coordinator.kept self n
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref run.shown
    let s1 := alloc.vec.Vec.deref val.w
    view.picked (self.group, self.table) (mu, s, run.first) i s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      view.Picked residual

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::step]: loop body 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil.coordinator.Coordinator.step_loop.body
  (g : key.Group) (t : seed_engine.keys.Terms)
  (ot : moulin_core.pick.OffsetTable) (pk : mldsa.verify.PublicKey)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (c : coordinator.Counts) (v : alloc.vec.Vec coordinator.Stored)
  (a : Array (alloc.vec.Vec view.Name) 3#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (o : Option (seed_engine.relay.Relay × items.Order)) (i4 : Std.Usize)
  (o1 : Option (Std.U32 × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (v2 : alloc.vec.Vec Std.U8) (i5 : Std.U64)
  (b : Bool) (n : view.Name) (v3 : alloc.vec.Vec (view.Name × view.Name))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec Std.U8) (v5 : alloc.vec.Vec (Array Std.U8 64#usize))
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (p : (Bool × Bool))
  (b1 : Bool) (i9 : Std.Usize) (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (mu : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v7 : alloc.vec.Vec view.Picked) (challenges : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    view.Picked) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec view.Picked) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (v7, challenges))
  | some i10 =>
    let o4 ←
      coordinator.Coordinator.pick
        {
          group := g,
          terms := t,
          table := ot,
          verifier := pk,
          schedule := { width := i, ahead := i1, length := i2, least := i3 },
          counts := c,
          batches := v,
          free := a,
          owed := v1,
          work := o,
          turn := i4,
          task := o1,
          run := o2,
          held := v2,
          without := i5,
          index := b
        }
        {
          coin := n,
          positions := v3,
          first := a1,
          d := a2,
          shown := v4,
          chains := v5,
          picks := v7,
          named := i6,
          asked := i7,
          opened := i8,
          sealed := p,
          index := b1,
          zeros := i9,
          due := v6
        } mu i10
    match o4 with
    | none => ok (cont (iter1, v7, challenges))
    | some x =>
      let challenges1 ← view.challenge x.pick challenges
      let v8 ← alloc.vec.Vec.push v7 x
      ok (cont (iter1, v8, challenges1))

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::step]: loop 0:
    Source: 'frazil/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil.coordinator.Coordinator.step_loop
  (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (t : seed_engine.keys.Terms) (ot : moulin_core.pick.OffsetTable)
  (pk : mldsa.verify.PublicKey) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (c : coordinator.Counts)
  (v : alloc.vec.Vec coordinator.Stored)
  (a : Array (alloc.vec.Vec view.Name) 3#usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (o : Option (seed_engine.relay.Relay × items.Order)) (i4 : Std.Usize)
  (o1 : Option (Std.U32 × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (v2 : alloc.vec.Vec Std.U8) (i5 : Std.U64)
  (b : Bool) (n : view.Name) (v3 : alloc.vec.Vec (view.Name × view.Name))
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec Std.U8) (v5 : alloc.vec.Vec (Array Std.U8 64#usize))
  (v6 : alloc.vec.Vec view.Picked) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (p : (Bool × Bool)) (b1 : Bool) (i9 : Std.Usize)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (mu : Array Std.U8 64#usize)
  (challenges : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec view.Picked) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v8, challenges1) => coordinator.Coordinator.step_loop.body g t
      ot pk i i1 i2 i3 c v a v1 o i4 o1 o2 v2 i5 b n v3 a1 a2 v4 v5 i6 i7 i8 p
      b1 i9 v7 mu iter1 v8 challenges1)
    (iter, v6, challenges)

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::step]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.step
  (self : coordinator.Coordinator) (run : coordinator.Run) (signers : Std.U32)
  (mu : Array Std.U8 64#usize) (reply : Slice Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let i ← run.named + run.asked
  let most ←
    if run.opened < i
    then ok self.schedule.ahead
    else ok self.schedule.width
  let i1 := alloc.vec.Vec.len run.positions
  let i2 ← i1 - i
  let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize most i2
  let i4 ← 52#usize * i3
  let challenges := alloc.vec.Vec.with_capacity Std.U8 i4
  let i5 ← i + i3
  let (v, challenges1) ←
    coordinator.Coordinator.step_loop { start := i, «end» := i5 } self.group
      self.terms self.table self.verifier self.schedule.width
      self.schedule.ahead self.schedule.length self.schedule.least self.counts
      self.batches self.free self.owed self.work self.turn self.task 
      self.run self.held self.without self.index run.coin run.positions
      run.first run.d run.shown run.chains run.picks i i3 run.opened 
      run.sealed run.index run.zeros run.due mu challenges
  let i6 := alloc.vec.Vec.len run.positions
  if run.opened = i6
  then
    let self1 ←
      coordinator.Coordinator.close self
        { run with picks := v, named := i, asked := i3 }
    coordinator.Coordinator.resume self1
  else
    let i7 := alloc.vec.Vec.len v
    let i8 ← i + i3
    if i7 != i8
    then
      let self1 ←
        coordinator.Coordinator.close self
          { run with picks := v, named := i, asked := i3 }
      coordinator.Coordinator.resume self1
    else
      let s := alloc.vec.Vec.deref challenges1
      let a ← view.step run.d i3 s reply
      let i9 ← lift (UScalar.cast .U8 i3)
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ i9 ]))
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s1, reply ]))
      let v1 ← coordinator.entry view.STEP run.coin s2
      let s3 := alloc.vec.Vec.deref v1
      let (out, self1) ← coordinator.Coordinator.send self signers s3
      ok (core.result.Result.Ok (coordinator.Turn.Step out),
        {
          self1
            with
            run :=
              (some { run with d := a, picks := v, named := i, asked := i3 })
        })

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::passed]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.passed
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (passed : coordinator.Passed) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let s := alloc.vec.Vec.deref passed.keys
  let self1 ← coordinator.Coordinator.show self run s
  match passed.signature with
  | none => coordinator.Coordinator.resume self1
  | some signature =>
    ok (core.result.Result.Ok (coordinator.Turn.Signed signature),
      { self1 with task := none })

/-- [frazil::coordinator::{frazil::coordinator::Coordinator}::round]:
    Source: 'frazil/src/coordinator.rs' -/
def _root_.frazil.coordinator.Coordinator.round
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.run
  match self.task with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with run := o1 })
  | some p =>
    match o with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with run := o1 })
    | some run =>
      let (signers, mu) := p
      let (r, self1, run1) ←
        coordinator.Coordinator.read { self with run := o1 } run signers mu
          answers
      match r with
      | core.result.Result.Ok r1 =>
        match r1 with
        | coordinator.Read.Reply reply =>
          let s := alloc.vec.Vec.deref reply
          coordinator.Coordinator.step self1 run1 signers mu s
        | coordinator.Read.Passed passed =>
          coordinator.Coordinator.passed self1 run1 passed
        | coordinator.Read.Due keys =>
          let (t, self2) ←
            coordinator.levers.Coordinator.ask_rests self1 run1 signers keys
          ok (core.result.Result.Ok t, self2)
        | coordinator.Read.Rest signature =>
          coordinator.levers.Coordinator.responded self1 run1 signature
      | core.result.Result.Err why =>
        let self2 ← coordinator.Coordinator.close self1 run1
        ok (core.result.Result.Err why, self2)

end frazil
