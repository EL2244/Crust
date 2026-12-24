-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoParts.Types
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::engine::{pingo::engine::Layout}::allowed]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Layout.allowed (self : engine.Layout) : Result Bool := do
  let o ← lift (Usize.checked_mul self.blocks self.attempts)
  match o with
  | none => ok false
  | some count =>
    if 1#usize <= count
    then let i ← params.MOST_ATTEMPTS
         ok (count <= i)
    else ok false

/-- [pingo::engine::{pingo::engine::Engine}::start_on]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.start_on
  (p : engine.Parts) (pid : Array Std.U8 64#usize) (layout : engine.Layout) :
  Result (core.result.Result (engine.Engine × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← engine.Layout.allowed layout
  if b
  then
    let (e, circuit) ← engine.Engine.new p pid layout
    let p1 ←
      engine.Engine.send_circuit e p circuit (alloc.vec.Vec.new
        engine.check.Line)
    ok (core.result.Result.Ok p1)
  else ok (core.result.Result.Err Abort.Refused)

/-- [pingo::engine::{pingo::engine::Engine}::step_on]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.step_on
  (self : engine.Engine) (p : engine.Parts) (reply : Slice Std.U8) :
  Result (core.result.Result engine.Next Abort)
  := do
  engine.Engine.take self p reply

/-- [pingo::key::{pingo::key::Store}::bytes]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.bytes (self : key.Store) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.seeds)

/-- [pingo::key::{pingo::key::Store}::held]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Store.impl.held (self : key.Store) : Result (Slice Std.U64) := do
  ok (alloc.vec.Vec.deref self.held)

/-- [pingo::seeds::{pingo::seeds::Pass}::new]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Pass.new_loop.body
  (sizes : Slice Std.U8) (first : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← first + 8#usize
  let i1 := Slice.len sizes
  if i <= i1
  then
    let i2 ← first + 8#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sizes { start := first, «end» := i2 }
    let a := Array.repeat 8#usize seeds.EVEN
    let b ← Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a
    if b
    then let first1 ← first + 8#usize
         ok (cont first1)
    else ok (done first)
  else ok (done first)

/-- [pingo::seeds::{pingo::seeds::Pass}::new]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Pass.new_loop
  (sizes : Slice Std.U8) (first : Std.Usize) : Result Std.Usize := do
  loop
    (fun first1 => seeds.Pass.new_loop.body sizes first1)
    first

/-- [pingo::seeds::{pingo::seeds::Pass}::new]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Pass.new
  (label : Str) (input : Slice Std.U8) (sizes : Slice Std.U8)
  (fields : Std.Usize) :
  Result seeds.Pass
  := do
  let first ← seeds.Pass.new_loop sizes 0#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sizes
      { start := first }
  let (words, limbs) ← seeds.extent s fields
  let room ← seeds.Room.new label input words
  let i ← first + limbs
  let sums ← seeds.Sums.new i
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 sizes
  ok { sizes := v, fields, first, room, sums }

/-- [pingo::seeds::{pingo::seeds::Pass}::read]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Pass.read_loop.body
  (iter : core.ops.range.Range Std.Usize) (f : stream.Four) (s : seeds.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Four ×
    seeds.Sums) (stream.Four × seeds.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, s))
  | some i =>
    let (a, f1) ← stream.Four.next f
    let i1 ← 8#usize * i
    let s1 ← seeds.Sums.cut_even s a i1
    ok (cont (iter1, f1, s1))

/-- [pingo::seeds::{pingo::seeds::Pass}::read]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Pass.read_loop
  (iter : core.ops.range.Range Std.Usize) (f : stream.Four) (s : seeds.Sums) :
  Result (stream.Four × seeds.Sums)
  := do
  loop
    (fun (iter1, f1, s1) => seeds.Pass.read_loop.body iter1 f1 s1)
    (iter, f, s)

/-- [pingo::seeds::{pingo::seeds::Pass}::read]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Pass.read
  (self : seeds.Pass) (seeds1 : Array (Array Std.U8 32#usize) 4#usize)
  (groups : Array Std.U64 4#usize) :
  Result seeds.Pass
  := do
  let f ← stream.Four.start self.room.four self.room.start seeds1 groups
  let i ← self.first / 8#usize
  let (f1, s) ←
    seeds.Pass.read_loop { start := 0#usize, «end» := i } f self.sums
  let r ← seeds.Room.fill { self.room with four := f1 }
  let v := r.words
  let s1 := alloc.vec.Vec.deref v
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      self.sizes { start := self.first }
  let s3 ← seeds.Sums.cut s s1 s2 self.fields self.first
  ok { self with room := r, sums := s3 }

/-- [pingo::seeds::{pingo::seeds::Pass}::limbs]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Pass.limbs
  (self : seeds.Pass) : Result (Slice (Array Std.U64 4#usize)) := do
  let v := self.sums.limbs
  ok (alloc.vec.Vec.deref v)

/-- [pingo::seeds::{pingo::seeds::Pass}::weigh]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Pass.weigh_loop.body
  (s : seeds.Seeds) (sets : Array Std.Usize 4#usize)
  (iter : core.ops.range.Range Std.Usize) (weights : Array Std.I64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    4#usize)) (Array Std.I64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some l =>
    let i ← Array.index_usize sets l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        s.weights i
    let a ← Array.update weights l i1
    ok (cont (iter1, a))

/-- [pingo::seeds::{pingo::seeds::Pass}::weigh]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Pass.weigh_loop
  (iter : core.ops.range.Range Std.Usize) (s : seeds.Seeds)
  (sets : Array Std.Usize 4#usize) (weights : Array Std.I64 4#usize) :
  Result (Array Std.I64 4#usize)
  := do
  loop
    (fun (iter1, weights1) => seeds.Pass.weigh_loop.body s sets iter1 weights1)
    (iter, weights)

/-- [pingo::seeds::{pingo::seeds::Pass}::weigh]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Pass.weigh
  (self : seeds.Pass) (s : seeds.Seeds) (sets : Array Std.Usize 4#usize)
  (count : Std.Usize) :
  Result seeds.Pass
  := do
  let weights := Array.repeat 4#usize 0#i64
  let weights1 ←
    seeds.Pass.weigh_loop { start := 0#usize, «end» := count } s sets weights
  let i := alloc.vec.Vec.len self.sums.weighed
  let s1 ← seeds.Sums.weigh self.sums 0#usize i weights1
  ok { self with sums := s1 }

/-- [pingo::seeds::{pingo::seeds::Pass}::points]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Pass.points
  (self : seeds.Pass) (s : seeds.Seeds) : Result seeds.Points := do
  let s1 := alloc.vec.Vec.deref self.sizes
  seeds.Seeds.points_of s self.sums s1 self.fields

end pingo
