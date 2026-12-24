-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversLayout.Types
import Rust.GlazeLeversLayout.Funs.Claims
import Rust.GlazeLeversLayout.Funs.Layout
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::chain::fold]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.fold
  (before : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice before)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, bytes ]))
  glaze_joined.wire.digest (Rust.toStr "glaze-levers/fold") s1

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::new]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.new
  (layout1 : layout.Layout) (ahead : Bool) : Result chain.Chain := do
  let first ←
    if ahead
    then if layout1.blocks > 2#usize
         then ok 2#usize
         else ok layout1.blocks
    else ok layout1.blocks
  let v ← alloc.vec.from_elem core.clone.CloneUsize 0#usize first
  let i ← layout.Layout.rounds layout1
  let i1 ← i + 2#usize
  ok { steps := v, blocks := layout1.blocks, «end» := i1, round := 0#usize }

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::first]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.first (self : chain.Chain) : Result Bool := do
  ok (self.round = 0#usize)

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::spare]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.spare (self : chain.Chain) : Result Bool := do
  ok (self.round = 1#usize)

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::squared]: loop body 0:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.chain.Chain.squared_loop.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v b
    if i = 0#usize
    then let out1 ← alloc.vec.Vec.push out b
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::squared]: loop 0:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.chain.Chain.squared_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => chain.Chain.squared_loop.body v iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::squared]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.squared
  (self : chain.Chain) : Result (alloc.vec.Vec Std.Usize) := do
  let i := alloc.vec.Vec.len self.steps
  chain.Chain.squared_loop { start := 0#usize, «end» := i } self.steps
    (alloc.vec.Vec.new Std.Usize)

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::running]: loop body 0:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.chain.Chain.running_loop.body
  (v : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v b
    if 0#usize < i1
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          b
      if i2 < i
      then
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v b
        let i4 ← i3 - 1#usize
        let out1 ←
          alloc.vec.Vec.push out (Array.make 2#usize [ b, i4 ] : Array
            Std.Usize 2#usize)
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::running]: loop 0:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.chain.Chain.running_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1) => chain.Chain.running_loop.body v i iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::running]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.running
  (self : chain.Chain) : Result (alloc.vec.Vec (Array Std.Usize 2#usize)) := do
  let i := alloc.vec.Vec.len self.steps
  chain.Chain.running_loop { start := 0#usize, «end» := i } self.steps 
    self.end (alloc.vec.Vec.new (Array Std.Usize 2#usize))

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::values]: loop body 0:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.chain.Chain.values_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (running : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i8 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) running i8
    let i9 ← Array.index_usize a 1#usize
    let i10 ←
      layout.Layout.openings
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } i9
    let out1 ← out + i10
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::values]: loop 0:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.chain.Chain.values_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (running : alloc.vec.Vec (Array Std.Usize 2#usize)) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => chain.Chain.values_loop.body i i1 i2 i3 i4 b c v i5
      v1 i6 v2 i7 running iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::values]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.values
  (self : chain.Chain) (layout1 : layout.Layout) : Result Std.Usize := do
  let running ← chain.Chain.running self
  let v ← chain.Chain.squared self
  let i := alloc.vec.Vec.len v
  let i1 ← i * layout1.per_block
  let i2 ← layout.Layout.sources layout1
  let out ← i1 * i2
  let i3 := alloc.vec.Vec.len running
  let out1 ←
    chain.Chain.values_loop { start := 0#usize, «end» := i3 } layout1.per_block
      layout1.blocks layout1.groups layout1.chain layout1.index layout1.tree
      layout1.class layout1.asked layout1.masks layout1.slots layout1.samples
      layout1.crosses layout1.last running out
  let b ← chain.Chain.spare self
  let i4 ← if b
           then claims.LANES * layout1.groups
           else ok 0#usize
  out1 + i4

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::waits]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.waits (self : chain.Chain) : Result Bool := do
  let i := alloc.vec.Vec.len self.steps
  ok (i < self.blocks)

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::empty]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.empty (self : chain.Chain) : Result Bool := do
  let v ← chain.Chain.squared self
  let b ← alloc.vec.Vec.is_empty Global v
  if b
  then let v1 ← chain.Chain.running self
       alloc.vec.Vec.is_empty Global v1
  else ok false

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::over]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.over (self : chain.Chain) : Result Bool := do
  let b ← chain.Chain.empty self
  if b
  then let b1 ← chain.Chain.waits self
       ok (¬ b1)
  else ok false

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::advance]: loop body 0:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.chain.Chain.advance_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v b
    let i2 ← lift (UScalar.cast_fromBool .Usize (i1 < i))
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v b
    let i4 ← i3 + i2
    let v1 := index_mut_back i4
    ok (cont (iter1, v1))

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::advance]: loop 0:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.chain.Chain.advance_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, v1) => chain.Chain.advance_loop.body i iter1 v1)
    (iter, v)

/-- [glaze_lasting_levers::chain::{glaze_lasting_levers::chain::Chain}::advance]:
    Source: 'glaze/lasting-levers/src/chain.rs' -/
def _root_.glaze_lasting_levers.chain.Chain.advance
  (self : chain.Chain) (word : Bool) : Result chain.Chain := do
  let i := alloc.vec.Vec.len self.steps
  let v ←
    chain.Chain.advance_loop { start := 0#usize, «end» := i } self.steps
      self.end
  let v1 ← if word
           then alloc.vec.Vec.push v 0#usize
           else ok v
  let i1 ← self.round + 1#usize
  ok { self with steps := v1, round := i1 }

end glaze_lasting_levers
