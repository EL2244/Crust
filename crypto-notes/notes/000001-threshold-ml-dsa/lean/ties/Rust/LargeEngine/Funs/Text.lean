-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngine.Types
import Rust.LargeEngine.Ext
import Rust.LargeEngine.Funs.Base
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : Ext]

/-- [large_engine::text::{impl core::default::Default for large_engine::text::Text}::default]:
    Source: 'large-engine/src/text.rs' -/
def _root_.large_engine.text.Text.Insts.CoreDefaultDefault.default : Result text.Text := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U64
  ok
    {
      words := v,
      len := (core.default.DefaultUsize.default),
      «at» := (core.default.DefaultUsize.default)
    }

/-- Trait implementation: [large_engine::text::{impl core::default::Default for large_engine::text::Text}]
    Source: 'large-engine/src/text.rs' -/
@[reducible]
def _root_.large_engine.text.Text.Insts.CoreDefaultDefault : core.default.Default text.Text := {
  default := text.Text.Insts.CoreDefaultDefault.default
}

/-- [large_engine::text::{large_engine::text::Text}::add]:
    Source: 'large-engine/src/text.rs' -/
def _root_.large_engine.text.Text.add
  (self : text.Text) (value : Std.U64) (bits : Std.Usize) :
  Result text.Text
  := do
  let w ← self.len / 64#usize
  let s ← self.len % 64#usize
  let i ← value <<< s
  let (i1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.words w
  let i2 ← lift (i1 ||| i)
  let i3 ← value >>> 1#i32
  let i4 ← 63#usize - s
  let i5 ← i3 >>> i4
  let v := index_mut_back i2
  let i6 ← w + 1#usize
  let (i7, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
      i6
  let i8 ← lift (i7 ||| i5)
  let i9 ← self.len + bits
  let v1 := index_mut_back1 i8
  ok { self with words := v1, len := i9 }

/-- [large_engine::text::{large_engine::text::Text}::put]: loop body 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop_body]
def _root_.large_engine.text.Text.put_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (x : Slice Clause0_Word) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text) text.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← 64#usize * i
    let i2 ← count - i1
    let here ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize 64#usize i2
    let i3 ← baseBaseInst.word x i
    let i4 ← base.mask here
    let i5 ← lift (i3 &&& i4)
    let self1 ← text.Text.add self i5 here
    ok (cont (iter1, self1))

/-- [large_engine::text::{large_engine::text::Text}::put]: loop 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop]
def _root_.large_engine.text.Text.put_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : text.Text)
  (x : Slice Clause0_Word) (count : Std.Usize) :
  Result text.Text
  := do
  loop
    (fun (iter1, self1) => text.Text.put_loop0.body baseBaseInst x count iter1
      self1)
    (iter, self)

/-- [large_engine::text::{large_engine::text::Text}::put]: loop body 1:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop_body]
def _root_.large_engine.text.Text.put_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (x : Slice Clause0_Word) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : text.Text) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text) text.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← baseBaseInst.get x i
    let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize bits 64#usize
    let i3 ← base.mask i2
    let i4 ← lift (i1 &&& i3)
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize bits 64#usize
    let self1 ← text.Text.add self i4 i5
    if bits > 64#usize
    then
      let i6 ← baseBaseInst.high x i
      let i7 ← bits - 64#usize
      let i8 ← base.mask i7
      let i9 ← lift (i6 &&& i8)
      let i10 ← bits - 64#usize
      let self2 ← text.Text.add self1 i9 i10
      ok (cont (iter1, self2))
    else ok (cont (iter1, self1))

/-- [large_engine::text::{large_engine::text::Text}::put]: loop 1:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop]
def _root_.large_engine.text.Text.put_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : text.Text)
  (x : Slice Clause0_Word) (bits : Std.Usize) :
  Result text.Text
  := do
  loop
    (fun (iter1, self1) => text.Text.put_loop1.body baseBaseInst x bits iter1
      self1)
    (iter, self)

/-- [large_engine::text::{large_engine::text::Text}::put]:
    Source: 'large-engine/src/text.rs' -/
def _root_.large_engine.text.Text.put
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : text.Text) (x : Slice Clause0_Word) (count : Std.Usize)
  (bits : Std.Usize) :
  Result text.Text
  := do
  let i ← count * bits
  let i1 ← self.len + i
  let i2 ← i1 / 64#usize
  let i3 ← i2 + 2#usize
  let v ← alloc.vec.Vec.resize core.clone.CloneU64 self.words i3 0#u64
  let r ← baseBaseInst.RING
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Bit
  if b
  then
    let i4 ← core.num.Usize.div_ceil count 64#usize
    text.Text.put_loop0 baseBaseInst { start := 0#usize, «end» := i4 }
      { self with words := v } x count
  else
    text.Text.put_loop1 baseBaseInst { start := 0#usize, «end» := count }
      { self with words := v } x bits

/-- [large_engine::text::{large_engine::text::Text}::put_all]: loop body 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop_body]
def _root_.large_engine.text.Text.put_all_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : text.Text)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text) text.Text)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let s ←
      base.Planes.plane baseBaseInst { planes := i, count := i1, data := v } c
    let self1 ← text.Text.put baseBaseInst self s i1 bits
    ok (cont (iter1, self1))

/-- [large_engine::text::{large_engine::text::Text}::put_all]: loop 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop]
def _root_.large_engine.text.Text.put_all_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : text.Text) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word) (bits : Std.Usize) :
  Result text.Text
  := do
  loop
    (fun (iter1, self1) => text.Text.put_all_loop.body baseBaseInst i i1 v bits
      iter1 self1)
    (iter, self)

/-- [large_engine::text::{large_engine::text::Text}::put_all]:
    Source: 'large-engine/src/text.rs' -/
@[reducible]
def _root_.large_engine.text.Text.put_all
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : text.Text) (x : base.Planes B Clause0_Word) (bits : Std.Usize) :
  Result text.Text
  := do
  text.Text.put_all_loop baseBaseInst { start := 0#usize, «end» := x.planes }
    self x.planes x.count x.data bits

/-- [large_engine::text::{large_engine::text::Text}::end]: loop body 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop_body]
def _root_.large_engine.text.Text.end_loop.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let i6 ← lift (UScalar.cast .U8 i5)
    let out1 ← alloc.vec.Vec.push out i6
    ok (cont (iter1, out1))

/-- [large_engine::text::{large_engine::text::Text}::end]: loop 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop]
def _root_.large_engine.text.Text.end_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => text.Text.end_loop.body v iter1 out1)
    (iter, out)

/-- [large_engine::text::{large_engine::text::Text}::end]:
    Source: 'large-engine/src/text.rs' -/
def _root_.large_engine.text.Text.end
  (self : text.Text) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref self.words
  ct.open_slice core.marker.CopyU64 s
  let i ← core.num.Usize.div_ceil self.len 8#usize
  let out1 ← alloc.vec.Vec.reserve Global out i
  let i1 ← core.num.Usize.div_ceil self.len 8#usize
  text.Text.end_loop { start := 0#usize, «end» := i1 } self.words out1

/-- [large_engine::text::{large_engine::text::Text}::of]: loop body 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop_body]
def _root_.large_engine.text.Text.of_loop.body
  (b : Slice Std.U8) (whole : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← 8#usize * whole
    let i2 ← i1 + i
    let i3 ← Slice.index_usize b i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← 8#usize * i
    let i6 ← i4 <<< i5
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        words whole
    let i8 ← lift (i7 ||| i6)
    let words1 := index_mut_back i8
    ok (cont (iter1, words1))

/-- [large_engine::text::{large_engine::text::Text}::of]: loop 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop]
def _root_.large_engine.text.Text.of_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (words : alloc.vec.Vec Std.U64) (whole : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words1) => text.Text.of_loop.body b whole iter1 words1)
    (iter, words)

/-- [large_engine::text::{large_engine::text::Text}::of]:
    Source: 'large-engine/src/text.rs' -/
def _root_.large_engine.text.Text.of (b : Slice Std.U8) : Result text.Text := do
  let i := Slice.len b
  let i1 ← i / 8#usize
  let i2 ← i1 + 2#usize
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 := Slice.len b
  let whole ← i3 / 8#usize
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) words { «end» := whole }
  let (s1, _) ← core.slice.Slice.as_chunks 8#usize b
  let s2 ← base.words_of s s1
  let i4 := Slice.len b
  let i5 ← i4 % 8#usize
  let words1 := index_mut_back s2
  let words2 ←
    text.Text.of_loop { start := 0#usize, «end» := i5 } b words1 whole
  let i6 := Slice.len b
  let i7 ← 8#usize * i6
  ok { words := words2, len := i7, «at» := 0#usize }

/-- [large_engine::text::{large_engine::text::Text}::next]:
    Source: 'large-engine/src/text.rs' -/
def _root_.large_engine.text.Text.next
  (self : text.Text) (bits : Std.Usize) : Result (Std.U64 × text.Text) := do
  let w ← self.at / 64#usize
  let s ← self.at % 64#usize
  let i ← self.at + bits
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.words w
  let i2 ← i1 >>> s
  let i3 ← w + 1#usize
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.words i3
  let i5 ← i4 <<< 1#i32
  let i6 ← 63#usize - s
  let i7 ← i5 <<< i6
  let i8 ← lift (i2 ||| i7)
  let i9 ← base.mask bits
  let i10 ← lift (i8 &&& i9)
  ok (i10, { self with «at» := i })

/-- [large_engine::text::{large_engine::text::Text}::take]: loop body 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop_body]
def _root_.large_engine.text.Text.take_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  («to» : Std.Usize) (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : text.Text) (out : Slice Clause0_Word) («over» : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text × (Slice
    Clause0_Word) × Bool) (text.Text × (Slice Clause0_Word) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out, «over»))
  | some i =>
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize bits 64#usize
    let (value, self1) ← text.Text.next self i1
    let r ← baseBaseInst.RING
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Q
    let b1 : Bool ←
      if b
      then do
           let i2 ← lift (UScalar.cast .U64 mldsa.ring.Q)
           ok (value >= i2)
      else ok false
    let i2 ← «to» + i
    let out1 ← baseBaseInst.put out i2 value
    if bits > 64#usize
    then
      let i3 ← «to» + i
      let i4 ← bits - 64#usize
      let (i5, self2) ← text.Text.next self1 i4
      let out2 ← baseBaseInst.put_high out1 i3 i5
      ok (cont (iter1, self2, out2, «over» || b1))
    else ok (cont (iter1, self1, out1, «over» || b1))

/-- [large_engine::text::{large_engine::text::Text}::take]: loop 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop]
def _root_.large_engine.text.Text.take_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : text.Text)
  (out : Slice Clause0_Word) («to» : Std.Usize) (bits : Std.Usize)
  («over» : Bool) :
  Result (text.Text × (Slice Clause0_Word) × Bool)
  := do
  loop
    (fun (iter1, self1, out1, over1) => text.Text.take_loop.body baseBaseInst
      «to» bits iter1 self1 out1 over1)
    (iter, self, out, «over»)

/-- [large_engine::text::{large_engine::text::Text}::take]:
    Source: 'large-engine/src/text.rs' -/
def _root_.large_engine.text.Text.take
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : text.Text) (out : Slice Clause0_Word) («to» : Std.Usize)
  (count : Std.Usize) (bits : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × text.Text × (Slice
    Clause0_Word))
  := do
  let i ← count * bits
  let i1 ← self.at + i
  if i1 > self.len
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, out)
  else
    let r ← baseBaseInst.RING
    let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Bit
    if b
    then
      let s := alloc.vec.Vec.deref self.words
      let out1 ← baseBaseInst.add_bits out «to» s self.at count
      let i2 ← self.at + count
      ok (core.result.Result.Ok (), { self with «at» := i2 }, out1)
    else
      let (self1, out1, «over») ←
        text.Text.take_loop baseBaseInst { start := 0#usize, «end» := count }
          self out «to» bits false
      if «over»
      then ok (core.result.Result.Err seed_engine.Abort.Malformed, self1, out1)
      else ok (core.result.Result.Ok (), self1, out1)

/-- [large_engine::text::{large_engine::text::Text}::take_all]: loop body 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop_body]
def _root_.large_engine.text.Text.take_all_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (count : Std.Usize) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : text.Text)
  (out : base.Planes B Clause0_Word)
  (read : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × text.Text ×
    (base.Planes B Clause0_Word) × (core.result.Result Unit seed_engine.Abort))
    (text.Text × (base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out, read))
  | some c =>
    let b ← core.result.Result.is_ok read
    if b
    then
      let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst out c
      let (read1, self1, s1) ←
        text.Text.take baseBaseInst self s 0#usize count bits
      let out1 := plane_mut_back s1
      ok (cont (iter1, self1, out1, read1))
    else ok (cont (iter1, self, out, read))

/-- [large_engine::text::{large_engine::text::Text}::take_all]: loop 0:
    Source: 'large-engine/src/text.rs' -/
@[rust_loop]
def _root_.large_engine.text.Text.take_all_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (self : text.Text)
  (count : Std.Usize) (bits : Std.Usize) (out : base.Planes B Clause0_Word)
  (read : core.result.Result Unit seed_engine.Abort) :
  Result (text.Text × (base.Planes B Clause0_Word) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, self1, out1, read1) => text.Text.take_all_loop.body
      baseBaseInst count bits iter1 self1 out1 read1)
    (iter, self, out, read)

/-- [large_engine::text::{large_engine::text::Text}::take_all]:
    Source: 'large-engine/src/text.rs' -/
def _root_.large_engine.text.Text.take_all
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : text.Text) (planes : Std.Usize) (count : Std.Usize)
  (bits : Std.Usize) :
  Result ((core.result.Result (base.Planes B Clause0_Word) seed_engine.Abort) ×
    text.Text)
  := do
  let out ← base.Planes.new baseBaseInst planes count
  let (self1, out1, read) ←
    text.Text.take_all_loop baseBaseInst { start := 0#usize, «end» := planes }
      self count bits out (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch read
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (base.Planes B Clause0_Word) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r, self1)

/-- [large_engine::text::{large_engine::text::Text}::done]:
    Source: 'large-engine/src/text.rs' -/
def _root_.large_engine.text.Text.done
  (self : text.Text) : Result (core.result.Result Unit seed_engine.Abort) := do
  let left ← self.len - self.at
  let rest ←
    if left < 8#usize
    then
      do
      let (s, to_slice_mut_back) ←
        lift (Array.to_slice_mut (Array.make 1#usize [ 0#u64 ]))
      let s1 := alloc.vec.Vec.deref self.words
      let s2 ←
        base.Bit.Insts.Large_engineBaseBaseU64.add_lanes s 0#usize s1 
          self.at left
      ok (to_slice_mut_back s2)
    else ok (Array.make 1#usize [ 0#u64 ] : Array Std.U64 1#usize)
  if left < 8#usize
  then
    let i ← Array.index_usize rest 0#usize
    if i = 0#u64
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

end large_engine
