-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.EngineCheck
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.PackedDeal
import Rust.MoulinMajorityFull.Funs.PackedReveal
import Rust.MoulinMajorityFull.Funs.Program
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedClaims
import Rust.MoulinMajorityFull.Types.PackedProgram
import Rust.MoulinMajorityFull.Types.PackedReveal
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Layout}::first_zero]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Layout.first_zero
  (self : packed.program.Layout) : Result Std.Usize := do
  let i ← self.mixing + self.tied
  self.width * i

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::serve_once]: loop body 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.serve_once_loop.body
  (covers : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : packed.program.Packed) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    packed.program.Packed) packed.program.Packed)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize covers i
    let number ← lift (UScalar.cast .Usize i1)
    let i2 ← packed.program.Layout.first_zero self.layout
    massert (number < i2)
    let word ← number / 64#usize
    let i3 ← number % 64#usize
    let bit ← 1#u64 <<< i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.served word
    let i5 ← lift (i4 &&& bit)
    massert (i5 = 0#u64)
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.served word
    let i7 ← lift (i6 ||| bit)
    let v := index_mut_back i7
    ok (cont (iter1, { self with served := v }))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::serve_once]: loop 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.serve_once_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.program.Packed)
  (covers : Slice Std.U32) :
  Result packed.program.Packed
  := do
  loop
    (fun (iter1, self1) => packed.program.Packed.serve_once_loop.body covers
      iter1 self1)
    (iter, self)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::serve_once]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.serve_once
  (self : packed.program.Packed) (covers : Slice Std.U32) :
  Result packed.program.Packed
  := do
  let i := Slice.len covers
  packed.program.Packed.serve_once_loop { start := 0#usize, «end» := i } self
    covers

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Layout}::first_tie]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Layout.first_tie
  (self : packed.program.Layout) : Result Std.Usize := do
  let i ← self.width * self.mixing
  i + self.cx

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::take]: loop body 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.take_loop.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (numbers : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done numbers)
  | some i =>
    let i1 ← first + i
    let i2 ← lift (UScalar.cast .U32 i1)
    let numbers1 ← alloc.vec.Vec.push numbers i2
    ok (cont (iter1, numbers1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::take]: loop 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.take_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (numbers : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, numbers1) => packed.program.Packed.take_loop.body first iter1
      numbers1)
    (iter, numbers)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::take]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.take
  (self : packed.program.Packed) (count : Std.Usize) (ties : Bool) :
  Result ((alloc.vec.Vec Std.U32) × packed.program.Packed)
  := do
  let first ←
    if ties
    then do
         let i ← packed.program.Layout.first_tie self.layout
         i + self.ties
    else do
         let i ← packed.program.Layout.first_zero self.layout
         i + self.zeros
  let (l, «end») ←
    if ties
    then
      do
      let end1 ← packed.program.Layout.first_zero self.layout
      ok (self.layout, end1)
    else ok (self.layout, self.layout.covers)
  let i ← first + count
  massert (i <= «end»)
  let (i1, i2) ←
    if ties
    then do
         let i3 ← self.ties + count
         ok (self.zeros, i3)
    else do
         let i3 ← self.zeros + count
         ok (i3, self.ties)
  let numbers := alloc.vec.Vec.with_capacity Std.U32 count
  let numbers1 ←
    packed.program.Packed.take_loop { start := 0#usize, «end» := count } first
      numbers
  ok (numbers1, { self with layout := l, zeros := i1, ties := i2 })

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::tie]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.tie
  (self : packed.program.Packed) (x : program.Wires) :
  Result (Std.Usize × packed.program.Packed)
  := do
  let i ← program.Wires.impl.len x
  let (covers, self1) ← packed.program.Packed.take self i true
  let s := alloc.vec.Vec.deref covers
  let self2 ← packed.program.Packed.serve_once self1 s
  let (places, p) ← program.Program.reveal self2.wide x
  let number := alloc.vec.Vec.len self2.outs
  let w ← program.Wires.dealt { start := 0#usize, «end» := 0#usize }
  let v ← alloc.vec.Vec.push self2.outs w
  let v1 ←
    alloc.vec.Vec.push self2.named (places.start,
      ({ kind := packed.reveal.Kind.Tie, covers } : packed.reveal.Reveal),
      packed.program.Ends.Clear number)
  ok (number, { self2 with wide := p, named := v1, outs := v })

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::clear_at]: loop body 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.clear_at_loop.body
  (self : packed.program.Packed) (place : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    field.Fp))) × Std.Usize))
  := do
  let i1 := alloc.vec.Vec.len self.clear
  if i < i1
  then
    let (i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec field.Fp))) self.clear i
    if i2 != place
    then let i3 ← i + 1#usize
         ok (cont i3)
    else ok (done (self.clear, i))
  else ok (done (self.clear, i))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::clear_at]: loop 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.clear_at_loop
  (self : packed.program.Packed) (place : Std.Usize) (i : Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) × Std.Usize)
  := do
  loop
    (fun i1 => packed.program.Packed.clear_at_loop.body self place i1)
    i

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::clear_at]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.clear_at
  (self : packed.program.Packed) (place : Std.Usize) :
  Result (Slice field.Fp)
  := do
  let (v, i) ← packed.program.Packed.clear_at_loop self place 0#usize
  let i1 := alloc.vec.Vec.len v
  massert (i < i1)
  let (_, v1) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      (alloc.vec.Vec field.Fp))) v i
  ok (alloc.vec.Vec.deref v1)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::on_w]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.on_w
  (self : packed.program.Packed) (number : Std.Usize) :
  Result program.Wires
  := do
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
      self.outs number
  let b ← program.Wires.is_empty w
  massert (¬ b)
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wires)
    self.outs number

/-- [moulin_majority_full::packed::program::part]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.part
  (values : Slice field.Fp) («at» : Std.Usize) (count : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let b ← core.slice.Slice.is_empty values
  if b
  then
    let v ←
      alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO count
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  else
    let i ← «at» + count
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) values { start := «at», «end» := i }
    let v ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Layout}::tied_values]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Layout.tied_values
  (self : packed.program.Layout) : Result Std.Usize := do
  let i ← self.width * self.k
  i * self.tied

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Layout}::mixing_values]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Layout.mixing_values
  (self : packed.program.Layout) : Result Std.Usize := do
  self.width * self.mixing

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::hidden]: loop body 1:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.hidden_loop0_loop0.body
  (k : Std.Usize) (width : Std.Usize) (mixing : Std.Usize) (first : Std.Usize)
  (number : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some s =>
    let i ← packed.deal.hidden_place width k mixing number s
    let i1 ← first + i
    let i2 ← lift (UScalar.cast .U32 i1)
    let wires1 ← alloc.vec.Vec.push wires i2
    ok (cont (iter1, wires1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::hidden]: loop 1:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.hidden_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (width : Std.Usize)
  (mixing : Std.Usize) (first : Std.Usize) (wires : alloc.vec.Vec program.Wire)
  (number : Std.Usize) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, wires1) => packed.program.Packed.hidden_loop0_loop0.body k
      width mixing first number iter1 wires1)
    (iter, wires)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::hidden]: loop body 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.hidden_loop0.body
  (p : program.Program) (k : Std.Usize) (i : Std.Usize) (width : Std.Usize)
  (mixing : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (covers : Slice Std.U32)
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (program.Wires × program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let s := alloc.vec.Vec.deref wires
    let (w, p1) ← program.Program.list p s
    ok (done (w, p1))
  | some p1 =>
    let i7 ← Slice.index_usize covers p1
    let number ← lift (UScalar.cast .Usize i7)
    let i8 ←
      packed.program.Layout.mixing_values
        {
          k,
          attempts := i,
          width,
          mixing,
          tied := i1,
          cx := i2,
          covers := i3,
          plain := i4,
          kept := i5,
          signs := i6
        }
    massert (number >= i8)
    let i9 ←
      packed.program.Layout.first_zero
        {
          k,
          attempts := i,
          width,
          mixing,
          tied := i1,
          cx := i2,
          covers := i3,
          plain := i4,
          kept := i5,
          signs := i6
        }
    massert (number < i9)
    let wires1 ←
      packed.program.Packed.hidden_loop0_loop0 { start := 0#usize, «end» := k }
        k width mixing first wires number
    ok (cont (iter1, wires1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::hidden]: loop 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.hidden_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Program) (k : Std.Usize)
  (i : Std.Usize) (width : Std.Usize) (mixing : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (covers : Slice Std.U32) (first : Std.Usize)
  (wires : alloc.vec.Vec program.Wire) :
  Result (program.Wires × program.Program)
  := do
  loop
    (fun (iter1, wires1) => packed.program.Packed.hidden_loop0.body p k i width
      mixing i1 i2 i3 i4 i5 i6 covers first iter1 wires1)
    (iter, wires)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::hidden]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.hidden
  (self : packed.program.Packed) (covers : Slice Std.U32) :
  Result (program.Wires × packed.program.Packed)
  := do
  let i ← packed.program.Layout.tied_values self.layout
  let first ← self.layout.kept - i
  let i1 := Slice.len covers
  let i2 ← self.layout.k * i1
  let wires := alloc.vec.Vec.with_capacity program.Wire i2
  let i3 := Slice.len covers
  let (w, p) ←
    packed.program.Packed.hidden_loop0 { start := 0#usize, «end» := i3 }
      self.summed self.layout.k self.layout.attempts self.layout.width
      self.layout.mixing self.layout.tied self.layout.cx self.layout.covers
      self.layout.plain self.layout.kept self.layout.signs covers first wires
  ok (w, { self with summed := p })

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop body 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop0.body
  (k : Std.Usize) (to_s : Slice field.Fp) (clear : Slice field.Fp)
  (reads : Slice (alloc.vec.Vec field.Fp))
  (in_transit : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
  packed.program.Ends)) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) (s : Std.Usize)
  (w : Std.Usize) (c : Std.Usize) (total : Std.Usize)
  (values : secret.Secret (alloc.vec.Vec field.Fp))
  (later : alloc.vec.Vec (packed.program.Ends × Std.Usize × Std.Usize ×
  Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec field.Fp))) × Std.Usize × Std.Usize × Std.Usize × Std.Usize
    × (secret.Secret (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec
    (packed.program.Ends × Std.Usize × Std.Usize × Std.Usize))) ((alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec field.Fp))) × Std.Usize × Std.Usize × Std.Usize × Std.Usize
    × (secret.Secret (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec
    (packed.program.Ends × Std.Usize × Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, s, w, c, total, values, later))
  | some i =>
    let (place, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        packed.reveal.Reveal × packed.program.Ends)) in_transit i
    let (_, r, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        packed.reveal.Reveal × packed.program.Ends)) in_transit i
    let n ← packed.reveal.Reveal.len r
    let (_, _, ends) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        packed.reveal.Reveal × packed.program.Ends)) in_transit i
    let (v2, s1, w1, c1, values1, later1) ←
      match ends with
      | packed.program.Ends.Roots =>
        do
        let s2 ← packed.program.part to_s s n
        let v3 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
        let s3 := alloc.vec.Vec.deref v3
        let values2 ←
          secret.SecretVec.extend_from_slice
            field.Fp.Insts.ZeroizeDefaultIsZeroes values s3
        let i1 ← s + n
        let later2 ←
          alloc.vec.Vec.push later (packed.program.Ends.Roots, i1, n, i)
        let i2 ← 2#usize * n
        let s4 ← s + i2
        ok (v, s4, w, c, values2, later2)
      | packed.program.Ends.Receives =>
        do
        let s2 ← packed.program.part to_s s n
        let v3 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
        let s3 := alloc.vec.Vec.deref v3
        let values2 ←
          secret.SecretVec.extend_from_slice
            field.Fp.Insts.ZeroizeDefaultIsZeroes values s3
        let later2 ←
          alloc.vec.Vec.push later (packed.program.Ends.Receives, s, n, i)
        let s4 ← s + n
        ok (v, s4, w, c, values2, later2)
      | packed.program.Ends.Mixed _ =>
        do
        let s2 ← packed.program.part to_s s n
        let v3 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
        let s3 := alloc.vec.Vec.deref v3
        let values2 ←
          secret.SecretVec.extend_from_slice
            field.Fp.Insts.ZeroizeDefaultIsZeroes values s3
        let later2 ← alloc.vec.Vec.push later (ends, s, n, i)
        let s4 ← s + n
        ok (v, s4, w, c, values2, later2)
      | packed.program.Ends.Bits =>
        do
        let v3 ←
          alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO n
        let s2 := alloc.vec.Vec.deref v3
        let values2 ←
          secret.SecretVec.extend_from_slice
            field.Fp.Insts.ZeroizeDefaultIsZeroes values s2
        let i1 ← k * n
        let i2 ← c + i1
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) clear
            { start := c, «end» := i2 }
        let v4 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s3
        let v5 ← alloc.vec.Vec.push v (place, v4)
        let i3 ← k * n
        let later2 ←
          alloc.vec.Vec.push later (packed.program.Ends.Bits, c, i3, i)
        let i4 ← k * n
        let c2 ← c + i4
        ok (v5, s, w, c2, values2, later2)
      | packed.program.Ends.Kept _ =>
        do
        let v3 ←
          alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO n
        let s2 := alloc.vec.Vec.deref v3
        let values2 ←
          secret.SecretVec.extend_from_slice
            field.Fp.Insts.ZeroizeDefaultIsZeroes values s2
        let i1 ← k * n
        let later2 ← alloc.vec.Vec.push later (ends, w, i1, i)
        let i2 ← k * n
        let w2 ← w + i2
        ok (v, s, w2, c, values2, later2)
      | packed.program.Ends.Clear _ =>
        do
        let v3 ←
          alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO n
        let s2 := alloc.vec.Vec.deref v3
        let values2 ←
          secret.SecretVec.extend_from_slice
            field.Fp.Insts.ZeroizeDefaultIsZeroes values s2
        let i1 ← k * n
        let later2 ← alloc.vec.Vec.push later (ends, c, i1, i)
        let i2 ← k * n
        let c2 ← c + i2
        ok (v, s, w, c2, values2, later2)
    let i1 := Slice.len reads
    let v3 ←
      if i < i1
      then
        do
        let v4 ← Slice.index_usize reads i
        let v5 ← alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v4
        alloc.vec.Vec.push v1 (place, v5)
      else ok v1
    let total1 ← total + n
    ok (cont (iter1, v2, v3, s1, w1, c1, total1, values1, later1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop0
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (to_s : Slice field.Fp) (clear : Slice field.Fp)
  (reads : Slice (alloc.vec.Vec field.Fp))
  (in_transit : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
  packed.program.Ends)) (s : Std.Usize) (w : Std.Usize) (c : Std.Usize)
  (total : Std.Usize) (values : secret.Secret (alloc.vec.Vec field.Fp))
  (later : alloc.vec.Vec (packed.program.Ends × Std.Usize × Std.Usize ×
  Std.Usize)) :
  Result ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) × Std.Usize ×
    Std.Usize × Std.Usize × Std.Usize × (secret.Secret (alloc.vec.Vec
    field.Fp)) × (alloc.vec.Vec (packed.program.Ends × Std.Usize × Std.Usize ×
    Std.Usize)))
  := do
  loop
    (fun (iter1, v2, v3, s1, w1, c1, total1, values1, later1) =>
      packed.program.Packed.receive_loop0.body k to_s clear reads in_transit
      iter1 v2 v3 s1 w1 c1 total1 values1 later1)
    (iter, v, v1, s, w, c, total, values, later)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop body 1:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (secret.Secret (alloc.vec.Vec field.Fp)))) (alloc.vec.Vec (secret.Secret
    (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some _ =>
    let s ←
      secret.Secret.Insts.CoreDefaultDefault.default
        (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes)
    let v1 ← alloc.vec.Vec.push v s
    ok (cont (iter1, v1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop 1:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) :
  Result (alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, v1) => packed.program.Packed.receive_loop1.body iter1 v1)
    (iter, v)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop body 3:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop2_loop0.body
  (to_s : Slice field.Fp) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 v
    let i ← «at» + v
    let f1 ← Slice.index_usize to_s i
    let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v2, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v2 v
    let v3 := index_mut_back f2
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop 3:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (to_s : Slice field.Fp)
  («at» : Std.Usize) (out : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, out1) => packed.program.Packed.receive_loop2_loop0.body to_s
      «at» iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop body 2:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop2.body
  (to_s : Slice field.Fp) (to_w : Slice field.Fp) (clear : Slice field.Fp)
  (in_transit : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
  packed.program.Ends))
  (later : alloc.vec.Vec (packed.program.Ends × Std.Usize × Std.Usize ×
  Std.Usize)) (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : program.Program) (p1 : program.Program) (l : packed.program.Layout)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i2 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i3 : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (holds1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    program.Program × packed.program.Layout × (secret.Secret (alloc.vec.Vec
    field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq)) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)
    × (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
    × Std.Usize × (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
    packed.program.Ends)) × Std.Usize × (alloc.vec.Vec packed.reveal.Reveal) ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec
    field.Fp)) × program.Wires × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    field.Fp))) × (alloc.vec.Vec program.Wires) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec (secret.Secret (alloc.vec.Vec
    field.Fp))) × Bool × Bool) (program.Program × program.Program ×
    packed.program.Layout × (secret.Secret (alloc.vec.Vec field.Fp)) ×
    (secret.Secret (alloc.vec.Vec field.Fq)) × (secret.Secret (alloc.vec.Vec
    field.Fp)) × Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends)) ×
    Std.Usize × (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
    packed.program.Ends)) × Std.Usize × (alloc.vec.Vec packed.reveal.Reveal) ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec
    field.Fp)) × program.Wires × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    field.Fp))) × (alloc.vec.Vec program.Wires) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec (secret.Secret (alloc.vec.Vec
    field.Fp))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3, s4, w, v4,
      v5, v6, v7, b))
  | some j =>
    let (ends, «at», count, i4) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (packed.program.Ends × Std.Usize × Std.Usize × Std.Usize)) later j
    let (_, r, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        packed.reveal.Reveal × packed.program.Ends)) in_transit i4
    match ends with
    | packed.program.Ends.Roots =>
      let delta ← packed.program.part to_s «at» count
      if holds1
      then
        let v8 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) delta
        let s5 := alloc.vec.Vec.deref v8
        let (w1, p2) ← program.Program.given p count s5
        let i5 ← «at» - count
        let i6 ← «at» + count
        let s6 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) to_s
            { start := i5, «end» := i6 }
        let v9 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s6
        let s7 ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) v9
        let i7 ← first + i4
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (secret.Secret (alloc.vec.Vec field.Fp))) v7 i7
        let v10 := index_mut_back s7
        ok (cont (iter1, p2, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3,
          s3, s4, w1, v4, v5, v6, v10, b, true))
      else
        let v8 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) delta
        let s5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            field.Fp) v8 { «end» := 0#usize }
        let (w1, p2) ← program.Program.given p count s5
        ok (cont (iter1, p2, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3,
          s3, s4, w1, v4, v5, v6, v7, b, false))
    | packed.program.Ends.Receives =>
      if holds1
      then
        let i5 ← «at» + count
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) to_s
            { start := «at», «end» := i5 }
        let v8 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s5
        let s6 ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) v8
        let i6 ← first + i4
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (secret.Secret (alloc.vec.Vec field.Fp))) v7 i6
        let v9 := index_mut_back s6
        ok (cont (iter1, p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3,
          s4, w, v4, v5, v6, v9, b, true))
      else
        ok (cont (iter1, p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3,
          s4, w, v4, v5, v6, v7, b, false))
    | packed.program.Ends.Mixed masks =>
      let out ← program.Program.points_at p masks
      let v8 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) out
      let i5 := alloc.vec.Vec.len v8
      let out1 ←
        packed.program.Packed.receive_loop2_loop0
          { start := 0#usize, «end» := i5 } to_s «at» out
      let i6 ← first + i4
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (secret.Secret (alloc.vec.Vec field.Fp))) v7 i6
      let v9 := index_mut_back out1
      ok (cont (iter1, p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3,
        s4, w, v4, v5, v6, v9, b, holds1))
    | packed.program.Ends.Bits =>
      if holds1
      then
        let i5 ← «at» + count
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) clear
            { start := «at», «end» := i5 }
        let v8 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s5
        let s6 ←
          secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) v8
        let i6 ← first + i4
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (secret.Secret (alloc.vec.Vec field.Fp))) v7 i6
        let v9 := index_mut_back s6
        ok (cont (iter1, p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3,
          s4, w, v4, v5, v6, v9, b, true))
      else
        ok (cont (iter1, p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3,
          s4, w, v4, v5, v6, v7, b, false))
    | packed.program.Ends.Kept number =>
      let points ← packed.program.part to_w «at» count
      let b1 ← core.slice.Slice.is_empty to_w
      if b1
      then
        let v8 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) points
        let s5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            field.Fp) v8 { «end» := 0#usize }
        let (given, p2) ← program.Program.given p1 count s5
        let s6 := alloc.vec.Vec.deref r.covers
        let (hidden, self) ←
          packed.program.Packed.hidden
            {
              wide := p,
              summed := p2,
              layout := l,
              covers := s,
              kept_q := s1,
              kept := s2,
              zeros := i,
              ties := i1,
              served := v,
              named := v1,
              next := i2,
              in_transit := v2,
              places := i3,
              reveals := v3,
              given := s3,
              given_kept := s4,
              delta := w,
              clear := v4,
              outs := v5,
              reads := v6,
              outputs := v7,
              closed := b
            } s6
        let (w1, p3) ←
          program.Program.combine self.summed hidden field.Fp.ONE given
            field.Fp.ONE
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            program.Wires) self.outs number
        let v9 := index_mut_back w1
        let w2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Wires) v9 number
        let s7 ← program.Program.points_at p3 w2
        let i5 ← first + i4
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (secret.Secret (alloc.vec.Vec field.Fp))) self.outputs i5
        let v10 := index_mut_back1 s7
        ok (cont (iter1, self.wide, p3, self.layout, self.covers, self.kept_q,
          self.kept, self.zeros, self.ties, self.served, self.named, 
          self.next, self.in_transit, self.places, self.reveals, self.given,
          self.given_kept, self.delta, self.clear, v9, self.reads, v10,
          self.closed, holds1))
      else
        let v8 ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            field.Fp.Insts.ZeroizeDefaultIsZeroes) points
        let s5 := alloc.vec.Vec.deref v8
        let (given, p2) ← program.Program.given p1 count s5
        let s6 := alloc.vec.Vec.deref r.covers
        let (hidden, self) ←
          packed.program.Packed.hidden
            {
              wide := p,
              summed := p2,
              layout := l,
              covers := s,
              kept_q := s1,
              kept := s2,
              zeros := i,
              ties := i1,
              served := v,
              named := v1,
              next := i2,
              in_transit := v2,
              places := i3,
              reveals := v3,
              given := s3,
              given_kept := s4,
              delta := w,
              clear := v4,
              outs := v5,
              reads := v6,
              outputs := v7,
              closed := b
            } s6
        let (w1, p3) ←
          program.Program.combine self.summed hidden field.Fp.ONE given
            field.Fp.ONE
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            program.Wires) self.outs number
        let v9 := index_mut_back w1
        let w2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Wires) v9 number
        let s7 ← program.Program.points_at p3 w2
        let i5 ← first + i4
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (secret.Secret (alloc.vec.Vec field.Fp))) self.outputs i5
        let v10 := index_mut_back1 s7
        ok (cont (iter1, self.wide, p3, self.layout, self.covers, self.kept_q,
          self.kept, self.zeros, self.ties, self.served, self.named, 
          self.next, self.in_transit, self.places, self.reveals, self.given,
          self.given_kept, self.delta, self.clear, v9, self.reads, v10,
          self.closed, holds1))
    | packed.program.Ends.Clear number =>
      let i5 ← «at» + count
      let s5 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice field.Fp) clear
          { start := «at», «end» := i5 }
      let (numbers, p2) ← program.Program.keep p1 s5
      let s6 := alloc.vec.Vec.deref r.covers
      let (hidden, self) ←
        packed.program.Packed.hidden
          {
            wide := p,
            summed := p2,
            layout := l,
            covers := s,
            kept_q := s1,
            kept := s2,
            zeros := i,
            ties := i1,
            served := v,
            named := v1,
            next := i2,
            in_transit := v2,
            places := i3,
            reveals := v3,
            given := s3,
            given_kept := s4,
            delta := w,
            clear := v4,
            outs := v5,
            reads := v6,
            outputs := v7,
            closed := b
          } s6
      let w1 ← program.Program.one self.summed
      let one ← program.Wires.repeat w1 count
      let b1 ← program.By.ONE
      let b2 ← program.By.kept field.Fp.ONE numbers
      let s7 ←
        lift (Array.to_slice (Array.make 2#usize [ (hidden, b1), (one, b2) ]))
      let (w2, p3) ← program.Program.lanes self.summed s7
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          program.Wires) self.outs number
      let v8 := index_mut_back w2
      let w3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Wires) v8 number
      let s8 ← program.Program.points_at p3 w3
      let i6 ← first + i4
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (secret.Secret (alloc.vec.Vec field.Fp))) self.outputs i6
      let v9 := index_mut_back1 s8
      ok (cont (iter1, self.wide, p3, self.layout, self.covers, self.kept_q,
        self.kept, self.zeros, self.ties, self.served, self.named, self.next,
        self.in_transit, self.places, self.reveals, self.given,
        self.given_kept, self.delta, self.clear, v8, self.reads, v9,
        self.closed, holds1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop 2:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop2
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (p1 : program.Program) (l : packed.program.Layout)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i2 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i3 : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (to_s : Slice field.Fp) (to_w : Slice field.Fp) (clear : Slice field.Fp)
  (in_transit : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
  packed.program.Ends))
  (later : alloc.vec.Vec (packed.program.Ends × Std.Usize × Std.Usize ×
  Std.Usize)) (holds1 : Bool) (first : Std.Usize) :
  Result (program.Program × program.Program × packed.program.Layout ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec
    field.Fq)) × (secret.Secret (alloc.vec.Vec field.Fp)) × Std.Usize ×
    Std.Usize × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec (Std.Usize ×
    packed.reveal.Reveal × packed.program.Ends)) × Std.Usize × (alloc.vec.Vec
    (Std.Usize × packed.reveal.Reveal × packed.program.Ends)) × Std.Usize ×
    (alloc.vec.Vec packed.reveal.Reveal) × (secret.Secret (alloc.vec.Vec
    field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fp)) × program.Wires ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec
    program.Wires) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) ×
    (alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) × Bool)
  := do
  loop
    (fun (iter1, p2, p3, l1, s5, s6, s7, i4, i5, v8, v9, i6, v10, i7, v11, s8,
      s9, w1, v12, v13, v14, v15, b1, holds2) =>
      packed.program.Packed.receive_loop2.body to_s to_w clear in_transit later
      first iter1 p2 p3 l1 s5 s6 s7 i4 i5 v8 v9 i6 v10 i7 v11 s8 s9 w1 v12 v13
      v14 v15 b1 holds2)
    (iter, p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3, s4, w, v4,
      v5, v6, v7, b, holds1)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop body 4:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop3.body
  (in_transit : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
  packed.program.Ends)) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec packed.reveal.Reveal) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    packed.reveal.Reveal)) (alloc.vec.Vec packed.reveal.Reveal))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (_, r, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        packed.reveal.Reveal × packed.program.Ends)) in_transit i
    let r1 ← packed.reveal.Reveal.Insts.CoreCloneClone.clone r
    let v1 ← alloc.vec.Vec.push v r1
    ok (cont (iter1, v1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]: loop 4:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.receive_loop3
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec packed.reveal.Reveal)
  (in_transit : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
  packed.program.Ends)) :
  Result (alloc.vec.Vec packed.reveal.Reveal)
  := do
  loop
    (fun (iter1, v1) => packed.program.Packed.receive_loop3.body in_transit
      iter1 v1)
    (iter, v)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::receive]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.receive
  (self : packed.program.Packed) (to_s : Slice field.Fp)
  (to_w : Slice field.Fp) (clear : Slice field.Fp)
  (reads : Slice (alloc.vec.Vec field.Fp)) :
  Result packed.program.Packed
  := do
  let (in_transit, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Std.Usize ×
      packed.reveal.Reveal × packed.program.Ends)) self.in_transit
  let values ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new field.Fp)
  let i := alloc.vec.Vec.len in_transit
  let (v1, v2, s, w, c, total, values1, later) ←
    packed.program.Packed.receive_loop0 { start := 0#usize, «end» := i }
      self.layout.k self.clear self.reads to_s clear reads in_transit 0#usize
      0#usize 0#usize 0#usize values (alloc.vec.Vec.new (packed.program.Ends ×
      Std.Usize × Std.Usize × Std.Usize))
  let i1 := Slice.len clear
  massert (c = i1)
  let b ← core.slice.Slice.is_empty to_s
  if b
  then ok ()
  else let i2 := Slice.len to_s
       massert (s = i2)
  let b1 ← core.slice.Slice.is_empty to_w
  if b1
  then ok ()
  else let i2 := Slice.len to_w
       massert (w = i2)
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
  let s1 := alloc.vec.Vec.deref v3
  let p ← program.Program.receive self.wide s1
  let i2 ← self.places + total
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.covers
  let b2 ← alloc.vec.Vec.is_empty Global v4
  let first := alloc.vec.Vec.len self.outputs
  let i3 := alloc.vec.Vec.len in_transit
  let v5 ←
    packed.program.Packed.receive_loop1 { start := 0#usize, «end» := i3 }
      self.outputs
  let i4 := alloc.vec.Vec.len later
  let (p1, p2, l, s2, s3, s4, i5, i6, v6, v7, i7, v8, i8, v9, s5, s6, w1, v10,
    v11, v12, v13, b3) ←
    packed.program.Packed.receive_loop2 { start := 0#usize, «end» := i4 } p
      self.summed self.layout self.covers self.kept_q self.kept self.zeros
      self.ties self.served self.named self.next v i2 self.reveals self.given
      self.given_kept self.delta v1 self.outs v2 v5 self.closed to_s to_w clear
      in_transit later (¬ b2) first
  let i9 := alloc.vec.Vec.len in_transit
  let v14 ←
    packed.program.Packed.receive_loop3 { start := 0#usize, «end» := i9 } v9
      in_transit
  let s7 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes s5
      to_s
  let s8 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes s6
      to_w
  ok
    {
      wide := p1,
      summed := p2,
      layout := l,
      covers := s2,
      kept_q := s3,
      kept := s4,
      zeros := i5,
      ties := i6,
      served := v6,
      named := v7,
      next := i7,
      in_transit := v8,
      places := i8,
      reveals := v14,
      given := s7,
      given_kept := s8,
      delta := w1,
      clear := v10,
      outs := v11,
      reads := v12,
      outputs := v13,
      closed := b3
    }

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::schedule]: loop body 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.schedule_loop0.body
  (forms : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (p1 : program.Program) (l : packed.program.Layout)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i2 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (place : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (reveals : alloc.vec.Vec packed.reveal.Reveal) (place1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    program.Program × packed.program.Layout × (secret.Secret (alloc.vec.Vec
    field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq)) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)
    × (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
    × Std.Usize × (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
    packed.program.Ends)) × Std.Usize × (alloc.vec.Vec packed.reveal.Reveal) ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec
    field.Fp)) × program.Wires × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    field.Fp))) × (alloc.vec.Vec program.Wires) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec (secret.Secret (alloc.vec.Vec
    field.Fp))) × Bool × (alloc.vec.Vec packed.reveal.Reveal) × Std.Usize)
    (program.Program × program.Program × packed.program.Layout × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq)) ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × Std.Usize × Std.Usize ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal
    × packed.program.Ends)) × Std.Usize × (alloc.vec.Vec (Std.Usize ×
    packed.reveal.Reveal × packed.program.Ends)) × Std.Usize × (alloc.vec.Vec
    packed.reveal.Reveal) × (secret.Secret (alloc.vec.Vec field.Fp)) ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × program.Wires × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec program.Wires) ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec
    (secret.Secret (alloc.vec.Vec field.Fp))) × Bool × (alloc.vec.Vec
    packed.reveal.Reveal)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, place, v3, s3, s4, w,
      v4, v5, v6, v7, b, reveals))
  | some f =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) forms f
    let len ← Array.index_usize a 0#usize
    let products ← Array.index_usize a 1#usize
    let i3 := alloc.vec.Vec.len v1
    let named : Bool ←
      if i2 < i3
      then
        do
        let (i4, _, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × packed.reveal.Reveal × packed.program.Ends)) v1 i2
        ok (i4 = place1)
      else ok false
    let (self, reveal, ends) ←
      if named
      then
        do
        let i4 ← i2 + 1#usize
        let i5 ← i4 - 1#usize
        let (_, r, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × packed.reveal.Reveal × packed.program.Ends)) v1 i5
        let r1 ← packed.reveal.Reveal.Insts.CoreCloneClone.clone r
        let i6 ← i4 - 1#usize
        let (_, _, e) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize
            × packed.reveal.Reveal × packed.program.Ends)) v1 i6
        ok
          (({
              wide := p,
              summed := p1,
              layout := l,
              covers := s,
              kept_q := s1,
              kept := s2,
              zeros := i,
              ties := i1,
              served := v,
              named := v1,
              next := i4,
              in_transit := v2,
              places := place,
              reveals := v3,
              given := s3,
              given_kept := s4,
              delta := w,
              clear := v4,
              outs := v5,
              reads := v6,
              outputs := v7,
              closed := b
            } : packed.program.Packed), r1, e)
      else
        do
        let (p2, k, v8, e) ←
          if products > 0#usize
          then
            do
            let (v9, self1) ←
              packed.program.Packed.take
                {
                  wide := p,
                  summed := p1,
                  layout := l,
                  covers := s,
                  kept_q := s1,
                  kept := s2,
                  zeros := i,
                  ties := i1,
                  served := v,
                  named := v1,
                  next := i2,
                  in_transit := v2,
                  places := place,
                  reveals := v3,
                  given := s3,
                  given_kept := s4,
                  delta := w,
                  clear := v4,
                  outs := v5,
                  reads := v6,
                  outputs := v7,
                  closed := b
                } len false
            ok (self1, packed.reveal.Kind.Masked, v9,
              packed.program.Ends.Receives)
          else
            do
            let (v9, self1) ←
              packed.program.Packed.take
                {
                  wide := p,
                  summed := p1,
                  layout := l,
                  covers := s,
                  kept_q := s1,
                  kept := s2,
                  zeros := i,
                  ties := i1,
                  served := v,
                  named := v1,
                  next := i2,
                  in_transit := v2,
                  places := place,
                  reveals := v3,
                  given := s3,
                  given_kept := s4,
                  delta := w,
                  clear := v4,
                  outs := v5,
                  reads := v6,
                  outputs := v7,
                  closed := b
                } len false
            ok (self1, packed.reveal.Kind.Good, v9, packed.program.Ends.Bits)
        ok (p2, ({ kind := k, covers := v8 } : packed.reveal.Reveal), e)
    let i4 ← packed.reveal.Reveal.len reveal
    massert (i4 = len)
    let r ← packed.reveal.Reveal.Insts.CoreCloneClone.clone reveal
    let v8 ← alloc.vec.Vec.push self.in_transit (place1, r, ends)
    let reveals1 ← alloc.vec.Vec.push reveals reveal
    let place2 ← place1 + len
    ok (cont (iter1, self.wide, self.summed, self.layout, self.covers,
      self.kept_q, self.kept, self.zeros, self.ties, self.served, self.named,
      self.next, v8, self.places, self.reveals, self.given, self.given_kept,
      self.delta, self.clear, self.outs, self.reads, self.outputs, self.closed,
      reveals1, place2))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::schedule]: loop 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.schedule_loop0
  (iter : core.ops.range.Range Std.Usize) (p : program.Program)
  (p1 : program.Program) (l : packed.program.Layout)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (s1 : secret.Secret (alloc.vec.Vec field.Fq))
  (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (i2 : Std.Usize)
  (v2 : alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends))
  (place : Std.Usize) (v3 : alloc.vec.Vec packed.reveal.Reveal)
  (s3 : secret.Secret (alloc.vec.Vec field.Fp))
  (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires)
  (v4 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v5 : alloc.vec.Vec program.Wires)
  (v6 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp)))
  (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
  (forms : alloc.vec.Vec (Array Std.Usize 2#usize))
  (reveals : alloc.vec.Vec packed.reveal.Reveal) (place1 : Std.Usize) :
  Result (program.Program × program.Program × packed.program.Layout ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec
    field.Fq)) × (secret.Secret (alloc.vec.Vec field.Fp)) × Std.Usize ×
    Std.Usize × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec (Std.Usize ×
    packed.reveal.Reveal × packed.program.Ends)) × Std.Usize × (alloc.vec.Vec
    (Std.Usize × packed.reveal.Reveal × packed.program.Ends)) × Std.Usize ×
    (alloc.vec.Vec packed.reveal.Reveal) × (secret.Secret (alloc.vec.Vec
    field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fp)) × program.Wires ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec
    program.Wires) × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) ×
    (alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) × Bool ×
    (alloc.vec.Vec packed.reveal.Reveal))
  := do
  loop
    (fun (iter1, p2, p3, l1, s5, s6, s7, i3, i4, v8, v9, i5, v10, place2, v11,
      s8, s9, w1, v12, v13, v14, v15, b1, reveals1, place3) =>
      packed.program.Packed.schedule_loop0.body forms iter1 p2 p3 l1 s5 s6 s7
      i3 i4 v8 v9 i5 v10 place2 v11 s8 s9 w1 v12 v13 v14 v15 b1 reveals1
      place3)
    (iter, p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, place, v3, s3, s4, w, v4,
      v5, v6, v7, b, reveals, place1)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::schedule]: loop body 2:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.schedule_loop1_loop0.body
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (reveals : alloc.vec.Vec packed.reveal.Reveal)
  (claims : secret.Secret (alloc.vec.Vec field.Fp)) (s1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (entry : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some v =>
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) entry
    let «at» := alloc.vec.Vec.len v1
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) claims
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v2
        «at»
    let v3 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        packed.reveal.Reveal) reveals s1
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        r.covers v
    let i1 ← lift (UScalar.cast .Usize i)
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v3
        i1
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let entry1 ←
      secret.SecretVec.push field.Fp.Insts.ZeroizeDefaultIsZeroes entry f2
    ok (cont (iter1, entry1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::schedule]: loop 2:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.schedule_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (reveals : alloc.vec.Vec packed.reveal.Reveal)
  (claims : secret.Secret (alloc.vec.Vec field.Fp))
  (entry : secret.Secret (alloc.vec.Vec field.Fp)) (s1 : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, entry1) => packed.program.Packed.schedule_loop1_loop0.body s
      reveals claims s1 iter1 entry1)
    (iter, entry)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::schedule]: loop body 1:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.schedule_loop1.body
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (reveals : alloc.vec.Vec packed.reveal.Reveal)
  (claims : secret.Secret (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (entry : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec field.Fp))) (secret.Secret (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some s1 =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        packed.reveal.Reveal) reveals s1
    let i ← packed.reveal.Reveal.len r
    let entry1 ←
      packed.program.Packed.schedule_loop1_loop0
        { start := 0#usize, «end» := i } s reveals claims entry s1
    ok (cont (iter1, entry1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::schedule]: loop 1:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.schedule_loop1
  (iter : core.ops.range.Range Std.Usize)
  (s : secret.Secret (alloc.vec.Vec field.Fp))
  (reveals : alloc.vec.Vec packed.reveal.Reveal)
  (claims : secret.Secret (alloc.vec.Vec field.Fp))
  (entry : secret.Secret (alloc.vec.Vec field.Fp)) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, entry1) => packed.program.Packed.schedule_loop1.body s reveals
      claims iter1 entry1)
    (iter, entry)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::schedule]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.schedule
  (self : packed.program.Packed) :
  Result (((alloc.vec.Vec packed.reveal.Reveal) × (secret.Secret (alloc.vec.Vec
    field.Fp))) × packed.program.Packed)
  := do
  massert (¬ self.closed)
  let forms ← program.Program.forms_waiting self.wide
  let i := alloc.vec.Vec.len forms
  let reveals := alloc.vec.Vec.with_capacity packed.reveal.Reveal i
  let i1 := alloc.vec.Vec.len forms
  let (p, p1, l, s, s1, s2, i2, i3, v, v1, i4, v2, i5, v3, s3, s4, w, v4, v5,
    v6, v7, b, reveals1) ←
    packed.program.Packed.schedule_loop0 { start := 0#usize, «end» := i1 }
      self.wide self.summed self.layout self.covers self.kept_q self.kept
      self.zeros self.ties self.served self.named self.next self.in_transit
      self.places self.reveals self.given self.given_kept self.delta 
      self.clear self.outs self.reads self.outputs false forms reveals
      self.places
  let claims ← program.Program.outbound p
  let v8 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) claims
  let i6 := alloc.vec.Vec.len v8
  let v9 := alloc.vec.Vec.with_capacity field.Fp i6
  let entry ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v9
  let v10 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) claims
  let b1 ← alloc.vec.Vec.is_empty Global v10
  if b1
  then
    ok ((reveals1, entry),
      {
        wide := p,
        summed := p1,
        layout := l,
        covers := s,
        kept_q := s1,
        kept := s2,
        zeros := i2,
        ties := i3,
        served := v,
        named := v1,
        next := i4,
        in_transit := v2,
        places := i5,
        reveals := v3,
        given := s3,
        given_kept := s4,
        delta := w,
        clear := v4,
        outs := v5,
        reads := v6,
        outputs := v7,
        closed := b
      })
  else
    let i7 := alloc.vec.Vec.len reveals1
    let entry1 ←
      packed.program.Packed.schedule_loop1 { start := 0#usize, «end» := i7 } s
        reveals1 claims entry
    ok ((reveals1, entry1),
      {
        wide := p,
        summed := p1,
        layout := l,
        covers := s,
        kept_q := s1,
        kept := s2,
        zeros := i2,
        ties := i3,
        served := v,
        named := v1,
        next := i4,
        in_transit := v2,
        places := i5,
        reveals := v3,
        given := s3,
        given_kept := s4,
        delta := w,
        clear := v4,
        outs := v5,
        reads := v6,
        outputs := v7,
        closed := b
      })

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::read_at]: loop body 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.read_at_loop.body
  (self : packed.program.Packed) (place : Std.Usize) (i : Std.Usize) :
  Result (ControlFlow Std.Usize ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    field.Fp))) × Std.Usize))
  := do
  let i1 := alloc.vec.Vec.len self.reads
  if i < i1
  then
    let (i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec field.Fp))) self.reads i
    if i2 != place
    then let i3 ← i + 1#usize
         ok (cont i3)
    else ok (done (self.reads, i))
  else ok (done (self.reads, i))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::read_at]: loop 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.read_at_loop
  (self : packed.program.Packed) (place : Std.Usize) (i : Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) × Std.Usize)
  := do
  loop
    (fun i1 => packed.program.Packed.read_at_loop.body self place i1)
    i

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::read_at]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.read_at
  (self : packed.program.Packed) (place : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let (v, i) ← packed.program.Packed.read_at_loop self place 0#usize
  let i1 := alloc.vec.Vec.len v
  if i < i1
  then
    let (_, v1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        (alloc.vec.Vec field.Fp))) v i
    alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v1
  else ok (alloc.vec.Vec.new field.Fp)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::nx]: loop body 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.nx_loop.body
  (self : packed.program.Packed) (pairs : Array program.Wires 2#usize)
  («at» : Slice Std.U32) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Std.Usize × Std.Usize ×
    program.Program × program.Program × packed.program.Layout × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq)) ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × Std.Usize × Std.Usize ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal
    × packed.program.Ends)) × Std.Usize × (alloc.vec.Vec (Std.Usize ×
    packed.reveal.Reveal × packed.program.Ends)) × Std.Usize × (alloc.vec.Vec
    packed.reveal.Reveal) × (secret.Secret (alloc.vec.Vec field.Fp)) ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × program.Wires × (alloc.vec.Vec
    (Std.Usize × (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec program.Wires) ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec
    (secret.Secret (alloc.vec.Vec field.Fp))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let self1 ← packed.program.Packed.serve_once self «at»
    let i := Slice.len «at»
    let (places, p) ← program.Program.reveal_products self1.wide pairs none i
    let number := alloc.vec.Vec.len self1.outs
    let w ← program.Wires.dealt { start := 0#usize, «end» := 0#usize }
    let v ← alloc.vec.Vec.push self1.outs w
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 «at»
    let v2 ←
      alloc.vec.Vec.push self1.named (places.start,
        ({ kind := packed.reveal.Kind.Nx, covers := v1 } :
        packed.reveal.Reveal), packed.program.Ends.Kept number)
    ok (done (number, places.start, p, self1.summed, self1.layout,
      self1.covers, self1.kept_q, self1.kept, self1.zeros, self1.ties,
      self1.served, v2, self1.next, self1.in_transit, self1.places,
      self1.reveals, self1.given, self1.given_kept, self1.delta, self1.clear,
      v, self1.reads, self1.outputs, self1.closed))
  | some i =>
    let i1 ← Slice.index_usize «at» i
    let number ← lift (UScalar.cast .Usize i1)
    let i2 ← packed.program.Layout.mixing_values self.layout
    massert (number >= i2)
    let i3 ← packed.program.Layout.first_tie self.layout
    massert (number < i3)
    ok (cont iter1)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::nx]: loop 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.nx_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.program.Packed)
  (pairs : Array program.Wires 2#usize) («at» : Slice Std.U32) :
  Result (Std.Usize × Std.Usize × program.Program × program.Program ×
    packed.program.Layout × (secret.Secret (alloc.vec.Vec field.Fp)) ×
    (secret.Secret (alloc.vec.Vec field.Fq)) × (secret.Secret (alloc.vec.Vec
    field.Fp)) × Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal × packed.program.Ends)) ×
    Std.Usize × (alloc.vec.Vec (Std.Usize × packed.reveal.Reveal ×
    packed.program.Ends)) × Std.Usize × (alloc.vec.Vec packed.reveal.Reveal) ×
    (secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec
    field.Fp)) × program.Wires × (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    field.Fp))) × (alloc.vec.Vec program.Wires) × (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec field.Fp))) × (alloc.vec.Vec (secret.Secret (alloc.vec.Vec
    field.Fp))) × Bool)
  := do
  loop
    (fun iter1 => packed.program.Packed.nx_loop.body self pairs «at» iter1)
    iter

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::nx]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.nx
  (self : packed.program.Packed) (pairs : Array program.Wires 2#usize)
  («at» : Slice Std.U32) :
  Result ((Std.Usize × Std.Usize) × packed.program.Packed)
  := do
  let i := Slice.len «at»
  let (i1, i2, p, p1, l, s, s1, s2, i3, i4, v, v1, i5, v2, i6, v3, s3, s4, w,
    v4, v5, v6, v7, b) ←
    packed.program.Packed.nx_loop { start := 0#usize, «end» := i } self pairs
      «at»
  ok ((i1, i2),
    {
      wide := p,
      summed := p1,
      layout := l,
      covers := s,
      kept_q := s1,
      kept := s2,
      zeros := i3,
      ties := i4,
      served := v,
      named := v1,
      next := i5,
      in_transit := v2,
      places := i6,
      reveals := v3,
      given := s3,
      given_kept := s4,
      delta := w,
      clear := v4,
      outs := v5,
      reads := v6,
      outputs := v7,
      closed := b
    })

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::served]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.impl.served
  (self : packed.program.Packed) (number : Std.U32) : Result Bool := do
  let number1 ← lift (UScalar.cast .Usize number)
  let i ← packed.program.Layout.first_zero self.layout
  if number1 < i
  then
    let i1 ← number1 / 64#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.served i1
    let i3 ← number1 % 64#usize
    let i4 ← 1#u64 <<< i3
    let i5 ← lift (i2 &&& i4)
    ok (i5 != 0#u64)
  else ok false

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::mixed]: loop body 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.program.Packed.mixed_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) («at» : Slice Std.U32) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (masks : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some i10 =>
    let i11 ← Slice.index_usize «at» i10
    let i12 ← lift (UScalar.cast .Usize i11)
    let i13 ←
      packed.program.Layout.mixing_values
        {
          k := i,
          attempts := i1,
          width := i2,
          mixing := i3,
          tied := i4,
          cx := i5,
          covers := i6,
          plain := i7,
          kept := i8,
          signs := i9
        }
    massert (i12 < i13)
    let i14 ← Slice.index_usize «at» i10
    let i15 ← lift (UScalar.cast .Usize i14)
    let i16 ← first + i15
    let i17 ← lift (UScalar.cast .U32 i16)
    let masks1 ← alloc.vec.Vec.push masks i17
    ok (cont (iter1, masks1))

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::mixed]: loop 0:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.program.Packed.mixed_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  («at» : Slice Std.U32) (first : Std.Usize)
  (masks : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, masks1) => packed.program.Packed.mixed_loop.body i i1 i2 i3 i4
      i5 i6 i7 i8 i9 «at» first iter1 masks1)
    (iter, masks)

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::mixed]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.mixed
  (self : packed.program.Packed) (pairs : Array program.Wires 2#usize)
  («at» : Slice Std.U32) :
  Result (program.Wires × packed.program.Packed)
  := do
  let self1 ← packed.program.Packed.serve_once self «at»
  let i := Slice.len «at»
  let (places, p) ← program.Program.reveal_products self1.wide pairs none i
  let i1 ← packed.program.Layout.mixing_values self1.layout
  let first ← self1.layout.plain - i1
  let i2 := Slice.len «at»
  let masks := alloc.vec.Vec.with_capacity program.Wire i2
  let i3 := Slice.len «at»
  let masks1 ←
    packed.program.Packed.mixed_loop { start := 0#usize, «end» := i3 }
      self1.layout.k self1.layout.attempts self1.layout.width
      self1.layout.mixing self1.layout.tied self1.layout.cx self1.layout.covers
      self1.layout.plain self1.layout.kept self1.layout.signs «at» first masks
  let s := alloc.vec.Vec.deref masks1
  let (masks2, p1) ← program.Program.list p s
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 «at»
  let v1 ←
    alloc.vec.Vec.push self1.named (places.start,
      ({ kind := packed.reveal.Kind.Mixed, covers := v } :
      packed.reveal.Reveal), packed.program.Ends.Mixed masks2)
  let (w, p2) ← program.Program.unmasked p1 masks2 places
  ok (w, { self1 with wide := p2, named := v1 })

/-- [moulin_majority_full::packed::program::last_first]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.last_first
  (values : Slice field.Fp) (first : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len values
  let v := alloc.vec.Vec.with_capacity field.Fp i
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) values
      { start := first }
  let out1 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
      out s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      field.Fp) values { «end» := first }
  secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes out1
    s1

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::new]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.new
  (layout : packed.program.Layout)
  (plain : secret.Secret (alloc.vec.Vec field.Fp))
  (kept : secret.Secret (alloc.vec.Vec field.Fp))
  (kept_q : secret.Secret (alloc.vec.Vec field.Fq))
  (covers : secret.Secret (alloc.vec.Vec field.Fp)) (room : Std.Usize) :
  Result packed.program.Packed
  := do
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) plain
  let b ← alloc.vec.Vec.is_empty Global v
  let wide ←
    if b
    then
      program.Program.public layout.signs
        (Array.make 2#usize [ layout.plain, 0#usize ]) room
    else
      do
      let v1 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) plain
      let s := alloc.vec.Vec.deref v1
      let i ← packed.program.Layout.mixing_values layout
      let s1 ← packed.program.last_first s i
      program.Program.new s1 layout.signs
        (Array.make 2#usize [ layout.plain, 0#usize ]) room
  core.mem.drop plain
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) kept
  let b1 ← alloc.vec.Vec.is_empty Global v1
  let summed ←
    if b1
    then
      program.Program.public 0#usize
        (Array.make 2#usize [ 0#usize, layout.kept ]) room
    else
      do
      let v2 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) kept
      let s := alloc.vec.Vec.deref v2
      let i ← packed.program.Layout.tied_values layout
      let s1 ← packed.program.last_first s i
      program.Program.new s1 0#usize
        (Array.make 2#usize [ 0#usize, layout.kept ]) room
  core.mem.drop kept
  let s ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let i ← packed.program.Layout.first_zero layout
  let i1 ← core.num.Usize.div_ceil i 64#usize
  let v2 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let s1 ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let s2 ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fp)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes)
  let w ← program.Wires.dealt { start := 0#usize, «end» := 0#usize }
  let (covers1, packed1) ←
    packed.program.Packed.take
      {
        wide,
        summed,
        layout,
        covers,
        kept_q,
        kept := s,
        zeros := 0#usize,
        ties := 0#usize,
        served := v2,
        named :=
          (alloc.vec.Vec.new
            (Std.Usize
            ×
            packed.reveal.Reveal
            ×
            packed.program.Ends)),
        next := 0#usize,
        in_transit :=
          (alloc.vec.Vec.new
            (Std.Usize
            ×
            packed.reveal.Reveal
            ×
            packed.program.Ends)),
        places := 0#usize,
        reveals := (alloc.vec.Vec.new packed.reveal.Reveal),
        given := s1,
        given_kept := s2,
        delta := w,
        clear := (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec field.Fp))),
        outs := (alloc.vec.Vec.new program.Wires),
        reads := (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec field.Fp))),
        outputs := (alloc.vec.Vec.new (secret.Secret (alloc.vec.Vec field.Fp))),
        closed := false
      } layout.signs false
  let v3 ←
    alloc.vec.Vec.push packed1.named (0#usize,
      ({ kind := packed.reveal.Kind.Square, covers := covers1 } :
      packed.reveal.Reveal), packed.program.Ends.Roots)
  ok { packed1 with named := v3 }

/-- [moulin_majority_full::packed::program::in_order]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.in_order
  (first : Slice field.Fp) (second : Slice field.Fp) (third : Slice field.Fp) :
  Result (secret.Secret (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len first
  let i1 := Slice.len second
  let i2 ← i + i1
  let i3 := Slice.len third
  let i4 ← i2 + i3
  let v := alloc.vec.Vec.with_capacity field.Fp i4
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let out1 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
      out first
  let out2 ←
    secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes
      out1 second
  secret.SecretVec.extend_from_slice field.Fp.Insts.ZeroizeDefaultIsZeroes out2
    third

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::fits]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.fits
  (self : packed.program.Packed) (r0 : field.Ext field.Fp 8#usize 7#usize)
  (rq : field.Ext field.Fq 16#usize 5#usize) :
  Result (Array (secret.Secret (alloc.vec.Vec Std.U8)) 3#usize)
  := do
  let s ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes)
  let s1 ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes)
  let s2 ←
    secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes)
  let plain ← program.Program.plain self.wide
  let b ← core.slice.Slice.is_empty plain
  if b
  then ok (Array.make 3#usize [ s, s1, s2 ])
  else
    let i := Slice.len plain
    let i1 ← packed.program.Layout.mixing_values self.layout
    let rest ← i - i1
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) plain
        { start := rest }
    let i2 ←
      rest -
        (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
          8#usize
          7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp) plain
        { «end» := i2 }
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) self.given
    let s5 := alloc.vec.Vec.deref v
    let first ← packed.program.in_order s3 s4 s5
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) first
    let s6 := alloc.vec.Vec.deref v1
    let i3 ←
      rest -
        (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
          8#usize
          7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar)
    let s7 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) plain { start := i3, «end» := rest }
    let s8 ←
      engine.check.fit_sum field.Fp.Insts.Moulin_majority_fullFieldScalar
        (field.Ext.Insts.Moulin_majority_fullFieldElement 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar) r0 s6 s7
    massert (0#usize < 3#usize)
    let (s9, index_mut_back) ←
      Array.index_mut_usize (Array.make 3#usize [ s, s1, s2 ]) 0#usize
    let out := index_mut_back s9
    let (_, index_mut_back1) ← Array.index_mut_usize out 0#usize
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fq.Insts.ZeroizeDefaultIsZeroes) self.kept_q
    let b1 ← alloc.vec.Vec.is_empty Global v2
    if b1
    then ok (index_mut_back1 s8)
    else
      let v3 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) self.kept
      let b2 ← alloc.vec.Vec.is_empty Global v3
      let (l, kept) ←
        if b2
        then
          do
          let w ←
            program.Wires.dealt { start := 0#usize, «end» := self.layout.kept }
          let kept1 ← program.Program.points_at self.summed w
          ok (self.layout, kept1)
        else
          do
          let kept1 ←
            secret.Secret.Insts.CoreCloneClone.clone
              (core.clone.CloneallocvecVec field.Fp.Insts.CoreCloneClone)
              (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
              field.Fp.Insts.ZeroizeDefaultIsZeroes) self.kept
          ok (self.layout, kept1)
      let v4 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) kept
      let i4 := alloc.vec.Vec.len v4
      let i5 ← packed.program.Layout.tied_values l
      let rest1 ← i4 - i5
      let v5 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) kept
      let s10 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          field.Fp) v5 { start := rest1 }
      let v6 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) kept
      let i6 ←
        rest1 -
          (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
            8#usize
            7#usize
            field.Fp.Insts.Moulin_majority_fullFieldScalar)
      let s11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          field.Fp) v6 { «end» := i6 }
      let v7 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) self.given_kept
      let s12 := alloc.vec.Vec.deref v7
      let first1 ← packed.program.in_order s10 s11 s12
      let v8 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) first1
      let s13 := alloc.vec.Vec.deref v8
      let v9 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fp.Insts.ZeroizeDefaultIsZeroes) kept
      let i7 ←
        rest1 -
          (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
            8#usize
            7#usize
            field.Fp.Insts.Moulin_majority_fullFieldScalar)
      let s14 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          field.Fp) v9 { start := i7, «end» := rest1 }
      let s15 ←
        engine.check.fit_sum field.Fp.Insts.Moulin_majority_fullFieldScalar
          (field.Ext.Insts.Moulin_majority_fullFieldElement 8#usize 7#usize
          field.Fp.Insts.Moulin_majority_fullFieldScalar) r0 s13 s14
      massert (1#usize < 3#usize)
      let out1 := index_mut_back1 s8
      let (s16, index_mut_back2) ← Array.index_mut_usize out1 1#usize
      let out2 := index_mut_back2 s16
      let out3 ← Array.update out2 1#usize s15
      let v10 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) self.kept_q
      let v11 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) self.kept_q
      let i8 := alloc.vec.Vec.len v11
      let i9 ← i8 - 16#usize
      let q ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          field.Fq) v10 { «end» := i9 }
      let i10 := Slice.len q
      let i11 ←
        i10 -
          (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
            16#usize
            5#usize
            field.Fq.Insts.Moulin_majority_fullFieldScalar)
      let s17 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice field.Fq) q
          { «end» := i11 }
      let i12 := Slice.len q
      let i13 ←
        i12 -
          (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
            16#usize
            5#usize
            field.Fq.Insts.Moulin_majority_fullFieldScalar)
      let s18 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fq) q
          { start := i13 }
      let s19 ←
        engine.check.fit_sum field.Fq.Insts.Moulin_majority_fullFieldScalar
          (field.Ext.Insts.Moulin_majority_fullFieldElement 16#usize 5#usize
          field.Fq.Insts.Moulin_majority_fullFieldScalar) rq s17 s18
      massert (2#usize < 3#usize)
      let (s20, index_mut_back3) ← Array.index_mut_usize out3 2#usize
      let out4 := index_mut_back3 s20
      Array.update out4 2#usize s19

/-- [moulin_majority_full::packed::program::{impl moulin_majority_full::packed::claims::Reveals for moulin_majority_full::packed::program::Packed}::out]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.out
  (self : packed.program.Packed) (reveal : Std.Usize) (i : Std.Usize) :
  Result field.Fp
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (secret.Secret
      (alloc.vec.Vec field.Fp))) self.outputs reveal
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fp.Insts.ZeroizeDefaultIsZeroes) s
  let i1 := alloc.vec.Vec.len v
  if i < i1
  then
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (secret.Secret
        (alloc.vec.Vec field.Fp))) self.outputs reveal
    let v1 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 i
  else ok field.Fp.ZERO

/-- [moulin_majority_full::packed::program::{impl moulin_majority_full::packed::claims::Reveals for moulin_majority_full::packed::program::Packed}::v]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.v
  (self : packed.program.Packed) (reveal : Std.Usize) (i : Std.Usize) :
  Result field.Fp
  := do
  program.Program.added_at self.wide reveal i

/-- [moulin_majority_full::packed::program::{impl moulin_majority_full::packed::claims::Reveals for moulin_majority_full::packed::program::Packed}::pair]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.pair
  (self : packed.program.Packed) (reveal : Std.Usize) (p : Std.Usize)
  (side : Std.Usize) (i : Std.Usize) :
  Result field.Fp
  := do
  let a ← program.Program.product self.wide reveal i p
  Array.index_usize a side

/-- [moulin_majority_full::packed::program::{impl moulin_majority_full::packed::claims::Reveals for moulin_majority_full::packed::program::Packed}::pairs]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.pairs
  (self : packed.program.Packed) (reveal : Std.Usize) : Result Std.Usize := do
  program.Program.per self.wide reveal

/-- [moulin_majority_full::packed::program::{impl moulin_majority_full::packed::claims::Reveals for moulin_majority_full::packed::program::Packed}::values]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.values
  (self : packed.program.Packed) (reveal : Std.Usize) : Result Std.Usize := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      packed.reveal.Reveal) self.reveals reveal
  packed.reveal.Reveal.len r

/-- [moulin_majority_full::packed::program::{impl moulin_majority_full::packed::claims::Reveals for moulin_majority_full::packed::program::Packed}::kind]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.kind
  (self : packed.program.Packed) (reveal : Std.Usize) :
  Result packed.reveal.Kind
  := do
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      packed.reveal.Reveal) self.reveals reveal
  ok r.kind

/-- [moulin_majority_full::packed::program::{impl moulin_majority_full::packed::claims::Reveals for moulin_majority_full::packed::program::Packed}::reveals]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.reveals
  (self : packed.program.Packed) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.reveals)

/-- Trait implementation: [moulin_majority_full::packed::program::{impl moulin_majority_full::packed::claims::Reveals for moulin_majority_full::packed::program::Packed}]
    Source: 'moulin/majority-full/src/packed/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals :
  packed.claims.Reveals packed.program.Packed := {
  reveals :=
    packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.reveals
  kind :=
    packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.kind
  values :=
    packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.values
  pairs :=
    packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.pairs
  pair :=
    packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.pair
  v := packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.v
  out :=
    packed.program.Packed.Insts.Moulin_majority_fullPackedClaimsReveals.out
}

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::take_summed]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.take_summed
  (self : packed.program.Packed) :
  Result (program.Program × packed.program.Packed)
  := do
  let w ← program.Wires.dealt { start := 0#usize, «end» := self.layout.kept }
  let s ← program.Program.points_at self.summed w
  let a := Array.repeat 2#usize 0#usize
  let p ← program.Program.public 0#usize a 0#usize
  let (p1, p2) := core.mem.replace self.summed p
  ok (p1, { self with summed := p2, kept := s })

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::close]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.close
  (self : packed.program.Packed) : Result packed.program.Packed := do
  let i := alloc.vec.Vec.len self.named
  massert (self.next = i)
  let b ← alloc.vec.Vec.is_empty Global self.in_transit
  massert b
  let groups ← core.num.Usize.div_ceil self.layout.attempts self.layout.k
  let i1 ← 242#usize * groups
  massert (self.ties = i1)
  let i2 ← packed.program.Layout.first_zero self.layout
  let i3 ← self.layout.covers - i2
  massert (self.zeros = i3)
  let i4 ← packed.program.Layout.mixing_values self.layout
  let i5 ←
    (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
      8#usize
      7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar) + i4
  let (_, p) ← program.Program.take self.wide program.Dealt.Plain i5
  let i6 ← packed.program.Layout.tied_values self.layout
  let i7 ←
    (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE
      8#usize
      7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar) + i6
  let (_, p1) ← program.Program.take self.summed program.Dealt.Kept i7
  let _ ← program.Program.closed p
  let _ ← program.Program.closed p1
  ok { self with wide := p, summed := p1, closed := true }

/-- [moulin_majority_full::packed::program::{moulin_majority_full::packed::program::Packed}::take_check]:
    Source: 'moulin/majority-full/src/packed/program.rs' -/
def _root_.moulin_majority_full.packed.program.Packed.take_check
  (self : packed.program.Packed) (a : Array Std.Usize 2#usize) :
  Result (((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret
    (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq))) ×
    packed.program.Packed)
  := do
  let k1 ← Array.index_usize a 0#usize
  let k2 ← Array.index_usize a 1#usize
  let i ← 16#usize * k1
  let i1 ← 32#usize + i
  let i2 ← 16#usize * k2
  let i3 ← i1 + i2
  let (own, p) ← program.Program.take self.summed program.Dealt.Kept i3
  let (wide, p1) ← program.Program.take self.wide program.Dealt.Plain 16#usize
  let v ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) self.kept_q
  let q := alloc.vec.Vec.len v
  let v1 ←
    if q < 16#usize
    then ok (alloc.vec.Vec.new field.Fq)
    else
      do
      let v2 ←
        secret.Secret.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          field.Fq.Insts.ZeroizeDefaultIsZeroes) self.kept_q
      let i4 ← q - 16#usize
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          field.Fq) v2 { start := i4 }
      alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s
  let rq ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      field.Fq.Insts.ZeroizeDefaultIsZeroes) v1
  let s ← program.Program.points_at p own
  let s1 ← program.Program.points_at p1 wide
  ok ((s, s1, rq), { self with wide := p1, summed := p })

end moulin_majority_full
