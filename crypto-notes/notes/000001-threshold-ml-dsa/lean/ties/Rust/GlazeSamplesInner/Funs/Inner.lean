-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesInner.Types
import Rust.GlazeSamplesInner.Funs.InnerPrimes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::inner::GROUP]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.inner.GROUP : Std.Usize := 13#usize

/-- [glaze_lasting_samples::inner::WIPE]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.inner.WIPE : Result Std.Usize := 1#usize <<< 16#i32

/-- [glaze_lasting_samples::inner::{impl core::clone::Clone for glaze_lasting_samples::inner::Use}::clone]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Use.Insts.CoreCloneClone.clone
  (self : inner.Use) : Result inner.Use := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::inner::{impl core::clone::Clone for glaze_lasting_samples::inner::Use}]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.Use.Insts.CoreCloneClone : core.clone.Clone inner.Use := {
  clone := inner.Use.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::inner::{impl core::marker::Copy for glaze_lasting_samples::inner::Use}]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.Use.Insts.CoreMarkerCopy : core.marker.Copy inner.Use := {
  cloneInst := inner.Use.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting_samples::inner::{impl core::marker::StructuralPartialEq for glaze_lasting_samples::inner::Use}]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.Use.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq inner.Use := {
}

/-- [glaze_lasting_samples::inner::{impl core::cmp::PartialEq<glaze_lasting_samples::inner::Use> for glaze_lasting_samples::inner::Use}::eq]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Use.Insts.CoreCmpPartialEqUse.eq
  (self : inner.Use) (other : inner.Use) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | inner.Use.Setup => ok true
    | inner.Use.Upload => ok true
    | inner.Use.Block __self_0 =>
      match other with
      | inner.Use.Setup => ok true
      | inner.Use.Upload => ok true
      | inner.Use.Block __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
  else ok false

/-- Trait implementation: [glaze_lasting_samples::inner::{impl core::cmp::PartialEq<glaze_lasting_samples::inner::Use> for glaze_lasting_samples::inner::Use}]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.Use.Insts.CoreCmpPartialEqUse : core.cmp.PartialEq inner.Use
  inner.Use := {
  eq := inner.Use.Insts.CoreCmpPartialEqUse.eq
}

/-- [glaze_lasting_samples::inner::{impl core::cmp::Eq for glaze_lasting_samples::inner::Use}::assert_fields_are_eq]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Use.Insts.CoreCmpEq.assert_fields_are_eq
  (self : inner.Use) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting_samples::inner::{impl core::cmp::Eq for glaze_lasting_samples::inner::Use}]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.Use.Insts.CoreCmpEq : core.cmp.Eq inner.Use := {
  partialEqInst := inner.Use.Insts.CoreCmpPartialEqUse
  assert_fields_are_eq := inner.Use.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting_samples::inner::{impl core::clone::Clone for glaze_lasting_samples::inner::Label}::clone]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Label.Insts.CoreCloneClone.clone
  (self : inner.Label) : Result inner.Label := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.setup
  let i ← lift (core.clone.impls.CloneUsize.clone self.prover)
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.run
  let u ← inner.Use.Insts.CoreCloneClone.clone self.using
  ok { setup := a, prover := i, run := a1, «using» := u }

/-- Trait implementation: [glaze_lasting_samples::inner::{impl core::clone::Clone for glaze_lasting_samples::inner::Label}]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.Label.Insts.CoreCloneClone : core.clone.Clone inner.Label := {
  clone := inner.Label.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting_samples::inner::batch]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.batch_loop.body
  (len : Std.Usize) (first : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← step * c
    let i1 ← first + i
    let i2 ← params.DEGREE * i1
    if i2 < len
    then
      let i3 ← step * c
      let i4 ← first + i3
      let i5 ← params.DEGREE * i4
      let a ← Array.update out c i5
      ok (cont (iter1, a))
    else ok (cont (iter1, out))

/-- [glaze_lasting_samples::inner::batch]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.batch_loop
  (iter : core.ops.range.Range Std.Usize) (len : Std.Usize) (first : Std.Usize)
  (step : Std.Usize) (out : Array Std.Usize 4#usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => inner.batch_loop.body len first step iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::batch]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.batch
  (len : Std.Usize) (first : Std.Usize) (step : Std.Usize) :
  Result (Array Std.Usize 4#usize)
  := do
  let i ← params.DEGREE * first
  let out := Array.repeat 4#usize i
  inner.batch_loop { start := 1#usize, «end» := inner.BATCH } len first step
    out

/-- [glaze_lasting_samples::inner::{impl core::clone::Clone for glaze_lasting_samples::inner::Part}::clone]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Part.Insts.CoreCloneClone.clone
  (self : inner.Part) : Result inner.Part := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::inner::{impl core::clone::Clone for glaze_lasting_samples::inner::Part}]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.Part.Insts.CoreCloneClone : core.clone.Clone inner.Part := {
  clone := inner.Part.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::inner::{impl core::marker::Copy for glaze_lasting_samples::inner::Part}]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.Part.Insts.CoreMarkerCopy : core.marker.Copy inner.Part := {
  cloneInst := inner.Part.Insts.CoreCloneClone
}

/-- [glaze_lasting_samples::inner::find]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.find_loop.body
  (numbers : Slice Std.Usize) (number : Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len numbers
  if «at» < i
  then
    let i1 ← Slice.index_usize numbers «at»
    if i1 != number
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [glaze_lasting_samples::inner::find]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.find_loop
  (numbers : Slice Std.Usize) (number : Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => inner.find_loop.body numbers number at1)
    «at»

/-- [glaze_lasting_samples::inner::find]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.find
  (numbers : Slice Std.Usize) (number : Std.Usize) : Result Std.Usize := do
  inner.find_loop numbers number 0#usize

/-- [glaze_lasting_samples::inner::numbers]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.numbers_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some number =>
    let s := alloc.vec.Vec.deref out
    let i ← inner.find s number
    let i1 := alloc.vec.Vec.len out
    if i = i1
    then let out1 ← alloc.vec.Vec.push out number
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting_samples::inner::numbers]: loop 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.numbers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => inner.numbers_loop0_loop0.body iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::numbers]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.numbers_loop0.body
  (parts : Slice inner.Part) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let p1 ← Slice.index_usize parts p
    let i ← p1.first / params.DEGREE
    let p2 ← Slice.index_usize parts p
    let p3 ← Slice.index_usize parts p
    let i1 ← p2.first + p3.count
    let i2 ← core.num.Usize.div_ceil i1 params.DEGREE
    let out1 ← inner.numbers_loop0_loop0 { start := i, «end» := i2 } out
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::inner::numbers]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.numbers_loop0
  (iter : core.ops.range.Range Std.Usize) (parts : Slice inner.Part)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => inner.numbers_loop0.body parts iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::numbers]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.numbers
  (parts : Slice inner.Part) : Result (alloc.vec.Vec Std.Usize) := do
  let i := Slice.len parts
  inner.numbers_loop0 { start := 0#usize, «end» := i } parts (alloc.vec.Vec.new
    Std.Usize)

/-- [glaze_lasting_samples::inner::spread]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.spread_loop0_loop0.body
  (rank : Std.Usize) (four : Slice inner.primes.Batch) (group : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (hat : Slice (Array Std.U64 4#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    4#usize))) (Slice (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some x =>
    let i ← inner.BATCH * group
    let i1 ← x % inner.BATCH
    let i2 ← i + i1
    if i2 < rank
    then
      let i3 ← x / inner.BATCH
      let i4 ← x % inner.BATCH
      let b ← Slice.index_usize four i3
      let a ← Array.index_usize b i4
      let a1 ← inner.primes.paired a
      let i5 ← x / inner.BATCH
      let i6 ← rank * i5
      let i7 ← inner.BATCH * group
      let i8 ← i6 + i7
      let i9 ← x % inner.BATCH
      let i10 ← i8 + i9
      let s ← Slice.update hat i10 a1
      ok (cont (iter1, s))
    else ok (cont (iter1, hat))

/-- [glaze_lasting_samples::inner::spread]: loop 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.spread_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (rank : Std.Usize)
  (four : Slice inner.primes.Batch) (hat : Slice (Array Std.U64 4#usize))
  (group : Std.Usize) :
  Result (Slice (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, hat1) => inner.spread_loop0_loop0.body rank four group iter1
      hat1)
    (iter, hat)

/-- [glaze_lasting_samples::inner::spread]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.spread_loop0.body
  (va : Slice moulin_mpc.ring.int192.I192) (rank : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (four : Slice inner.primes.Batch)
  (hat : Slice (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch) × (Slice (Array Std.U64 4#usize))) ((Slice
    inner.primes.Batch) × (Slice (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, hat))
  | some group =>
    let i := Slice.len va
    let i1 ← inner.BATCH * group
    let a ← inner.batch i i1 1#usize
    let four1 ← inner.primes.public va a four
    let i2 ← params.DEGREE * inner.BATCH
    let hat1 ←
      inner.spread_loop0_loop0 { start := 0#usize, «end» := i2 } rank four1 hat
        group
    ok (cont (iter1, four1, hat1))

/-- [glaze_lasting_samples::inner::spread]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.spread_loop0
  (iter : core.ops.range.Range Std.Usize)
  (va : Slice moulin_mpc.ring.int192.I192) (rank : Std.Usize)
  (four : Slice inner.primes.Batch) (hat : Slice (Array Std.U64 4#usize)) :
  Result ((Slice inner.primes.Batch) × (Slice (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, four1, hat1) => inner.spread_loop0.body va rank iter1 four1
      hat1)
    (iter, four, hat)

/-- [glaze_lasting_samples::inner::spread]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.spread
  (va : Slice moulin_mpc.ring.int192.I192) (rank : Std.Usize)
  (four : Slice inner.primes.Batch) (hat : Slice (Array Std.U64 4#usize)) :
  Result ((Slice inner.primes.Batch) × (Slice (Array Std.U64 4#usize)))
  := do
  let i ← core.num.Usize.div_ceil rank inner.BATCH
  inner.spread_loop0 { start := 0#usize, «end» := i } va rank four hat

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Vectors}::over]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.Vectors.over_loop.body
  (label : inner.Label) (rank : Std.Usize) (numbers : alloc.vec.Vec Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (hat : alloc.vec.Vec (Array Std.U64 4#usize))
  (four : alloc.vec.Vec inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize)) × (alloc.vec.Vec inner.primes.Batch)) (alloc.vec.Vec
    (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some «at» =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        numbers «at»
    let va ← inner.Label.vector label i rank
    let s := alloc.vec.Vec.deref va
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut four)
    let i1 ← size * «at»
    let i2 ← «at» + 1#usize
    let i3 ← size * i2
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U64 4#usize)) hat { start := i1, «end» := i3 }
    let (s3, s4) ← inner.spread s rank s1 s2
    let hat1 := index_mut_back s4
    let four1 := deref_mut_back s3
    ok (cont (iter1, hat1, four1))

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Vectors}::over]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.Vectors.over_loop
  (iter : core.ops.range.Range Std.Usize) (label : inner.Label)
  (rank : Std.Usize) (numbers : alloc.vec.Vec Std.Usize) (size : Std.Usize)
  (hat : alloc.vec.Vec (Array Std.U64 4#usize))
  (four : alloc.vec.Vec inner.primes.Batch) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, hat1, four1) => inner.Vectors.over_loop.body label rank
      numbers size iter1 hat1 four1)
    (iter, hat, four)

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Vectors}::over]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Vectors.over
  (label : inner.Label) (rank : Std.Usize) (parts : Slice inner.Part) :
  Result inner.Vectors
  := do
  let numbers ← inner.numbers parts
  let size ← params.DEGREE * rank
  let a := Array.repeat 4#usize 0#u64
  let i := alloc.vec.Vec.len numbers
  let i1 ← i * size
  let hat ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU64) a
      i1
  let b ← inner.primes.Batch.Insts.CoreDefaultDefault.default
  let four ←
    alloc.vec.from_elem inner.primes.Batch.Insts.CoreCloneClone b params.DEGREE
  let i2 := alloc.vec.Vec.len numbers
  let hat1 ←
    inner.Vectors.over_loop { start := 0#usize, «end» := i2 } label rank
      numbers size hat four
  let p ← Slice.index_usize parts 0#usize
  ok { rank, all := p, numbers, hat := hat1 }

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Vectors}::new]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Vectors.new
  (label : inner.Label) (rank : Std.Usize) (first : Std.Usize)
  (count : Std.Usize) :
  Result inner.Vectors
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 1#usize [ ({ first, count } : inner.Part) ]))
  inner.Vectors.over label rank s

/-- [glaze_lasting_samples::inner::{glaze_lasting_samples::inner::Vectors}::all]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.Vectors.impl.all (self : inner.Vectors) : Result inner.Part := do
  ok self.all

/-- [glaze_lasting_samples::inner::pieces]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.pieces_loop0_loop0.body
  (numbers : Slice Std.Usize) («end» : Std.Usize)
  (out : alloc.vec.Vec inner.Piece) (read : alloc.vec.Vec Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec inner.Piece) × (alloc.vec.Vec Std.Usize)
    × Std.Usize) ((alloc.vec.Vec inner.Piece) × (alloc.vec.Vec Std.Usize)))
  := do
  if «at» < «end»
  then
    let i ← «at» / params.DEGREE
    let held ← inner.find numbers i
    let i1 ← «end» - «at»
    let i2 ← «at» % params.DEGREE
    let left ← i1 + i2
    let b ← alloc.vec.Vec.is_empty Global read
    let read1 ←
      if b
      then alloc.vec.Vec.push read held
      else
        do
        let i3 := alloc.vec.Vec.len read
        let i4 ← i3 - 1#usize
        let i5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            read i4
        if i5 != held
        then alloc.vec.Vec.push read held
        else ok read
    let «to» ← if left < params.DEGREE
               then ok left
               else ok params.DEGREE
    let i3 := alloc.vec.Vec.len read1
    let i4 ← i3 - 1#usize
    let i5 ← «at» % params.DEGREE
    let out1 ←
      alloc.vec.Vec.push out ({ vector := i4, «from» := i5, «to» } :
        inner.Piece)
    let i6 ← «at» % params.DEGREE
    let i7 ← «to» - i6
    let at1 ← «at» + i7
    ok (cont (out1, read1, at1))
  else ok (done (out, read))

/-- [glaze_lasting_samples::inner::pieces]: loop 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.pieces_loop0_loop0
  (numbers : Slice Std.Usize) (out : alloc.vec.Vec inner.Piece)
  (read : alloc.vec.Vec Std.Usize) («at» : Std.Usize) («end» : Std.Usize) :
  Result ((alloc.vec.Vec inner.Piece) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (out1, read1, at1) => inner.pieces_loop0_loop0.body numbers «end» out1
      read1 at1)
    (out, read, «at»)

/-- [glaze_lasting_samples::inner::pieces]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.pieces_loop0.body
  (numbers : Slice Std.Usize) (parts : Slice inner.Part)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec inner.Piece)
  (read : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    inner.Piece) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec inner.Piece) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, read))
  | some p =>
    let p1 ← Slice.index_usize parts p
    let p2 ← Slice.index_usize parts p
    let p3 ← Slice.index_usize parts p
    let «end» ← p2.first + p3.count
    let (out1, read1) ←
      inner.pieces_loop0_loop0 numbers out read p1.first «end»
    ok (cont (iter1, out1, read1))

/-- [glaze_lasting_samples::inner::pieces]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.pieces_loop0
  (iter : core.ops.range.Range Std.Usize) (numbers : Slice Std.Usize)
  (parts : Slice inner.Part) (out : alloc.vec.Vec inner.Piece)
  (read : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec inner.Piece) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, out1, read1) => inner.pieces_loop0.body numbers parts iter1
      out1 read1)
    (iter, out, read)

/-- [glaze_lasting_samples::inner::pieces]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.pieces
  (numbers : Slice Std.Usize) (parts : Slice inner.Part) :
  Result ((alloc.vec.Vec inner.Piece) × (alloc.vec.Vec Std.Usize))
  := do
  let i := Slice.len parts
  inner.pieces_loop0 { start := 0#usize, «end» := i } numbers parts
    (alloc.vec.Vec.new inner.Piece) (alloc.vec.Vec.new Std.Usize)

/-- [glaze_lasting_samples::inner::products]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.products_loop0_loop0.body
  (v : inner.Vectors) (read : Slice Std.Usize) («from» : Std.Usize)
  (size : Std.Usize) (i : Std.Usize) (values : Slice inner.primes.Pairs)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice inner.primes.Totals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Totals)) (inner.Vectors × (Slice inner.primes.Totals)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, sums))
  | some e =>
    let i1 ← Slice.index_usize read e
    let i2 ← params.DEGREE * i1
    let i3 ← i2 + i
    let i4 ← v.rank * i3
    let «at» ← i4 + «from»
    let i5 ← params.DEGREE * e
    let i6 ← i5 + i
    let (t, index_mut_back) ← Slice.index_mut_usize sums i6
    let i7 ← «at» + size
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U64 4#usize)) v.hat { start := «at», «end» := i7 }
    let t1 ← inner.primes.Totals.add t values s
    let s1 := index_mut_back t1
    ok (cont (iter1, s1))

/-- [glaze_lasting_samples::inner::products]: loop 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.products_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : inner.Vectors)
  (read : Slice Std.Usize) («from» : Std.Usize) (size : Std.Usize)
  (sums : Slice inner.primes.Totals) (i : Std.Usize)
  (values : Slice inner.primes.Pairs) :
  Result (inner.Vectors × (Slice inner.primes.Totals))
  := do
  loop
    (fun (iter1, sums1) => inner.products_loop0_loop0.body v read «from» size i
      values iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_samples::inner::products]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.products_loop0.body
  (read : Slice Std.Usize) («from» : Std.Usize) (size : Std.Usize)
  (hat : Slice inner.primes.Pairs) (iter : core.ops.range.Range Std.Usize)
  (v : inner.Vectors) (sums : Slice inner.primes.Totals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × inner.Vectors ×
    (Slice inner.primes.Totals)) (Slice inner.primes.Totals))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← inner.GROUP * i
    let i2 ← inner.GROUP * i
    let i3 ← i2 + size
    let values ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        inner.primes.Pairs) hat { start := i1, «end» := i3 }
    let i4 := Slice.len read
    let (v1, sums1) ←
      inner.products_loop0_loop0 { start := 0#usize, «end» := i4 } v read
        «from» size sums i values
    ok (cont (iter1, v1, sums1))

/-- [glaze_lasting_samples::inner::products]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.products_loop0
  (iter : core.ops.range.Range Std.Usize) (v : inner.Vectors)
  (read : Slice Std.Usize) («from» : Std.Usize) (size : Std.Usize)
  (hat : Slice inner.primes.Pairs) (sums : Slice inner.primes.Totals) :
  Result (Slice inner.primes.Totals)
  := do
  loop
    (fun (iter1, v1, sums1) => inner.products_loop0.body read «from» size hat
      iter1 v1 sums1)
    (iter, v, sums)

/-- [glaze_lasting_samples::inner::products]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.inner.products
  (v : inner.Vectors) (read : Slice Std.Usize) («from» : Std.Usize)
  (size : Std.Usize) (hat : Slice inner.primes.Pairs)
  (sums : Slice inner.primes.Totals) :
  Result (Slice inner.primes.Totals)
  := do
  inner.products_loop0 { start := 0#usize, «end» := params.DEGREE } v read
    «from» size hat sums

/-- [glaze_lasting_samples::inner::summed]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.summed_loop0_loop0.body
  (v : inner.Vectors) (x : Slice Std.I32) (first : Std.Usize)
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (four : Slice inner.primes.Batch) (hat : Slice inner.primes.Pairs) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch) × (Slice inner.primes.Pairs)) ((Slice
    inner.primes.Batch) × (Slice inner.primes.Pairs)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, hat))
  | some u =>
    let i := Slice.len x
    let i1 ← v.rank * first
    let i2 ← i1 + «from»
    let i3 ← i2 + u
    let a ← inner.batch i i3 v.rank
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice inner.primes.Pairs) hat
        { start := u }
    let (four1, s1) ← inner.primes.short x a four s inner.GROUP
    let hat1 := index_mut_back s1
    ok (cont (iter1, four1, hat1))

/-- [glaze_lasting_samples::inner::summed]: loop 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.summed_loop0_loop0
  (v : inner.Vectors) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.I32) (first : Std.Usize) (four : Slice inner.primes.Batch)
  (hat : Slice inner.primes.Pairs) («from» : Std.Usize) :
  Result ((Slice inner.primes.Batch) × (Slice inner.primes.Pairs))
  := do
  loop
    (fun (iter1, four1, hat1) => inner.summed_loop0_loop0.body v x first «from»
      iter1 four1 hat1)
    (iter, four, hat)

/-- [glaze_lasting_samples::inner::summed]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.summed_loop0.body
  (v : inner.Vectors) (rank : Std.Usize) (p : inner.Part)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec (Array Std.U64 4#usize))
  (read : Slice Std.Usize) (x : Slice Std.I32) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (four : Slice inner.primes.Batch)
  (hat : Slice inner.primes.Pairs) (sums : Slice inner.primes.Totals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Batch) × (Slice inner.primes.Pairs) × (Slice
    inner.primes.Totals)) ((Slice inner.primes.Batch) × (Slice
    inner.primes.Pairs) × (Slice inner.primes.Totals)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, hat, sums))
  | some group =>
    let «from» ← inner.GROUP * group
    let i ← v.rank - «from»
    let size ← if i < inner.GROUP
               then v.rank - «from»
               else ok inner.GROUP
    let (four1, hat1) ←
      inner.summed_loop0_loop0 v { start := 0#usize, «end» := size } x first
        four hat «from»
    let sums1 ←
      inner.products { rank, all := p, numbers := v1, hat := v2 } read «from»
        size hat1 sums
    ok (cont (iter1, four1, hat1, sums1))

/-- [glaze_lasting_samples::inner::summed]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.summed_loop0
  (v : inner.Vectors) (iter : core.ops.range.Range Std.Usize)
  (rank : Std.Usize) (p : inner.Part) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (Array Std.U64 4#usize)) (read : Slice Std.Usize)
  (x : Slice Std.I32) (first : Std.Usize) (four : Slice inner.primes.Batch)
  (hat : Slice inner.primes.Pairs) (sums : Slice inner.primes.Totals) :
  Result ((Slice inner.primes.Batch) × (Slice inner.primes.Pairs) × (Slice
    inner.primes.Totals))
  := do
  loop
    (fun (iter1, four1, hat1, sums1) => inner.summed_loop0.body v rank p v1 v2
      read x first iter1 four1 hat1 sums1)
    (iter, four, hat, sums)

/-- [glaze_lasting_samples::inner::summed]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.summed
  (v : inner.Vectors) (read : Slice Std.Usize) (x : Slice Std.I32)
  (first : Std.Usize) (four : Slice inner.primes.Batch)
  (hat : Slice inner.primes.Pairs) (sums : Slice inner.primes.Totals) :
  Result ((Slice inner.primes.Batch) × (Slice inner.primes.Pairs) × (Slice
    inner.primes.Totals))
  := do
  let i ← core.num.Usize.div_ceil v.rank inner.GROUP
  inner.summed_loop0 v { start := 0#usize, «end» := i } v.rank v.all 
    v.numbers v.hat read x first four hat sums

/-- [glaze_lasting_samples::inner::back]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.back_loop.body
  (iter : core.ops.range.Range Std.Usize) (sums : Slice inner.primes.Totals)
  (four : Slice inner.primes.Batch) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Totals) × (Slice inner.primes.Batch)) ((Slice
    inner.primes.Totals) × (Slice inner.primes.Batch)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, four))
  | some i =>
    let (t, index_mut_back) ← Slice.index_mut_usize sums i
    let (b, t1) ← inner.primes.Totals.take t
    let s ← Slice.update four i b
    let s1 := index_mut_back t1
    ok (cont (iter1, s1, s))

/-- [glaze_lasting_samples::inner::back]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.back_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice inner.primes.Totals)
  (four : Slice inner.primes.Batch) :
  Result ((Slice inner.primes.Totals) × (Slice inner.primes.Batch))
  := do
  loop
    (fun (iter1, sums1, four1) => inner.back_loop.body iter1 sums1 four1)
    (iter, sums, four)

/-- [glaze_lasting_samples::inner::back]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.back
  (sums : Slice inner.primes.Totals) (four : Slice inner.primes.Batch) :
  Result ((Slice inner.primes.Totals) × (Slice inner.primes.Batch))
  := do
  let (sums1, four1) ←
    inner.back_loop { start := 0#usize, «end» := params.DEGREE } sums four
  let four2 ← inner.primes.backward four1
  ok (sums1, four2)

/-- [glaze_lasting_samples::inner::joined]: loop body 2:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.joined_loop0_loop0_loop0.body
  (places : Std.Usize) (four : Slice inner.primes.Batch) («at» : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice moulin_mpc.ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_mpc.ring.int192.I192)) (Slice moulin_mpc.ring.int192.I192))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let b ← Slice.index_usize four i
    let a ← Array.index_usize b c
    let i1 ← inner.primes.joined a
    let i2 ← places * c
    let i3 ← «at» + i2
    let s ← Slice.update out i3 i1
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::inner::joined]: loop 2:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.joined_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (places : Std.Usize)
  (four : Slice inner.primes.Batch) (out : Slice moulin_mpc.ring.int192.I192)
  («at» : Std.Usize) (i : Std.Usize) :
  Result (Slice moulin_mpc.ring.int192.I192)
  := do
  loop
    (fun (iter1, out1) => inner.joined_loop0_loop0_loop0.body places four «at»
      i iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::inner::joined]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.joined_loop0_loop0.body
  (count : Std.Usize) (places : Std.Usize) (four : Slice inner.primes.Batch)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice moulin_mpc.ring.int192.I192) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_mpc.ring.int192.I192) × Std.Usize) ((Slice
    moulin_mpc.ring.int192.I192) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some i =>
    let out1 ←
      inner.joined_loop0_loop0_loop0 { start := 0#usize, «end» := count }
        places four out «at» i
    let at1 ← «at» + 1#usize
    ok (cont (iter1, out1, at1))

/-- [glaze_lasting_samples::inner::joined]: loop 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.joined_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (places : Std.Usize) (four : Slice inner.primes.Batch)
  (out : Slice moulin_mpc.ring.int192.I192) («at» : Std.Usize) :
  Result ((Slice moulin_mpc.ring.int192.I192) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => inner.joined_loop0_loop0.body count places four
      iter1 out1 at1)
    (iter, out, «at»)

/-- [glaze_lasting_samples::inner::joined]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.joined_loop0.body
  (pieces : Slice inner.Piece) (count : Std.Usize) (places : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice inner.primes.Totals)
  (four : Slice inner.primes.Batch) (out : Slice moulin_mpc.ring.int192.I192)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    inner.primes.Totals) × (Slice inner.primes.Batch) × (Slice
    moulin_mpc.ring.int192.I192) × Std.Usize) ((Slice inner.primes.Totals) ×
    (Slice inner.primes.Batch) × (Slice moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, four, out))
  | some p =>
    let p1 ← Slice.index_usize pieces p
    let (sums1, four1, r) ←
      if p = 0#usize
      then
        do
        let i ← params.DEGREE * p1.vector
        let i1 ← p1.vector + 1#usize
        let i2 ← params.DEGREE * i1
        let (s, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice inner.primes.Totals)
            sums { start := i, «end» := i2 }
        let (s1, four2) ← inner.back s four
        let sums2 := index_mut_back s1
        ok (sums2, four2, iter1)
      else
        do
        let i ← p - 1#usize
        let p2 ← Slice.index_usize pieces i
        let (s, s1) ←
          if p1.vector != p2.vector
          then
            do
            let i1 ← params.DEGREE * p1.vector
            let i2 ← p1.vector + 1#usize
            let i3 ← params.DEGREE * i2
            let (s2, index_mut_back) ←
              core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice
                inner.primes.Totals) sums { start := i1, «end» := i3 }
            let (s3, four2) ← inner.back s2 four
            let sums2 := index_mut_back s3
            ok (sums2, four2)
          else ok (sums, four)
        ok (s, s1, iter1)
    let p2 ← Slice.index_usize pieces p
    let p3 ← Slice.index_usize pieces p
    let (out1, at1) ←
      inner.joined_loop0_loop0 { start := p2.from, «end» := p3.to } count
        places four1 out «at»
    ok (cont (r, sums1, four1, out1, at1))

/-- [glaze_lasting_samples::inner::joined]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.joined_loop0
  (iter : core.ops.range.Range Std.Usize) (pieces : Slice inner.Piece)
  (count : Std.Usize) (places : Std.Usize) (sums : Slice inner.primes.Totals)
  (four : Slice inner.primes.Batch) (out : Slice moulin_mpc.ring.int192.I192)
  («at» : Std.Usize) :
  Result ((Slice inner.primes.Totals) × (Slice inner.primes.Batch) × (Slice
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, sums1, four1, out1, at1) => inner.joined_loop0.body pieces
      count places iter1 sums1 four1 out1 at1)
    (iter, sums, four, out, «at»)

/-- [glaze_lasting_samples::inner::joined]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.joined
  (pieces : Slice inner.Piece) (count : Std.Usize) (places : Std.Usize)
  (sums : Slice inner.primes.Totals) (four : Slice inner.primes.Batch)
  (out : Slice moulin_mpc.ring.int192.I192) :
  Result ((Slice inner.primes.Totals) × (Slice inner.primes.Batch) × (Slice
    moulin_mpc.ring.int192.I192))
  := do
  let i := Slice.len pieces
  inner.joined_loop0 { start := 0#usize, «end» := i } pieces count places sums
    four out 0#usize

/-- [glaze_lasting_samples::inner::inner]: loop body 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.inner_loop0.body
  (parts : Slice inner.Part) (iter : core.ops.range.Range Std.Usize)
  (places : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some p =>
    let p1 ← Slice.index_usize parts p
    let places1 ← places + p1.count
    ok (cont (iter1, places1))

/-- [glaze_lasting_samples::inner::inner]: loop 0:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.inner_loop0
  (iter : core.ops.range.Range Std.Usize) (parts : Slice inner.Part)
  (places : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, places1) => inner.inner_loop0.body parts iter1 places1)
    (iter, places)

/-- [glaze_lasting_samples::inner::inner]: loop body 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.inner.inner_loop1.body
  (i : Std.Usize) (p : inner.Part) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) (x : Slice Std.I32)
  (pieces : alloc.vec.Vec inner.Piece) (read : alloc.vec.Vec Std.Usize)
  (places : Std.Usize) (vectors : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec inner.primes.Batch))
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (hat : moulin_core.secret.Secret (alloc.vec.Vec inner.primes.Pairs))
  (sums : moulin_core.secret.Secret (alloc.vec.Vec inner.primes.Totals)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec inner.primes.Batch)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec inner.primes.Pairs)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec inner.primes.Totals)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some run =>
    let first ← inner.BATCH * run
    let i1 ← vectors - first
    let count ← if i1 < inner.BATCH
                then vectors - first
                else ok inner.BATCH
    let s := alloc.vec.Vec.deref read
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        inner.primes.Batch.Insts.ZeroizeDefaultIsZeroes) four
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let (v3, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        inner.primes.Pairs.Insts.ZeroizeDefaultIsZeroes) hat
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v3)
    let (v4, deref_mut_back4) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        inner.primes.Totals.Insts.ZeroizeDefaultIsZeroes) sums
    let (s3, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v4)
    let (s4, s5, s6) ←
      inner.summed { rank := i, all := p, numbers := v, hat := v1 } s x first
        s1 s2 s3
    let s7 := alloc.vec.Vec.deref pieces
    let v5 := deref_mut_back5 s6
    let sums1 := deref_mut_back4 v5
    let (v6, deref_mut_back6) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        inner.primes.Totals.Insts.ZeroizeDefaultIsZeroes) sums1
    let (s8, deref_mut_back7) ← lift (alloc.vec.Vec.deref_mut v6)
    let v7 := deref_mut_back1 s4
    let four1 := deref_mut_back v7
    let (v8, deref_mut_back8) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        inner.primes.Batch.Insts.ZeroizeDefaultIsZeroes) four1
    let (s9, deref_mut_back9) ← lift (alloc.vec.Vec.deref_mut v8)
    let (v9, deref_mut_back10) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) out
    let i2 ← places * first
    let (s10, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_mpc.ring.int192.I192) v9 { start := i2 }
    let (s11, s12, s13) ← inner.joined s7 count places s8 s9 s10
    let v10 := index_mut_back s13
    let out1 := deref_mut_back10 v10
    let v11 := deref_mut_back9 s12
    let four2 := deref_mut_back8 v11
    let v12 := deref_mut_back7 s11
    let sums2 := deref_mut_back6 v12
    let v13 := deref_mut_back3 s5
    let hat1 := deref_mut_back2 v13
    ok (cont (iter1, four2, out1, hat1, sums2))

/-- [glaze_lasting_samples::inner::inner]: loop 1:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.inner.inner_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (p : inner.Part)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec (Array Std.U64 4#usize))
  (x : Slice Std.I32) (pieces : alloc.vec.Vec inner.Piece)
  (read : alloc.vec.Vec Std.Usize) (places : Std.Usize) (vectors : Std.Usize)
  (four : moulin_core.secret.Secret (alloc.vec.Vec inner.primes.Batch))
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192))
  (hat : moulin_core.secret.Secret (alloc.vec.Vec inner.primes.Pairs))
  (sums : moulin_core.secret.Secret (alloc.vec.Vec inner.primes.Totals)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  loop
    (fun (iter1, four1, out1, hat1, sums1) => inner.inner_loop1.body i p v v1 x
      pieces read places vectors iter1 four1 out1 hat1 sums1)
    (iter, four, out, hat, sums)

/-- [glaze_lasting_samples::inner::inner]:
    Source: 'glaze/lasting-samples/src/inner.rs' -/
def _root_.glaze_lasting_samples.inner.inner
  (v : inner.Vectors) (parts : Slice inner.Part) (x : Slice Std.I32) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let s := alloc.vec.Vec.deref v.numbers
  let (pieces, read) ← inner.pieces s parts
  let i := Slice.len parts
  let places ← inner.inner_loop0 { start := 0#usize, «end» := i } parts 0#usize
  let i1 := Slice.len x
  let i2 ← params.DEGREE * v.rank
  let vectors ← i1 / i2
  let b ← inner.primes.Batch.Insts.CoreDefaultDefault.default
  let v1 ←
    alloc.vec.from_elem inner.primes.Batch.Insts.CoreCloneClone b params.DEGREE
  let four ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      inner.primes.Batch.Insts.ZeroizeDefaultIsZeroes) v1
  let i3 ← vectors * places
  let v2 ←
    alloc.vec.from_elem moulin_mpc.ring.int192.I192.Insts.CoreCloneClone
      moulin_mpc.ring.int192.I192.ZERO i3
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v2
  let p ← inner.primes.Pairs.Insts.CoreDefaultDefault.default
  let i4 ← params.DEGREE * inner.GROUP
  let v3 ← alloc.vec.from_elem inner.primes.Pairs.Insts.CoreCloneClone p i4
  let hat ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      inner.primes.Pairs.Insts.ZeroizeDefaultIsZeroes) v3
  let t ← inner.primes.Totals.Insts.CoreDefaultDefault.default
  let i5 := alloc.vec.Vec.len read
  let i6 ← params.DEGREE * i5
  let v4 ← alloc.vec.from_elem inner.primes.Totals.Insts.CoreCloneClone t i6
  let sums ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      inner.primes.Totals.Insts.ZeroizeDefaultIsZeroes) v4
  let i7 ← core.num.Usize.div_ceil vectors inner.BATCH
  inner.inner_loop1 { start := 0#usize, «end» := i7 } v.rank v.all v.numbers
    v.hat x pieces read places vectors four out hat sums

end glaze_lasting_samples
