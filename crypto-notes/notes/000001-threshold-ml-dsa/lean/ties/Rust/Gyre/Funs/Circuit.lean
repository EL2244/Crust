-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Field
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::circuit::N2]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre.circuit.N2 : Std.Usize := 1536#usize

/-- [gyre::circuit::N1]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre.circuit.N1 : Std.Usize := 1280#usize

/-- [gyre::circuit::SLOTS]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre.circuit.SLOTS : Result Std.Usize := do
  let i ← circuit.N1 + circuit.N2
  i + 14#usize

/-- [gyre::circuit::M_BITS]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre.circuit.M_BITS : Result Std.Usize := do let i ← circuit.SLOTS
                                                        23#usize * i

/-- [gyre::circuit::TRITS]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre.circuit.TRITS : Result Std.Usize := do
  let i ← circuit.N1 + circuit.N2
  2#usize * i

/-- [gyre::circuit::{impl core::clone::Clone for gyre::circuit::Form}::clone]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Form.Insts.CoreCloneClone.clone
  (self : circuit.Form) : Result circuit.Form := do
  ok self

/-- Trait implementation: [gyre::circuit::{impl core::clone::Clone for gyre::circuit::Form}]
    Source: 'gyre/src/circuit.rs' -/
@[reducible]
def _root_.gyre.circuit.Form.Insts.CoreCloneClone : core.clone.Clone circuit.Form := {
  clone := circuit.Form.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre::circuit::{impl core::marker::Copy for gyre::circuit::Form}]
    Source: 'gyre/src/circuit.rs' -/
@[reducible]
def _root_.gyre.circuit.Form.Insts.CoreMarkerCopy : core.marker.Copy circuit.Form := {
  cloneInst := circuit.Form.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre::circuit::{impl core::marker::StructuralPartialEq for gyre::circuit::Form}]
    Source: 'gyre/src/circuit.rs' -/
@[reducible]
def _root_.gyre.circuit.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq circuit.Form := {
}

/-- [gyre::circuit::{impl core::cmp::PartialEq<gyre::circuit::Form> for gyre::circuit::Form}::eq]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Form.Insts.CoreCmpPartialEqForm.eq
  (self : circuit.Form) (other : circuit.Form) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [gyre::circuit::{impl core::cmp::PartialEq<gyre::circuit::Form> for gyre::circuit::Form}]
    Source: 'gyre/src/circuit.rs' -/
@[reducible]
impl_def circuit.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq
  circuit.Form circuit.Form := {
  eq := circuit.Form.Insts.CoreCmpPartialEqForm.eq
  ne := core.cmp.PartialEq.ne.trait_default
    circuit.Form.Insts.CoreCmpPartialEqForm
}

/-- [gyre::circuit::{impl core::cmp::Eq for gyre::circuit::Form}::assert_fields_are_eq]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : circuit.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre::circuit::{impl core::cmp::Eq for gyre::circuit::Form}]
    Source: 'gyre/src/circuit.rs' -/
@[reducible]
def _root_.gyre.circuit.Form.Insts.CoreCmpEq : core.cmp.Eq circuit.Form := {
  partialEqInst := circuit.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := circuit.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre::circuit::{impl core::fmt::Debug for gyre::circuit::Form}::fmt]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Form.Insts.CoreFmtDebug.fmt
  (self : circuit.Form) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | circuit.Form.Short => core.fmt.Formatter.write_str f (Rust.toStr "Short")
  | circuit.Form.Wide => core.fmt.Formatter.write_str f (Rust.toStr "Wide")

/-- Trait implementation: [gyre::circuit::{impl core::fmt::Debug for gyre::circuit::Form}]
    Source: 'gyre/src/circuit.rs' -/
@[reducible]
def _root_.gyre.circuit.Form.Insts.CoreFmtDebug : core.fmt.Debug circuit.Form := {
  fmt := circuit.Form.Insts.CoreFmtDebug.fmt
}

/-- [gyre::circuit::{impl core::clone::Clone for gyre::circuit::Layout}::clone]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Layout.Insts.CoreCloneClone.clone
  (self : circuit.Layout) : Result circuit.Layout := do
  ok self

/-- Trait implementation: [gyre::circuit::{impl core::clone::Clone for gyre::circuit::Layout}]
    Source: 'gyre/src/circuit.rs' -/
@[reducible]
def _root_.gyre.circuit.Layout.Insts.CoreCloneClone : core.clone.Clone circuit.Layout := {
  clone := circuit.Layout.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre::circuit::{impl core::marker::Copy for gyre::circuit::Layout}]
    Source: 'gyre/src/circuit.rs' -/
@[reducible]
def _root_.gyre.circuit.Layout.Insts.CoreMarkerCopy : core.marker.Copy circuit.Layout := {
  cloneInst := circuit.Layout.Insts.CoreCloneClone
}

/-- [gyre::circuit::layout]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.layout (form : circuit.Form) : Result circuit.Layout := do
  let b ← circuit.Form.Insts.CoreCmpPartialEqForm.eq form circuit.Form.Short
  let (width, width2, trits) ←
    if b
    then
      do
      let i ← circuit.TRITS
      let i1 ← i + 3#usize
      ok (6#usize, 1#usize, i1)
    else ok (15#usize, 13#usize, 0#usize)
  let i ← width * circuit.N1
  let i1 ← circuit.M_BITS
  let m2_bits ← i1 + i
  let i2 ← width2 * circuit.N2
  let u_bits ← m2_bits + i2
  let i3 ← 4#usize * circuit.N2
  let bits ← u_bits + i3
  let trit_at ← bits + 3#usize
  let i4 ← 2#usize * trits
  let scale_at ← trit_at + i4
  let i5 ← circuit.SLOTS
  let slot_mask_at ← scale_at + i5
  let i6 ← circuit.SLOTS
  let i7 ← 3#usize * i6
  let group_at ← scale_at + i7
  let trit_mask_at ← trit_at + trits
  ok
    {
      m2_bits,
      u_bits,
      bits,
      trits,
      trit_at,
      trit_mask_at,
      scale_at,
      slot_mask_at,
      group_at
    }

/-- [gyre::circuit::attempt_values]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.attempt_values (form : circuit.Form) : Result Std.Usize := do
  let l ← circuit.layout form
  let i ← 24#usize * circuit.N2
  l.group_at + i

/-- [gyre::circuit::ATTEMPT_ROUNDS]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre.circuit.ATTEMPT_ROUNDS : Std.Usize := 10#usize

/-- [gyre::circuit::KEY_BITS]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre.circuit.KEY_BITS : Result Std.Usize := 256#usize + 8#usize

/-- [gyre::circuit::KEY_TRITS]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre.circuit.KEY_TRITS : Result Std.Usize := do
  let i ← circuit.TRITS
  i + 8#usize

/-- [gyre::circuit::KEY_VALUES]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible]
def _root_.gyre.circuit.KEY_VALUES : Result Std.Usize := do
  let i ← circuit.KEY_TRITS
  let i1 ← 2#usize * i
  let i2 ← circuit.KEY_BITS
  i2 + i1

/-- [gyre::circuit::KEY_ROUNDS]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre.circuit.KEY_ROUNDS : Std.Usize := 2#usize

/-- [gyre::circuit::CENTRE]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre.circuit.CENTRE : Std.U32 := 523776#u32

/-- [gyre::circuit::SHIFT]
    Source: 'gyre/src/circuit.rs' -/
@[global_simps, irreducible] def _root_.gyre.circuit.SHIFT : Std.U32 := 261880#u32

/-- [gyre::circuit::{gyre::circuit::Round}::with_room]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Round.with_room (n : Std.Usize) : Result circuit.Round := do
  let s ← field.Shares.with_room n
  let s1 ← field.Shares.with_room n
  let s2 ← field.Shares.with_room n
  let s3 ← field.Shares.zeros 0#usize
  ok { x := s, y := s1, l := s2, plain := s3 }

/-- [gyre::circuit::{gyre::circuit::Round}::push]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Round.push
  (self : circuit.Round) (x : Std.U32) (y : Std.U32) (l : Std.U32) :
  Result circuit.Round
  := do
  let v := self.x
  let v1 ← alloc.vec.Vec.push v x
  let v2 := self.y
  let v3 ← alloc.vec.Vec.push v2 y
  let v4 := self.l
  let v5 ← alloc.vec.Vec.push v4 l
  ok { self with x := v1, y := v3, l := v5 }

/-- [gyre::circuit::{gyre::circuit::Round}::opens]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Round.opens (self : circuit.Round) : Result Std.Usize := do
  let v := self.x
  let i := alloc.vec.Vec.len v
  let v1 := self.plain
  let i1 := alloc.vec.Vec.len v1
  i + i1

/-- [gyre::circuit::number]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.number_loop.body
  (bits : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize bits i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i3 <<< i
    let sum1 ← sum + i4
    ok (cont (iter1, sum1))

/-- [gyre::circuit::number]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.number_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U32)
  («at» : Std.Usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => circuit.number_loop.body bits «at» iter1 sum1)
    (iter, sum)

/-- [gyre::circuit::number]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.number
  (bits : Slice Std.U32) («at» : Std.Usize) (len : Std.Usize) :
  Result Std.U32
  := do
  let sum ←
    circuit.number_loop { start := 0#usize, «end» := len } bits «at» 0#u64
  mldsa.ring.reduce sum

/-- [gyre::circuit::ones]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.ones_loop.body
  (bits : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize bits i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let sum1 ← sum + i3
    ok (cont (iter1, sum1))

/-- [gyre::circuit::ones]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.ones_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U32)
  («at» : Std.Usize) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => circuit.ones_loop.body bits «at» iter1 sum1)
    (iter, sum)

/-- [gyre::circuit::ones]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.ones
  (bits : Slice Std.U32) («at» : Std.Usize) (len : Std.Usize) :
  Result Std.U32
  := do
  let sum ←
    circuit.ones_loop { start := 0#usize, «end» := len } bits «at» 0#u64
  mldsa.ring.reduce sum

/-- [gyre::circuit::products]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.products_loop.body
  (opened : Slice Std.U32) («from» : Std.Usize) (tape : Slice Std.U32)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «from» + i
    let i2 ← Slice.index_usize opened i1
    let i3 ← «at» + i
    let i4 ← Slice.index_usize tape i3
    let i5 ← mldsa.ring.add i2 i4
    let v ← alloc.vec.Vec.push out i5
    ok (cont (iter1, v))

/-- [gyre::circuit::products]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.products_loop
  (iter : core.ops.range.Range Std.Usize) (opened : Slice Std.U32)
  («from» : Std.Usize) (tape : Slice Std.U32) («at» : Std.Usize)
  (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1) => circuit.products_loop.body opened «from» tape «at»
      iter1 out1)
    (iter, out)

/-- [gyre::circuit::products]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.products
  (opened : Slice Std.U32) («from» : Std.Usize) (tape : Slice Std.U32)
  («at» : Std.Usize) (n : Std.Usize) :
  Result field.Shares
  := do
  let out ← field.Shares.with_room n
  circuit.products_loop { start := 0#usize, «end» := n } opened «from» tape
    «at» out

/-- [gyre::circuit::squares]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.squares_loop0.body
  (tape : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (round : circuit.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Round)
    circuit.Round)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done round)
  | some i =>
    let i1 ← Slice.index_usize tape i
    let i2 ← Slice.index_usize tape i
    let round1 ← circuit.Round.push round i1 i2 0#u32
    ok (cont (iter1, round1))

/-- [gyre::circuit::squares]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.squares_loop0
  (iter : core.ops.range.Range Std.Usize) (tape : Slice Std.U32)
  (round : circuit.Round) :
  Result circuit.Round
  := do
  loop
    (fun (iter1, round1) => circuit.squares_loop0.body tape iter1 round1)
    (iter, round)

/-- [gyre::circuit::squares]: loop body 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.squares_loop1.body
  (tape : Slice Std.U32) (bits : Std.Usize) (trits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (round : circuit.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Round)
    circuit.Round)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done round)
  | some i =>
    let i1 ← bits + i
    let i2 ← Slice.index_usize tape i1
    let i3 ← bits + i
    let i4 ← Slice.index_usize tape i3
    let i5 ← bits + trits
    let i6 ← i5 + i
    let i7 ← Slice.index_usize tape i6
    let round1 ← circuit.Round.push round i2 i4 i7
    ok (cont (iter1, round1))

/-- [gyre::circuit::squares]: loop 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.squares_loop1
  (iter : core.ops.range.Range Std.Usize) (tape : Slice Std.U32)
  (bits : Std.Usize) (trits : Std.Usize) (round : circuit.Round) :
  Result circuit.Round
  := do
  loop
    (fun (iter1, round1) => circuit.squares_loop1.body tape bits trits iter1
      round1)
    (iter, round)

/-- [gyre::circuit::squares]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.squares
  (tape : Slice Std.U32) (bits : Std.Usize) (trits : Std.Usize) :
  Result circuit.Round
  := do
  let i ← bits + trits
  let round ← circuit.Round.with_room i
  let round1 ←
    circuit.squares_loop0 { start := 0#usize, «end» := bits } tape round
  circuit.squares_loop1 { start := 0#usize, «end» := trits } tape bits trits
    round1

/-- [gyre::circuit::bits_of]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.bits_of_loop0.body
  (opened : Slice Std.U32) (found : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize)
  (kept : alloc.vec.Vec Std.U32) (square : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U32) × Bool) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (places, kept, square))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) found
        i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) found
        i
    let i3 ← mldsa.ring.mul i1 i2
    let i4 ← Slice.index_usize opened i
    let square1 ← if i3 != i4
                  then ok false
                  else ok square
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) found
        i
    if i5 != 0#u32
    then
      let places1 ← alloc.vec.Vec.push places i
      let i6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          found i
      let kept1 ← alloc.vec.Vec.push kept i6
      ok (cont (iter1, places1, kept1, square1))
    else ok (cont (iter1, places, kept, square1))

/-- [gyre::circuit::bits_of]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.bits_of_loop0
  (iter : core.ops.range.Range Std.Usize) (opened : Slice Std.U32)
  (places : alloc.vec.Vec Std.Usize) (kept : alloc.vec.Vec Std.U32)
  (square : Bool) (found : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, places1, kept1, square1) => circuit.bits_of_loop0.body opened
      found iter1 places1 kept1 square1)
    (iter, places, kept, square)

/-- [gyre::circuit::bits_of]: loop body 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.bits_of_loop1.body
  (tape : Slice Std.U32) (places : alloc.vec.Vec Std.Usize)
  (scales : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (bits : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places i
    let i2 ← Slice.index_usize tape i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        scales i
    let i4 ← mldsa.ring.mul i2 i3
    let i5 ← mldsa.ring.add 1#u32 i4
    let i6 ← mldsa.ring.mul i5 field.HALF
    let v ← alloc.vec.Vec.push bits i6
    ok (cont (iter1, v))

/-- [gyre::circuit::bits_of]: loop 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.bits_of_loop1
  (iter : core.ops.range.Range Std.Usize) (tape : Slice Std.U32)
  (places : alloc.vec.Vec Std.Usize) (scales : alloc.vec.Vec Std.U32)
  (bits : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, bits1) => circuit.bits_of_loop1.body tape places scales iter1
      bits1)
    (iter, bits)

/-- [gyre::circuit::bits_of]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.bits_of
  (tape : Slice Std.U32) (opened : Slice Std.U32) (drawn : Std.Usize)
  (need : Std.Usize) :
  Result (Option field.Shares)
  := do
  let places := alloc.vec.Vec.with_capacity Std.Usize drawn
  let kept := alloc.vec.Vec.with_capacity Std.U32 drawn
  let found ← field.roots opened drawn
  let (places1, kept1, square) ←
    circuit.bits_of_loop0 { start := 0#usize, «end» := drawn } opened places
      kept true found
  if square
  then
    let i := alloc.vec.Vec.len places1
    if i < need
    then ok none
    else
      let s := alloc.vec.Vec.deref kept1
      let scales ← field.inverses s
      let bits ← field.Shares.with_room need
      let bits1 ←
        circuit.bits_of_loop1 { start := 0#usize, «end» := need } tape places1
          scales bits
      ok (some bits1)
  else ok none

/-- [gyre::circuit::trits_of]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.trits_of_loop.body
  (tape : Slice Std.U32) («at» : Std.Usize) (square : Slice Std.U32)
  (opened : Slice Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (trits : field.Shares) (cubes : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares × Bool)
    (field.Shares × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (trits, cubes))
  | some i =>
    let i1 ← «from» + i
    let cube ← Slice.index_usize opened i1
    if cube != 0#u32
    then
      let o1 ← field.inverse_cube_root cube
      match o1 with
      | none => ok (cont (iter1, trits, false))
      | some r =>
        let i2 ← «at» + i
        let i3 ← Slice.index_usize tape i2
        let i4 ← mldsa.ring.mul i3 r
        let i5 ← Slice.index_usize square i
        let i6 ← mldsa.ring.mul r r
        let i7 ← mldsa.ring.mul i5 i6
        let i8 ← mldsa.ring.sub i4 i7
        let i9 ← mldsa.ring.mul i8 4954113#u32
        let v ← alloc.vec.Vec.push trits i9
        ok (cont (iter1, v, cubes))
    else ok (cont (iter1, trits, cubes))

/-- [gyre::circuit::trits_of]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.trits_of_loop
  (iter : core.ops.range.Range Std.Usize) (tape : Slice Std.U32)
  («at» : Std.Usize) (square : Slice Std.U32) (opened : Slice Std.U32)
  («from» : Std.Usize) (trits : field.Shares) (cubes : Bool) :
  Result (field.Shares × Bool)
  := do
  loop
    (fun (iter1, trits1, cubes1) => circuit.trits_of_loop.body tape «at» square
      opened «from» iter1 trits1 cubes1)
    (iter, trits, cubes)

/-- [gyre::circuit::trits_of]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.trits_of
  (tape : Slice Std.U32) («at» : Std.Usize) (square : Slice Std.U32)
  (opened : Slice Std.U32) («from» : Std.Usize) :
  Result (Option field.Shares)
  := do
  let i := Slice.len square
  let trits ← field.Shares.with_room i
  let i1 := Slice.len square
  let (trits1, cubes) ←
    circuit.trits_of_loop { start := 0#usize, «end» := i1 } tape «at» square
      opened «from» trits true
  if cubes
  then
    let i2 := alloc.vec.Vec.len trits1
    let i3 ← circuit.TRITS
    if i2 < i3
    then ok none
    else ok (some trits1)
  else ok none

/-- [gyre::circuit::small]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.small
  (trits : Slice Std.U32) (c : Std.Usize) : Result Std.U32 := do
  let i ← 2#usize * c
  let i1 ← Slice.index_usize trits i
  let i2 ← mldsa.ring.mul 3#u32 i1
  let i3 ← 2#usize * c
  let i4 ← i3 + 1#usize
  let i5 ← Slice.index_usize trits i4
  mldsa.ring.add i2 i5

/-- [gyre::circuit::apply]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.apply_loop0.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (input : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some c =>
    let i ← Slice.index_usize v c
    let i1 ← c / 256#usize
    let i2 ← c % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize input i1
    let a1 ← Array.update a i2 i
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [gyre::circuit::apply]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.apply_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (input : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, input1) => circuit.apply_loop0.body v iter1 input1)
    (iter, input)

/-- [gyre::circuit::apply]: loop body 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.apply_loop1.body
  (output : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (out : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c / 256#usize
    let i1 ← c % 256#usize
    let a ← Array.index_usize output i
    let i2 ← Array.index_usize a i1
    let v ← alloc.vec.Vec.push out i2
    ok (cont (iter1, v))

/-- [gyre::circuit::apply]: loop 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.apply_loop1
  (iter : core.ops.range.Range Std.Usize)
  (output : Array (Array Std.U32 256#usize) 6#usize) (out : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, out1) => circuit.apply_loop1.body output iter1 out1)
    (iter, out)

/-- [gyre::circuit::apply]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.apply
  (a : mldsa.ring.Matrix) (v : Slice Std.U32) : Result field.Shares := do
  let a1 := Array.repeat 256#usize 0#u32
  let input := Array.repeat 5#usize a1
  let input1 ←
    circuit.apply_loop0 { start := 0#usize, «end» := circuit.N1 } v input
  let a2 := Array.repeat 256#usize 0#u32
  let output := Array.repeat 6#usize a2
  let s ← lift (Array.to_slice input1)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut output)
  let s2 ← mldsa.ring.Matrix.times a s s1
  let out ← field.Shares.with_room circuit.N2
  let output1 := to_slice_mut_back s2
  let out1 ←
    circuit.apply_loop1 { start := 0#usize, «end» := circuit.N2 } output1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) input1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) output1
  ok out1

/-- [gyre::circuit::slot_factors]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.slot_factors_loop0.body
  («at» : circuit.Layout) (tape : Slice Std.U32) (bits : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (round : circuit.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Round)
    (circuit.Layout × circuit.Round))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», round))
  | some s =>
    let i ← 23#usize * s
    let i1 ← i + 13#usize
    let top ← circuit.ones bits i1 10#usize
    let i2 ← 23#usize * s
    let low ← circuit.ones bits i2 13#usize
    let i3 ← «at».scale_at + s
    let i4 ← Slice.index_usize tape i3
    let i5 ← mldsa.ring.add 296#u32 top
    let i6 ← 2#usize * s
    let i7 ← «at».slot_mask_at + i6
    let i8 ← Slice.index_usize tape i7
    let round1 ← circuit.Round.push round i4 i5 i8
    let i9 ← «at».scale_at + s
    let i10 ← Slice.index_usize tape i9
    let i11 ← mldsa.ring.add 941794#u32 top
    let i12 ← mldsa.ring.sub i11 low
    let i13 ← 2#usize * s
    let i14 ← «at».slot_mask_at + i13
    let i15 ← i14 + 1#usize
    let i16 ← Slice.index_usize tape i15
    let round2 ← circuit.Round.push round1 i10 i12 i16
    ok (cont (iter1, round2))

/-- [gyre::circuit::slot_factors]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.slot_factors_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : circuit.Layout)
  (tape : Slice Std.U32) (bits : Slice Std.U32) (round : circuit.Round) :
  Result (circuit.Layout × circuit.Round)
  := do
  loop
    (fun (iter1, round1) => circuit.slot_factors_loop0.body «at» tape bits
      iter1 round1)
    (iter, round)

/-- [gyre::circuit::slot_factors]: loop body 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.slot_factors_loop1.body
  («at» : circuit.Layout) (tape : Slice Std.U32) (square : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (round : circuit.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Round)
    circuit.Round)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done round)
  | some i =>
    let i1 ← «at».trit_at + i
    let i2 ← Slice.index_usize tape i1
    let i3 ← Slice.index_usize square i
    let round1 ← circuit.Round.push round i2 i3 0#u32
    ok (cont (iter1, round1))

/-- [gyre::circuit::slot_factors]: loop 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.slot_factors_loop1
  (iter : core.ops.range.Range Std.Usize) («at» : circuit.Layout)
  (tape : Slice Std.U32) (square : Slice Std.U32) (round : circuit.Round) :
  Result circuit.Round
  := do
  loop
    (fun (iter1, round1) => circuit.slot_factors_loop1.body «at» tape square
      iter1 round1)
    (iter, round)

/-- [gyre::circuit::slot_factors]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.slot_factors
  («at» : circuit.Layout) (tape : Slice Std.U32) (bits : Slice Std.U32)
  (square : Slice Std.U32) :
  Result circuit.Round
  := do
  let i ← circuit.SLOTS
  let i1 ← 2#usize * i
  let i2 := Slice.len square
  let i3 ← i1 + i2
  let round ← circuit.Round.with_room i3
  let i4 ← circuit.SLOTS
  let (at1, round1) ←
    circuit.slot_factors_loop0 { start := 0#usize, «end» := i4 } «at» tape bits
      round
  let i5 := Slice.len square
  circuit.slot_factors_loop1 { start := 0#usize, «end» := i5 } at1 tape square
    round1

/-- [gyre::circuit::slot_tests]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.slot_tests_loop.body
  (scaled : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (round : circuit.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Round)
    circuit.Round)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done round)
  | some s =>
    let i ← 2#usize * s
    let i1 ← Slice.index_usize scaled i
    let i2 ← 2#usize * s
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize scaled i3
    let round1 ← circuit.Round.push round i1 i4 0#u32
    ok (cont (iter1, round1))

/-- [gyre::circuit::slot_tests]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.slot_tests_loop
  (iter : core.ops.range.Range Std.Usize) (scaled : Slice Std.U32)
  (round : circuit.Round) :
  Result circuit.Round
  := do
  loop
    (fun (iter1, round1) => circuit.slot_tests_loop.body scaled iter1 round1)
    (iter, round)

/-- [gyre::circuit::slot_tests]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.slot_tests (scaled : Slice Std.U32) : Result circuit.Round := do
  let i ← circuit.SLOTS
  let round ← circuit.Round.with_room i
  let i1 ← circuit.SLOTS
  circuit.slot_tests_loop { start := 0#usize, «end» := i1 } scaled round

/-- [gyre::circuit::kept_slots]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.kept_slots_loop.body
  (opened : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some s =>
    let i ← Slice.index_usize opened s
    let b ← field.is_non_residue i
    if b
    then
      let i1 ← 23#usize * s
      let kept1 ← alloc.vec.Vec.push kept i1
      ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [gyre::circuit::kept_slots]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.kept_slots_loop
  (iter : core.ops.range.Range Std.Usize) (opened : Slice Std.U32)
  (kept : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, kept1) => circuit.kept_slots_loop.body opened iter1 kept1)
    (iter, kept)

/-- [gyre::circuit::kept_slots]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.kept_slots
  (opened : Slice Std.U32) : Result (Option (alloc.vec.Vec Std.Usize)) := do
  let i ← circuit.SLOTS
  let kept := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 ← circuit.SLOTS
  let kept1 ←
    circuit.kept_slots_loop { start := 0#usize, «end» := i1 } opened kept
  let i2 := alloc.vec.Vec.len kept1
  let i3 ← circuit.N1 + circuit.N2
  if i2 < i3
  then ok none
  else ok (some kept1)

/-- [gyre::circuit::{gyre::circuit::Ready}::spend]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Ready.spend (self : circuit.Ready) : Result circuit.Ready := do
  let s ← field.Shares.zeros 0#usize
  let s1 ← field.Shares.zeros 0#usize
  let s2 ← field.Shares.zeros 0#usize
  let s3 ← field.Shares.zeros 0#usize
  let s4 ← field.Shares.zeros 0#usize
  ok { self with xi := s, m := s1, m2 := s2, x := s3, e := s4 }

/-- [gyre::circuit::compare]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.compare
  (b : Std.U32) (c : Std.U32) (bc : Std.U32) (digit : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  if digit = 0#u32
  then
    let i ← mldsa.ring.add b c
    let i1 ← mldsa.ring.sub i bc
    let i2 ← mldsa.ring.sub 1#u32 b
    let i3 ← mldsa.ring.sub i2 c
    let i4 ← mldsa.ring.add i3 bc
    ok (i1, i4)
  else
    if digit = 1#u32
    then let i ← mldsa.ring.sub c bc
         ok (b, i)
    else
      if digit = 2#u32
      then let i ← mldsa.ring.sub b bc
           ok (bc, i)
      else ok (0#u32, bc)

/-- [gyre::circuit::{gyre::circuit::Attempt}::new]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.new
  (form : circuit.Form) (tape : field.Shares) : Result circuit.Attempt := do
  let xi ← field.Shares.zeros 0#usize
  let m ← field.Shares.zeros 0#usize
  let x ← field.Shares.zeros 0#usize
  let e ← field.Shares.zeros 0#usize
  let m2 ← field.Shares.zeros 0#usize
  let l ← circuit.layout form
  let s ← field.Shares.zeros 0#usize
  let s1 ← field.Shares.zeros 0#usize
  let s2 ← field.Shares.zeros 0#usize
  let s3 ← field.Shares.zeros 0#usize
  let i ← 24#usize * circuit.N2
  let s4 ← field.Shares.with_room i
  ok
    {
      form,
      «at» := l,
      taken := 0#usize,
      tape,
      bits := s,
      square := s1,
      scaled := s2,
      trits := s3,
      kept := (alloc.vec.Vec.new Std.Usize),
      groups := s4,
      ready := { xi, m, m2, x, e, d := (alloc.vec.Vec.new Std.U32) }
    }

/-- [gyre::circuit::{gyre::circuit::Attempt}::r]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.r
  (self : circuit.Attempt) (c : Std.Usize) (i : Std.Usize) :
  Result Std.U32
  := do
  let v := self.bits
  let i1 ← circuit.N1 + c
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.kept i1
  let i3 ← i2 + i
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i3

/-- [gyre::circuit::{gyre::circuit::Attempt}::u]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.u
  (self : circuit.Attempt) (c : Std.Usize) (i : Std.Usize) :
  Result Std.U32
  := do
  let v := self.bits
  let i1 ← 4#usize * c
  let i2 ← self.at.u_bits + i1
  let i3 ← i2 + i
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i3

/-- [gyre::circuit::{gyre::circuit::Attempt}::group]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.group
  (self : circuit.Attempt) (g : Std.Usize) (c : Std.Usize) :
  Result Std.U32
  := do
  let v := self.groups
  let i ← g * circuit.N2
  let i1 ← i + c
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1

/-- [gyre::circuit::{gyre::circuit::Attempt}::cell]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.cell
  (self : circuit.Attempt) (c : Std.Usize) : Result Std.U32 := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.ready.d c
  let i1 ← mldsa.ring.Q - i
  i1 / 256#u32

/-- [gyre::circuit::{gyre::circuit::Attempt}::pair]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.pair
  (self : circuit.Attempt) (j : Std.Usize) (c : Std.Usize) :
  Result (Std.U32 × Std.U32)
  := do
  let i ← circuit.Attempt.cell self c
  let i1 ← 2#usize * j
  let i2 ← i1 + 1#usize
  let i3 ← i >>> i2
  let digit ← i3 % 4#u32
  let i4 ← 2#usize * j
  let i5 ← i4 + 10#usize
  let i6 ← circuit.Attempt.r self c i5
  let i7 ← 2#usize * j
  let i8 ← i7 + 9#usize
  let i9 ← circuit.Attempt.r self c i8
  let i10 ← 3#usize + j
  let i11 ← circuit.Attempt.group self i10 c
  circuit.compare i6 i9 i11 digit

/-- [gyre::circuit::{gyre::circuit::Attempt}::same]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.same
  (self : circuit.Attempt) (i : Std.Usize) (c : Std.Usize) :
  Result Std.U32
  := do
  let i1 ← circuit.Attempt.u self c i
  let i2 ← mldsa.ring.sub 1#u32 i1
  let i3 ← circuit.Attempt.r self c i
  let i4 ← mldsa.ring.sub i2 i3
  let i5 ← i - 1#usize
  let i6 ← circuit.Attempt.group self i5 c
  let i7 ← mldsa.ring.mul 2#u32 i6
  mldsa.ring.add i4 i7

/-- [gyre::circuit::{gyre::circuit::Attempt}::sign]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.sign
  (self : circuit.Attempt) (i : Std.Usize) (carry : Std.Usize) (c : Std.Usize)
  :
  Result Std.U32
  := do
  let i1 ← circuit.Attempt.r self c i
  let i2 ← circuit.Attempt.u self c i
  let i3 ← mldsa.ring.sub i1 i2
  let i4 ← circuit.Attempt.group self carry c
  mldsa.ring.add i3 i4

/-- [gyre::circuit::{gyre::circuit::Attempt}::wrap]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.wrap
  (self : circuit.Attempt) (j : Std.Usize) (carry : Std.Usize) (c : Std.Usize)
  :
  Result Std.U32
  := do
  let (i, _) ← circuit.Attempt.pair self j c
  let i1 ← circuit.Attempt.group self carry c
  mldsa.ring.add i i1

/-- [gyre::circuit::{gyre::circuit::Attempt}::factors]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.factors
  (self : circuit.Attempt) (g : Std.Usize) (c : Std.Usize) :
  Result (Std.U32 × Std.U32)
  := do
  if 0#usize <= g
  then
    if g <= 2#usize
    then
      let i ← g + 1#usize
      let i1 ← circuit.Attempt.u self c i
      let i2 ← g + 1#usize
      let i3 ← circuit.Attempt.r self c i2
      ok (i1, i3)
    else
      match g.val with
      | 10 =>
        let (_, i) ← circuit.Attempt.pair self 0#usize c
        let i1 ← circuit.Attempt.cell self c
        let i2 ← i1 % 2#u32
        if i2 = 0#u32
        then ok (i, 1#u32)
        else let i3 ← circuit.Attempt.r self c 8#usize
             ok (i, i3)
      | 11 =>
        let (_, i) ← circuit.Attempt.pair self 4#usize c
        let (i1, _) ← circuit.Attempt.pair self 3#usize c
        ok (i, i1)
      | 12 =>
        let (_, i) ← circuit.Attempt.pair self 4#usize c
        let (_, i1) ← circuit.Attempt.pair self 3#usize c
        ok (i, i1)
      | 13 =>
        let (_, i) ← circuit.Attempt.pair self 6#usize c
        let (i1, _) ← circuit.Attempt.pair self 5#usize c
        ok (i, i1)
      | 14 =>
        let (_, i) ← circuit.Attempt.pair self 6#usize c
        let (_, i1) ← circuit.Attempt.pair self 5#usize c
        ok (i, i1)
      | 15 =>
        let i ← circuit.Attempt.same self 1#usize c
        let i1 ← circuit.Attempt.r self c 0#usize
        let i2 ← circuit.Attempt.u self c 0#usize
        let i3 ← mldsa.ring.sub i1 i2
        ok (i, i3)
      | 16 =>
        let (_, i) ← circuit.Attempt.pair self 1#usize c
        let i1 ← circuit.Attempt.wrap self 0#usize 10#usize c
        ok (i, i1)
      | 17 =>
        let i ← circuit.Attempt.same self 2#usize c
        let i1 ← circuit.Attempt.sign self 1#usize 15#usize c
        ok (i, i1)
      | 18 =>
        let (_, i) ← circuit.Attempt.pair self 2#usize c
        let i1 ← circuit.Attempt.wrap self 1#usize 16#usize c
        ok (i, i1)
      | 19 =>
        let i ← circuit.Attempt.same self 3#usize c
        let i1 ← circuit.Attempt.sign self 2#usize 17#usize c
        ok (i, i1)
      | 20 =>
        let i ← circuit.Attempt.group self 12#usize c
        let i1 ← circuit.Attempt.wrap self 2#usize 18#usize c
        ok (i, i1)
      | 21 =>
        let i ← circuit.Attempt.sign self 3#usize 19#usize c
        let i1 ← circuit.Attempt.sign self 3#usize 19#usize c
        ok (i, i1)
      | 22 =>
        let i ← circuit.Attempt.group self 14#usize c
        let i1 ← circuit.Attempt.wrap self 4#usize 11#usize c
        let i2 ← circuit.Attempt.group self 20#usize c
        let i3 ← mldsa.ring.add i1 i2
        ok (i, i3)
      | 23 =>
        let i ← circuit.Attempt.group self 21#usize c
        let i1 ← mldsa.ring.sub 1#u32 i
        let i2 ← circuit.Attempt.wrap self 6#usize 13#usize c
        let i3 ← circuit.Attempt.group self 22#usize c
        let i4 ← mldsa.ring.add i2 i3
        let i5 ← mldsa.ring.sub 1#u32 i4
        ok (i1, i5)
      | _ =>
        let i ← 2#usize * g
        let i1 ← i + 4#usize
        let i2 ← circuit.Attempt.r self c i1
        let i3 ← 2#usize * g
        let i4 ← i3 + 3#usize
        let i5 ← circuit.Attempt.r self c i4
        ok (i2, i5)
  else
    match g.val with
    | 10 =>
      let (_, i) ← circuit.Attempt.pair self 0#usize c
      let i1 ← circuit.Attempt.cell self c
      let i2 ← i1 % 2#u32
      if i2 = 0#u32
      then ok (i, 1#u32)
      else let i3 ← circuit.Attempt.r self c 8#usize
           ok (i, i3)
    | 11 =>
      let (_, i) ← circuit.Attempt.pair self 4#usize c
      let (i1, _) ← circuit.Attempt.pair self 3#usize c
      ok (i, i1)
    | 12 =>
      let (_, i) ← circuit.Attempt.pair self 4#usize c
      let (_, i1) ← circuit.Attempt.pair self 3#usize c
      ok (i, i1)
    | 13 =>
      let (_, i) ← circuit.Attempt.pair self 6#usize c
      let (i1, _) ← circuit.Attempt.pair self 5#usize c
      ok (i, i1)
    | 14 =>
      let (_, i) ← circuit.Attempt.pair self 6#usize c
      let (_, i1) ← circuit.Attempt.pair self 5#usize c
      ok (i, i1)
    | 15 =>
      let i ← circuit.Attempt.same self 1#usize c
      let i1 ← circuit.Attempt.r self c 0#usize
      let i2 ← circuit.Attempt.u self c 0#usize
      let i3 ← mldsa.ring.sub i1 i2
      ok (i, i3)
    | 16 =>
      let (_, i) ← circuit.Attempt.pair self 1#usize c
      let i1 ← circuit.Attempt.wrap self 0#usize 10#usize c
      ok (i, i1)
    | 17 =>
      let i ← circuit.Attempt.same self 2#usize c
      let i1 ← circuit.Attempt.sign self 1#usize 15#usize c
      ok (i, i1)
    | 18 =>
      let (_, i) ← circuit.Attempt.pair self 2#usize c
      let i1 ← circuit.Attempt.wrap self 1#usize 16#usize c
      ok (i, i1)
    | 19 =>
      let i ← circuit.Attempt.same self 3#usize c
      let i1 ← circuit.Attempt.sign self 2#usize 17#usize c
      ok (i, i1)
    | 20 =>
      let i ← circuit.Attempt.group self 12#usize c
      let i1 ← circuit.Attempt.wrap self 2#usize 18#usize c
      ok (i, i1)
    | 21 =>
      let i ← circuit.Attempt.sign self 3#usize 19#usize c
      let i1 ← circuit.Attempt.sign self 3#usize 19#usize c
      ok (i, i1)
    | 22 =>
      let i ← circuit.Attempt.group self 14#usize c
      let i1 ← circuit.Attempt.wrap self 4#usize 11#usize c
      let i2 ← circuit.Attempt.group self 20#usize c
      let i3 ← mldsa.ring.add i1 i2
      ok (i, i3)
    | 23 =>
      let i ← circuit.Attempt.group self 21#usize c
      let i1 ← mldsa.ring.sub 1#u32 i
      let i2 ← circuit.Attempt.wrap self 6#usize 13#usize c
      let i3 ← circuit.Attempt.group self 22#usize c
      let i4 ← mldsa.ring.add i2 i3
      let i5 ← mldsa.ring.sub 1#u32 i4
      ok (i1, i5)
    | _ =>
      let i ← 2#usize * g
      let i1 ← i + 4#usize
      let i2 ← circuit.Attempt.r self c i1
      let i3 ← 2#usize * g
      let i4 ← i3 + 3#usize
      let i5 ← circuit.Attempt.r self c i4
      ok (i2, i5)

/-- [gyre::circuit::{gyre::circuit::Attempt}::grouped]: loop body 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Attempt.grouped_loop0_loop0.body
  (self : circuit.Attempt) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (round : circuit.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Round)
    (circuit.Attempt × circuit.Round))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, round))
  | some c =>
    let (x, y) ← circuit.Attempt.factors self g c
    let v := self.tape
    let i ← g * circuit.N2
    let i1 ← self.at.group_at + i
    let i2 ← i1 + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let round1 ← circuit.Round.push round x y i3
    ok (cont (iter1, round1))

/-- [gyre::circuit::{gyre::circuit::Attempt}::grouped]: loop 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Attempt.grouped_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempt)
  (round : circuit.Round) (g : Std.Usize) :
  Result (circuit.Attempt × circuit.Round)
  := do
  loop
    (fun (iter1, round1) => circuit.Attempt.grouped_loop0_loop0.body self g
      iter1 round1)
    (iter, round)

/-- [gyre::circuit::{gyre::circuit::Attempt}::grouped]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Attempt.grouped_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempt)
  (round : circuit.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × circuit.Attempt ×
    circuit.Round) circuit.Round)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done round)
  | some g =>
    let (self1, round1) ←
      circuit.Attempt.grouped_loop0_loop0
        { start := 0#usize, «end» := circuit.N2 } self round g
    ok (cont (iter1, self1, round1))

/-- [gyre::circuit::{gyre::circuit::Attempt}::grouped]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Attempt.grouped_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempt)
  (round : circuit.Round) :
  Result circuit.Round
  := do
  loop
    (fun (iter1, self1, round1) => circuit.Attempt.grouped_loop0.body iter1
      self1 round1)
    (iter, self, round)

/-- [gyre::circuit::{gyre::circuit::Attempt}::grouped]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.grouped
  (self : circuit.Attempt) («from» : Std.Usize) (count : Std.Usize) :
  Result circuit.Round
  := do
  let i ← count * circuit.N2
  let round ← circuit.Round.with_room i
  let i1 ← «from» + count
  circuit.Attempt.grouped_loop0 { start := «from», «end» := i1 } self round

/-- [gyre::circuit::{gyre::circuit::Attempt}::wide_nonce]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Attempt.wide_nonce_loop0.body
  (bits : alloc.vec.Vec Std.U32) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (xi : field.Shares)
  (m : field.Shares) (y : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares × field.Shares) (field.Shares × field.Shares × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xi, m, y))
  | some c =>
    let s := alloc.vec.Vec.deref bits
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v c
    let i1 ← circuit.number s i 23#usize
    let v1 ← alloc.vec.Vec.push xi i1
    let s1 := alloc.vec.Vec.deref bits
    let i2 ← 15#usize * c
    let i3 ← circuit.M_BITS
    let i4 ← i3 + i2
    let i5 ← circuit.number s1 i4 15#usize
    let v2 ← alloc.vec.Vec.push m i5
    let s2 := alloc.vec.Vec.deref bits
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v c
    let i7 ← i6 + 3#usize
    let i8 ← circuit.number s2 i7 20#usize
    let i9 ← mldsa.ring.sub i8 circuit.CENTRE
    let v3 ← alloc.vec.Vec.push y i9
    ok (cont (iter1, v1, v2, v3))

/-- [gyre::circuit::{gyre::circuit::Attempt}::wide_nonce]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Attempt.wide_nonce_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : alloc.vec.Vec Std.U32)
  (v : alloc.vec.Vec Std.Usize) (xi : field.Shares) (m : field.Shares)
  (y : field.Shares) :
  Result (field.Shares × field.Shares × field.Shares)
  := do
  loop
    (fun (iter1, xi1, m1, y1) => circuit.Attempt.wide_nonce_loop0.body bits v
      iter1 xi1 m1 y1)
    (iter, xi, m, y)

/-- [gyre::circuit::{gyre::circuit::Attempt}::wide_nonce]: loop body 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Attempt.wide_nonce_loop1.body
  (l : circuit.Layout) (bits : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (w : field.Shares)
  (m2 : field.Shares) (x : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares × field.Shares) (circuit.Layout × field.Shares ×
    field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, m2, x))
  | some c =>
    let s := alloc.vec.Vec.deref bits
    let i ← 13#usize * c
    let i1 ← l.m2_bits + i
    let i2 ← circuit.number s i1 13#usize
    let v ← alloc.vec.Vec.push m2 i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) w c
    let i4 ← mldsa.ring.add i3 circuit.SHIFT
    let i5 ← mldsa.ring.mul 16#u32 i4
    let s1 := alloc.vec.Vec.deref bits
    let i6 ← 4#usize * c
    let i7 ← l.u_bits + i6
    let i8 ← circuit.number s1 i7 4#usize
    let i9 ← mldsa.ring.add i5 i8
    let v1 ← alloc.vec.Vec.push x i9
    ok (cont (iter1, w, v, v1))

/-- [gyre::circuit::{gyre::circuit::Attempt}::wide_nonce]: loop 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Attempt.wide_nonce_loop1
  (iter : core.ops.range.Range Std.Usize) (l : circuit.Layout)
  (bits : alloc.vec.Vec Std.U32) (w : field.Shares) (m2 : field.Shares)
  (x : field.Shares) :
  Result (circuit.Layout × field.Shares × field.Shares)
  := do
  loop
    (fun (iter1, w1, m21, x1) => circuit.Attempt.wide_nonce_loop1.body l bits
      iter1 w1 m21 x1)
    (iter, w, m2, x)

/-- [gyre::circuit::{gyre::circuit::Attempt}::wide_nonce]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.wide_nonce
  (self : circuit.Attempt) (a : mldsa.ring.Matrix) :
  Result circuit.Attempt
  := do
  let bits := self.bits
  let xi ← field.Shares.with_room circuit.N1
  let m ← field.Shares.with_room circuit.N1
  let y ← field.Shares.with_room circuit.N1
  let (xi1, m1, y1) ←
    circuit.Attempt.wide_nonce_loop0 { start := 0#usize, «end» := circuit.N1 }
      bits self.kept xi m y
  let s := alloc.vec.Vec.deref y1
  let w ← circuit.apply a s
  let m2 ← field.Shares.with_room circuit.N2
  let x ← field.Shares.with_room circuit.N2
  let (l, m21, x1) ←
    circuit.Attempt.wide_nonce_loop1 { start := 0#usize, «end» := circuit.N2 }
      self.at bits w m2 x
  ok
    {
      self
        with
        «at» := l,
        ready := { self.ready with xi := xi1, m := m1, m2 := m21, x := x1 }
    }

/-- [gyre::circuit::{gyre::circuit::Attempt}::nonce]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Attempt.nonce_loop0.body
  (bits : alloc.vec.Vec Std.U32) (trits : alloc.vec.Vec Std.U32)
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (xi : field.Shares) (m : field.Shares) (y : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares × field.Shares) (field.Shares × field.Shares × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xi, m, y))
  | some c =>
    let s := alloc.vec.Vec.deref trits
    let i ← circuit.small s c
    let s1 := alloc.vec.Vec.deref bits
    let i1 ← 6#usize * c
    let i2 ← circuit.M_BITS
    let i3 ← i2 + i1
    let i4 ← circuit.number s1 i3 6#usize
    let i5 ← mldsa.ring.mul 9#u32 i4
    let i6 ← mldsa.ring.add i i5
    let mask ← mldsa.ring.sub i6 284#u32
    let s2 := alloc.vec.Vec.deref bits
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v c
    let i8 ← circuit.number s2 i7 23#usize
    let v1 ← alloc.vec.Vec.push xi i8
    let v2 ← alloc.vec.Vec.push m mask
    let s3 := alloc.vec.Vec.deref bits
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v c
    let i10 ← i9 + 3#usize
    let i11 ← circuit.number s3 i10 20#usize
    let i12 ← mldsa.ring.sub i11 circuit.CENTRE
    let i13 ← mldsa.ring.sub i12 mask
    let v3 ← alloc.vec.Vec.push y i13
    ok (cont (iter1, v1, v2, v3))

/-- [gyre::circuit::{gyre::circuit::Attempt}::nonce]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Attempt.nonce_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : alloc.vec.Vec Std.U32)
  (trits : alloc.vec.Vec Std.U32) (v : alloc.vec.Vec Std.Usize)
  (xi : field.Shares) (m : field.Shares) (y : field.Shares) :
  Result (field.Shares × field.Shares × field.Shares)
  := do
  loop
    (fun (iter1, xi1, m1, y1) => circuit.Attempt.nonce_loop0.body bits trits v
      iter1 xi1 m1 y1)
    (iter, xi, m, y)

/-- [gyre::circuit::{gyre::circuit::Attempt}::nonce]: loop body 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Attempt.nonce_loop1.body
  (l : circuit.Layout) (bits : alloc.vec.Vec Std.U32)
  (trits : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (w : field.Shares) (x : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares) (circuit.Layout × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, x))
  | some c =>
    let s := alloc.vec.Vec.deref trits
    let i ← circuit.N1 + c
    let i1 ← circuit.small s i
    let i2 ← l.m2_bits + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) bits
        i2
    let i4 ← mldsa.ring.mul 9#u32 i3
    let i5 ← mldsa.ring.add i1 i4
    let mask ← mldsa.ring.sub i5 5#u32
    let s1 := alloc.vec.Vec.deref bits
    let i6 ← 4#usize * c
    let i7 ← l.u_bits + i6
    let u ← circuit.number s1 i7 4#usize
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) w c
    let i9 ← mldsa.ring.add i8 mask
    let i10 ← mldsa.ring.add i9 circuit.SHIFT
    let i11 ← mldsa.ring.mul 16#u32 i10
    let i12 ← mldsa.ring.add i11 u
    let v ← alloc.vec.Vec.push x i12
    ok (cont (iter1, w, v))

/-- [gyre::circuit::{gyre::circuit::Attempt}::nonce]: loop 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Attempt.nonce_loop1
  (iter : core.ops.range.Range Std.Usize) (l : circuit.Layout)
  (bits : alloc.vec.Vec Std.U32) (trits : alloc.vec.Vec Std.U32)
  (w : field.Shares) (x : field.Shares) :
  Result (circuit.Layout × field.Shares)
  := do
  loop
    (fun (iter1, w1, x1) => circuit.Attempt.nonce_loop1.body l bits trits iter1
      w1 x1)
    (iter, w, x)

/-- [gyre::circuit::{gyre::circuit::Attempt}::nonce]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.nonce
  (self : circuit.Attempt) (a : mldsa.ring.Matrix) :
  Result circuit.Attempt
  := do
  let bits := self.bits
  let trits := self.trits
  let xi ← field.Shares.with_room circuit.N1
  let m ← field.Shares.with_room circuit.N1
  let y ← field.Shares.with_room circuit.N1
  let (xi1, m1, y1) ←
    circuit.Attempt.nonce_loop0 { start := 0#usize, «end» := circuit.N1 } bits
      trits self.kept xi m y
  let s := alloc.vec.Vec.deref y1
  let w ← circuit.apply a s
  let x ← field.Shares.with_room circuit.N2
  let (l, x1) ←
    circuit.Attempt.nonce_loop1 { start := 0#usize, «end» := circuit.N2 }
      self.at bits trits w x
  ok
    {
      self
        with
        «at» := l, ready := { self.ready with xi := xi1, m := m1, x := x1 }
    }

/-- [gyre::circuit::{gyre::circuit::Attempt}::digits]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Attempt.digits_loop.body
  (self : circuit.Attempt) (iter : core.ops.range.Range Std.Usize)
  (e : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some c =>
    let i ← circuit.Attempt.wrap self 6#usize 13#usize c
    let i1 ← circuit.Attempt.group self 22#usize c
    let wrap ← mldsa.ring.add i i1
    let v := self.bits
    let s := alloc.vec.Vec.deref v
    let i2 ← circuit.N1 + c
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.kept i2
    let low ← circuit.number s i3 4#usize
    let s1 := alloc.vec.Vec.deref v
    let i4 ← 4#usize * c
    let i5 ← self.at.u_bits + i4
    let i6 ← circuit.number s1 i5 4#usize
    let i7 ← mldsa.ring.sub i6 low
    let base ← mldsa.ring.add i7 wrap
    let i8 ← circuit.Attempt.group self 21#usize c
    let i9 ← circuit.Attempt.sign self 3#usize 19#usize c
    let i10 ← mldsa.ring.add i8 i9
    let i11 ← mldsa.ring.mul 8#u32 i10
    let i12 ← circuit.Attempt.group self 23#usize c
    let i13 ← mldsa.ring.mul 16#u32 i12
    let borrow ← mldsa.ring.add i11 i13
    let i14 ← mldsa.ring.add base borrow
    let v1 ← alloc.vec.Vec.push e i14
    ok (cont (iter1, v1))

/-- [gyre::circuit::{gyre::circuit::Attempt}::digits]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Attempt.digits_loop
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Attempt)
  (e : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, e1) => circuit.Attempt.digits_loop.body self iter1 e1)
    (iter, e)

/-- [gyre::circuit::{gyre::circuit::Attempt}::digits]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.digits (self : circuit.Attempt) : Result field.Shares := do
  let e ← field.Shares.with_room circuit.N2
  circuit.Attempt.digits_loop { start := 0#usize, «end» := circuit.N2 } self e

/-- [gyre::circuit::{gyre::circuit::Attempt}::groups_of]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.groups_of
  (taken : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  match taken.val with
  | 3 => ok (0#usize, 10#usize)
  | 4 => ok (10#usize, 6#usize)
  | 5 => ok (16#usize, 2#usize)
  | 6 => ok (18#usize, 2#usize)
  | 7 => ok (20#usize, 2#usize)
  | 8 => ok (22#usize, 1#usize)
  | _ => ok (23#usize, 1#usize)

/-- [gyre::circuit::{gyre::circuit::Attempt}::opens]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.opens
  (form : circuit.Form) (taken : Std.Usize) : Result Std.Usize := do
  match taken.val with
  | 0 => let l ← circuit.layout form
         ok l.trit_mask_at
  | 1 =>
    let i ← circuit.SLOTS
    let i1 ← 2#usize * i
    let l ← circuit.layout form
    i1 + l.trits
  | 2 => circuit.SLOTS
  | 3 => 11#usize * circuit.N2
  | _ => let (_, i) ← circuit.Attempt.groups_of taken
         i * circuit.N2

/-- [gyre::circuit::{gyre::circuit::Attempt}::ask]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Attempt.ask_loop.body
  (v : alloc.vec.Vec Std.Usize) (r : circuit.Ready)
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (s1 : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares) field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s1)
  | some c =>
    let s2 := alloc.vec.Vec.deref s
    let i ← circuit.N1 + c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let r1 ← circuit.number s2 i1 23#usize
    let v1 := r.x
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 c
    let i3 ← mldsa.ring.sub i2 r1
    let v2 ← alloc.vec.Vec.push s1 i3
    ok (cont (iter1, s, v2))

/-- [gyre::circuit::{gyre::circuit::Attempt}::ask]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Attempt.ask_loop
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (v : alloc.vec.Vec Std.Usize) (r : circuit.Ready) (s1 : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, s2, s3) => circuit.Attempt.ask_loop.body v r iter1 s2 s3)
    (iter, s, s1)

/-- [gyre::circuit::{gyre::circuit::Attempt}::ask]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.ask (self : circuit.Attempt) : Result circuit.Round := do
  match self.taken.val with
  | 0 =>
    let v := self.tape
    let s := alloc.vec.Vec.deref v
    circuit.squares s self.at.trit_at self.at.trits
  | 1 =>
    let v := self.tape
    let s := alloc.vec.Vec.deref v
    let v1 := self.bits
    let s1 := alloc.vec.Vec.deref v1
    let v2 := self.square
    let s2 := alloc.vec.Vec.deref v2
    circuit.slot_factors self.at s s1 s2
  | 2 =>
    let v := self.scaled
    let s := alloc.vec.Vec.deref v
    circuit.slot_tests s
  | _ =>
    let («from», count) ← circuit.Attempt.groups_of self.taken
    let round ← circuit.Attempt.grouped self «from» count
    if self.taken = 3#usize
    then
      let s ← field.Shares.with_room circuit.N2
      let s1 ←
        circuit.Attempt.ask_loop { start := 0#usize, «end» := circuit.N2 }
          self.bits self.kept self.ready s
      ok { round with plain := s1 }
    else ok round

/-- [gyre::circuit::{gyre::circuit::Attempt}::take_groups]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Attempt.take_groups_loop.body
  (l : circuit.Layout) (opened : Slice Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (s1 : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares) (circuit.Layout × field.Shares × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, s, s1))
  | some i =>
    let i1 ← Slice.index_usize opened i
    let i2 ← «from» * circuit.N2
    let i3 ← l.group_at + i2
    let i4 ← i3 + i
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s i4
    let i6 ← mldsa.ring.add i1 i5
    let v ← alloc.vec.Vec.push s1 i6
    ok (cont (iter1, s, v))

/-- [gyre::circuit::{gyre::circuit::Attempt}::take_groups]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Attempt.take_groups_loop
  (iter : core.ops.range.Range Std.Usize) (l : circuit.Layout)
  (s : field.Shares) (s1 : field.Shares) (opened : Slice Std.U32)
  («from» : Std.Usize) :
  Result (circuit.Layout × field.Shares × field.Shares)
  := do
  loop
    (fun (iter1, s2, s3) => circuit.Attempt.take_groups_loop.body l opened
      «from» iter1 s2 s3)
    (iter, s, s1)

/-- [gyre::circuit::{gyre::circuit::Attempt}::take_groups]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.take_groups
  (self : circuit.Attempt) (opened : Slice Std.U32) :
  Result circuit.Attempt
  := do
  let («from», count) ← circuit.Attempt.groups_of self.taken
  let i ← count * circuit.N2
  let (l, s, s1) ←
    circuit.Attempt.take_groups_loop { start := 0#usize, «end» := i } 
      self.at self.tape self.groups opened «from»
  if self.taken = 3#usize
  then
    let i1 ← count * circuit.N2
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) opened
        { start := i1 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s2
    ok
      {
        self
          with
          «at» := l,
          tape := s,
          groups := s1,
          ready := { self.ready with d := v }
      }
  else ok { self with «at» := l, tape := s, groups := s1 }

/-- [gyre::circuit::{gyre::circuit::Attempt}::take_tests]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.take_tests
  (self : circuit.Attempt) (a : mldsa.ring.Matrix) (opened : Slice Std.U32) :
  Result (Bool × circuit.Attempt)
  := do
  let o ← circuit.kept_slots opened
  match o with
  | none => ok (false, self)
  | some kept =>
    let b ←
      circuit.Form.Insts.CoreCmpPartialEqForm.eq self.form circuit.Form.Short
    if b
    then
      let self1 ← circuit.Attempt.nonce { self with kept } a
      ok (true, self1)
    else
      let self1 ← circuit.Attempt.wide_nonce { self with kept } a
      ok (true, self1)

/-- [gyre::circuit::{gyre::circuit::Attempt}::take_cubes]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.take_cubes
  (self : circuit.Attempt) (opened : Slice Std.U32) :
  Result (Bool × circuit.Attempt)
  := do
  let v := self.tape
  let s := alloc.vec.Vec.deref v
  let i ← circuit.SLOTS
  let i1 ← 2#usize * i
  let s1 ← circuit.products opened 0#usize s self.at.slot_mask_at i1
  let b ←
    circuit.Form.Insts.CoreCmpPartialEqForm.eq self.form circuit.Form.Wide
  if b
  then ok (true, { self with scaled := s1 })
  else
    let s2 := alloc.vec.Vec.deref v
    let v1 := self.square
    let s3 := alloc.vec.Vec.deref v1
    let i2 ← circuit.SLOTS
    let i3 ← 2#usize * i2
    let o ← circuit.trits_of s2 self.at.trit_at s3 opened i3
    match o with
    | none => ok (false, { self with scaled := s1 })
    | some trits => ok (true, { self with scaled := s1, trits })

/-- [gyre::circuit::{gyre::circuit::Attempt}::take_squares]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.take_squares
  (self : circuit.Attempt) (opened : Slice Std.U32) :
  Result (Bool × circuit.Attempt)
  := do
  let v := self.tape
  let s := alloc.vec.Vec.deref v
  let s1 ←
    circuit.products opened self.at.trit_at s self.at.trit_mask_at
      self.at.trits
  let s2 := alloc.vec.Vec.deref v
  let o ← circuit.bits_of s2 opened self.at.trit_at self.at.bits
  match o with
  | none => ok (false, { self with square := s1 })
  | some bits => ok (true, { self with bits, square := s1 })

/-- [gyre::circuit::{gyre::circuit::Attempt}::take]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.take
  (self : circuit.Attempt) (a : mldsa.ring.Matrix) (opened : Slice Std.U32) :
  Result (Bool × circuit.Attempt)
  := do
  let (self1, live) ←
    match self.taken.val with
    | 0 =>
      do
      let (live1, self2) ← circuit.Attempt.take_squares self opened
      ok (self2, live1)
    | 1 =>
      do
      let (live1, self2) ← circuit.Attempt.take_cubes self opened
      ok (self2, live1)
    | 2 =>
      do
      let (live1, self2) ← circuit.Attempt.take_tests self a opened
      ok (self2, live1)
    | _ =>
      do
      let self2 ← circuit.Attempt.take_groups self opened
      ok (self2, true)
  let i ← self1.taken + 1#usize
  ok (live, { self1 with taken := i })

/-- [gyre::circuit::{gyre::circuit::Attempt}::ready]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Attempt.impl.ready
  (self : circuit.Attempt) : Result circuit.Ready := do
  let xi ← field.Shares.copy self.ready.xi
  let m ← field.Shares.copy self.ready.m
  let x ← field.Shares.copy self.ready.x
  let s ← field.Shares.copy self.ready.m2
  let s1 ← circuit.Attempt.digits self
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.ready.d
  ok { xi, m, m2 := s, x, e := s1, d := v }

/-- [gyre::circuit::{gyre::circuit::Keygen}::new]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Keygen.new (tape : field.Shares) : Result circuit.Keygen := do
  let s ← field.Shares.zeros 0#usize
  let s1 ← field.Shares.zeros 0#usize
  let s2 ← field.Shares.zeros 0#usize
  ok { taken := 0#usize, tape, bits := s, square := s1, trits := s2 }

/-- [gyre::circuit::{gyre::circuit::Keygen}::opens]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Keygen.opens (taken : Std.Usize) : Result Std.Usize := do
  if taken = 0#usize
  then let i ← circuit.KEY_BITS
       let i1 ← circuit.KEY_TRITS
       i + i1
  else circuit.KEY_TRITS

/-- [gyre::circuit::{gyre::circuit::Keygen}::ask]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Keygen.ask_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (s1 : field.Shares) (round : circuit.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares ×
    field.Shares × circuit.Round) circuit.Round)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done round)
  | some i =>
    let i1 ← circuit.KEY_BITS
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) s1 i
    let round1 ← circuit.Round.push round i3 i4 0#u32
    ok (cont (iter1, s, s1, round1))

/-- [gyre::circuit::{gyre::circuit::Keygen}::ask]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Keygen.ask_loop
  (iter : core.ops.range.Range Std.Usize) (s : field.Shares)
  (s1 : field.Shares) (round : circuit.Round) :
  Result circuit.Round
  := do
  loop
    (fun (iter1, s2, s3, round1) => circuit.Keygen.ask_loop.body iter1 s2 s3
      round1)
    (iter, s, s1, round)

/-- [gyre::circuit::{gyre::circuit::Keygen}::ask]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Keygen.ask (self : circuit.Keygen) : Result circuit.Round := do
  if self.taken = 0#usize
  then
    let v := self.tape
    let s := alloc.vec.Vec.deref v
    let i ← circuit.KEY_BITS
    let i1 ← circuit.KEY_TRITS
    circuit.squares s i i1
  else
    let i ← circuit.KEY_TRITS
    let round ← circuit.Round.with_room i
    let i1 ← circuit.KEY_TRITS
    circuit.Keygen.ask_loop { start := 0#usize, «end» := i1 } self.tape
      self.square round

/-- [gyre::circuit::{gyre::circuit::Keygen}::take]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Keygen.take
  (self : circuit.Keygen) (opened : Slice Std.U32) :
  Result (Bool × circuit.Keygen)
  := do
  let i ← self.taken + 1#usize
  let (v, s, first, made) ←
    if self.taken = 0#usize
    then
      do
      let v1 := self.tape
      let s1 := alloc.vec.Vec.deref v1
      let i1 ← circuit.KEY_BITS
      let i2 ← circuit.KEY_TRITS
      let i3 ← i1 + i2
      let i4 ← circuit.KEY_BITS
      let i5 ← circuit.KEY_TRITS
      let s2 ← circuit.products opened i4 s1 i3 i5
      let s3 := alloc.vec.Vec.deref v1
      let i6 ← circuit.KEY_BITS
      let made1 ← circuit.bits_of s3 opened i6 256#usize
      ok (v1, s2, true, made1)
    else
      do
      let v1 := self.tape
      let s1 := alloc.vec.Vec.deref v1
      let v2 := self.square
      let s2 := alloc.vec.Vec.deref v2
      let i1 ← circuit.KEY_BITS
      let made1 ← circuit.trits_of s1 i1 s2 opened 0#usize
      ok (v1, self.square, false, made1)
  match made with
  | none => ok (false, { self with taken := i, tape := v, square := s })
  | some values =>
    if first
    then
      ok (true,
        { self with taken := i, tape := v, bits := values, square := s })
    else
      ok (true,
        { self with taken := i, tape := v, square := s, trits := values })

/-- [gyre::circuit::{gyre::circuit::Keygen}::ready]: loop body 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Keygen.ready_loop0.body
  (self : circuit.Keygen) (iter : core.ops.range.Range Std.Usize)
  (rho : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    (circuit.Keygen × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, rho))
  | some j =>
    let v := self.bits
    let s := alloc.vec.Vec.deref v
    let i ← 16#usize * j
    let i1 ← circuit.number s i 16#usize
    let v1 ← alloc.vec.Vec.push rho i1
    ok (cont (iter1, v1))

/-- [gyre::circuit::{gyre::circuit::Keygen}::ready]: loop 0:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Keygen.ready_loop0
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Keygen)
  (rho : field.Shares) :
  Result (circuit.Keygen × field.Shares)
  := do
  loop
    (fun (iter1, rho1) => circuit.Keygen.ready_loop0.body self iter1 rho1)
    (iter, rho)

/-- [gyre::circuit::{gyre::circuit::Keygen}::ready]: loop body 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Keygen.ready_loop1.body
  (self : circuit.Keygen) (iter : core.ops.range.Range Std.Usize)
  (s1 : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    (circuit.Keygen × field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, s1))
  | some c =>
    let v := self.trits
    let s := alloc.vec.Vec.deref v
    let i ← circuit.small s c
    let v1 ← alloc.vec.Vec.push s1 i
    ok (cont (iter1, v1))

/-- [gyre::circuit::{gyre::circuit::Keygen}::ready]: loop 1:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Keygen.ready_loop1
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Keygen)
  (s1 : field.Shares) :
  Result (circuit.Keygen × field.Shares)
  := do
  loop
    (fun (iter1, s11) => circuit.Keygen.ready_loop1.body self iter1 s11)
    (iter, s1)

/-- [gyre::circuit::{gyre::circuit::Keygen}::ready]: loop body 2:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop_body]
def _root_.gyre.circuit.Keygen.ready_loop2.body
  (self : circuit.Keygen) (iter : core.ops.range.Range Std.Usize)
  (s2 : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s2)
  | some c =>
    let v := self.trits
    let s := alloc.vec.Vec.deref v
    let i ← circuit.N1 + c
    let i1 ← circuit.small s i
    let v1 ← alloc.vec.Vec.push s2 i1
    ok (cont (iter1, v1))

/-- [gyre::circuit::{gyre::circuit::Keygen}::ready]: loop 2:
    Source: 'gyre/src/circuit.rs' -/
@[rust_loop]
def _root_.gyre.circuit.Keygen.ready_loop2
  (iter : core.ops.range.Range Std.Usize) (self : circuit.Keygen)
  (s2 : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, s21) => circuit.Keygen.ready_loop2.body self iter1 s21)
    (iter, s2)

/-- [gyre::circuit::{gyre::circuit::Keygen}::ready]:
    Source: 'gyre/src/circuit.rs' -/
def _root_.gyre.circuit.Keygen.ready
  (self : circuit.Keygen) : Result circuit.FreshKey := do
  let rho ← field.Shares.with_room 16#usize
  let s1 ← field.Shares.with_room circuit.N1
  let s2 ← field.Shares.with_room circuit.N2
  let (self1, rho1) ←
    circuit.Keygen.ready_loop0 { start := 0#usize, «end» := 16#usize } self rho
  let (self2, s11) ←
    circuit.Keygen.ready_loop1 { start := 0#usize, «end» := circuit.N1 } self1
      s1
  let s21 ←
    circuit.Keygen.ready_loop2 { start := 0#usize, «end» := circuit.N2 } self2
      s2
  ok { rho := rho1, s1 := s11, s2 := s21 }

end gyre
