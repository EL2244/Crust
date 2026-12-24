-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Arith
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::pads::GATE]
    Source: 'graupel/core/src/pads.rs' -/
@[global_simps, irreducible] def _root_.graupel.pads.GATE : Std.Usize := 32#usize

/-- [graupel::pads::PAIR_KEY]
    Source: 'graupel/core/src/pads.rs' -/
@[global_simps, irreducible] def _root_.graupel.pads.PAIR_KEY : Std.Usize := 32#usize

/-- [graupel::pads::{graupel::pads::Pads}::new]: loop body 0:
    Source: 'graupel/core/src/pads.rs' -/
@[rust_loop_body]
def _root_.graupel.pads.Pads.new_loop.body
  (all : Slice Std.U8) (signers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some k =>
    let i ← Slice.index_usize signers k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let «at» ← pads.PAIR_KEY * i2
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) keys
    let i3 ← «at» + pads.PAIR_KEY
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) all { start := «at», «end» := i3 }
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let keys1 := deref_mut_back v1
    ok (cont (iter1, keys1))

/-- [graupel::pads::{graupel::pads::Pads}::new]: loop 0:
    Source: 'graupel/core/src/pads.rs' -/
@[rust_loop]
def _root_.graupel.pads.Pads.new_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U8)
  (signers : Slice Std.U8) (keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys1) => pads.Pads.new_loop.body all signers iter1 keys1)
    (iter, keys)

/-- [graupel::pads::{graupel::pads::Pads}::new]:
    Source: 'graupel/core/src/pads.rs' -/
def _root_.graupel.pads.Pads.new
  (all : Slice Std.U8) (signers : Slice Std.U8) (place : Std.Usize) :
  Result pads.Pads
  := do
  let i := Slice.len signers
  let i1 ← pads.PAIR_KEY * i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let keys ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := Slice.len signers
  let keys1 ←
    pads.Pads.new_loop { start := 0#usize, «end» := i2 } all signers keys
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 signers
  ok { signers := v1, place, keys := keys1 }

/-- [graupel::pads::{graupel::pads::Pads}::erase]:
    Source: 'graupel/core/src/pads.rs' -/
def _root_.graupel.pads.Pads.erase (self : pads.Pads) : Result pads.Pads := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let z := deref_mut_back v1
  ok { self with keys := z }

/-- [graupel::pads::{graupel::pads::Pads}::key]:
    Source: 'graupel/core/src/pads.rs' -/
def _root_.graupel.pads.Pads.key
  (self : pads.Pads) (other : Std.Usize) : Result (Slice Std.U8) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
  let i ← pads.PAIR_KEY * other
  let i1 ← other + 1#usize
  let i2 ← pads.PAIR_KEY * i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := i, «end» := i2 }

/-- [graupel::pads::{graupel::pads::Pads}::pair]:
    Source: 'graupel/core/src/pads.rs' -/
def _root_.graupel.pads.Pads.pair
  (self : pads.Pads) (other : Std.Usize) : Result (Std.U8 × Std.U8) := do
  if self.place < other
  then
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.signers self.place
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.signers other
    ok (i, i1)
  else
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.signers other
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.signers self.place
    ok (i, i1)

/-- [graupel::pads::{graupel::pads::Pads}::add_pair]:
    Source: 'graupel/core/src/pads.rs' -/
def _root_.graupel.pads.Pads.add_pair
  (self : pads.Pads) (other : Std.Usize) (step : Slice Std.U8)
  (view : Array Std.U8 64#usize) (attempt : Std.Usize)
  (source : Option (Array Std.U8 64#usize)) (values : Slice Std.U64)
  (modulus : Std.U64) :
  Result (Slice Std.U64)
  := do
  let (low, high) ← pads.Pads.pair self other
  let s ← pads.Pads.key self other
  let i := Slice.len values
  let pad ← hash.pad s step low high view attempt source i modulus
  if self.place < other
  then
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) pad
    let s1 := alloc.vec.Vec.deref v
    arith.add_all values s1 modulus
  else
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) pad
    let s1 := alloc.vec.Vec.deref v
    arith.sub_all values s1 modulus

/-- [graupel::pads::{graupel::pads::Pads}::add]: loop body 0:
    Source: 'graupel/core/src/pads.rs' -/
@[rust_loop_body]
def _root_.graupel.pads.Pads.add_loop.body
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (step : Slice Std.U8)
  (view : Array Std.U8 64#usize) (attempt : Std.Usize)
  (source : Option (Array Std.U8 64#usize)) (modulus : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some other =>
    if other != i
    then
      let values1 ←
        pads.Pads.add_pair { signers := v, place := i, keys := z } other step
          view attempt source values modulus
      ok (cont (iter1, values1))
    else ok (cont (iter1, values))

/-- [graupel::pads::{graupel::pads::Pads}::add]: loop 0:
    Source: 'graupel/core/src/pads.rs' -/
@[rust_loop]
def _root_.graupel.pads.Pads.add_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (step : Slice Std.U8) (view : Array Std.U8 64#usize) (attempt : Std.Usize)
  (source : Option (Array Std.U8 64#usize)) (values : Slice Std.U64)
  (modulus : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, values1) => pads.Pads.add_loop.body v i z step view attempt
      source modulus iter1 values1)
    (iter, values)

/-- [graupel::pads::{graupel::pads::Pads}::add]:
    Source: 'graupel/core/src/pads.rs' -/
def _root_.graupel.pads.Pads.add
  (self : pads.Pads) (step : Slice Std.U8) (view : Array Std.U8 64#usize)
  (attempt : Std.Usize) (source : Option (Array Std.U8 64#usize))
  (values : Slice Std.U64) (modulus : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := alloc.vec.Vec.len self.signers
  pads.Pads.add_loop { start := 0#usize, «end» := i } self.signers self.place
    self.keys step view attempt source values modulus

/-- [graupel::pads::{graupel::pads::Pads}::gate]:
    Source: 'graupel/core/src/pads.rs' -/
def _root_.graupel.pads.Pads.gate
  (self : pads.Pads) (other : Std.Usize) (view : Array Std.U8 64#usize)
  («to» : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let (low, high) ← pads.Pads.pair self other
  let s ← pads.Pads.key self other
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.signers «to»
  hash.view_key s low high view i

/-- [graupel::pads::{graupel::pads::Pads}::gate_key]: loop body 1:
    Source: 'graupel/core/src/pads.rs' -/
@[rust_loop_body]
def _root_.graupel.pads.Pads.gate_key_loop0_loop0.body
  (value : zeroize.Zeroizing (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (key1 : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key1)
  | some b =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) value
    let i ← Array.index_usize a b
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key1
    let i1 ← Array.index_usize a1 b
    let i2 ← lift (i1 ^^^ i)
    let a2 ← Array.update a1 b i2
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [graupel::pads::{graupel::pads::Pads}::gate_key]: loop 1:
    Source: 'graupel/core/src/pads.rs' -/
@[rust_loop]
def _root_.graupel.pads.Pads.gate_key_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (key1 : zeroize.Zeroizing (Array Std.U8 32#usize))
  (value : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, key2) => pads.Pads.gate_key_loop0_loop0.body value iter1 key2)
    (iter, key1)

/-- [graupel::pads::{graupel::pads::Pads}::gate_key]: loop body 0:
    Source: 'graupel/core/src/pads.rs' -/
@[rust_loop_body]
def _root_.graupel.pads.Pads.gate_key_loop0.body
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (view : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (key1 : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key1)
  | some other =>
    if other != i
    then
      let a ←
        pads.Pads.gate { signers := v, place := i, keys := z } other view i
      let value ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
      let key2 ←
        pads.Pads.gate_key_loop0_loop0 { start := 0#usize, «end» := pads.GATE }
          key1 value
      ok (cont (iter1, key2))
    else ok (cont (iter1, key1))

/-- [graupel::pads::{graupel::pads::Pads}::gate_key]: loop 0:
    Source: 'graupel/core/src/pads.rs' -/
@[rust_loop]
def _root_.graupel.pads.Pads.gate_key_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (view : Array Std.U8 64#usize)
  (key1 : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, key2) => pads.Pads.gate_key_loop0.body v i z view iter1 key2)
    (iter, key1)

/-- [graupel::pads::{graupel::pads::Pads}::gate_key]:
    Source: 'graupel/core/src/pads.rs' -/
def _root_.graupel.pads.Pads.gate_key
  (self : pads.Pads) (view : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let key1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i := alloc.vec.Vec.len self.signers
  pads.Pads.gate_key_loop0 { start := 0#usize, «end» := i } self.signers
    self.place self.keys view key1

end graupel
