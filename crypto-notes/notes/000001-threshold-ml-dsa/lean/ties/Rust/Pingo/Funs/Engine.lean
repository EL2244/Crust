-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.EngineCheck
import Rust.Pingo.Funs.EngineCircuit
import Rust.Pingo.Funs.EngineDraw
import Rust.Pingo.Funs.EngineExt
import Rust.Pingo.Funs.EngineRule
import Rust.Pingo.Funs.EngineSmall
import Rust.Pingo.Funs.Hash
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Stream
import Rust.Pingo.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::engine::{pingo::engine::Parts<'_0>}::of]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Parts.of (key1 : key.Key) : Result engine.Parts := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key1.group
  let s := alloc.vec.Vec.deref key1.set
  let s1 := alloc.vec.Vec.deref key1.pairs
  ok
    { d := g.d, set := s, place := key1.place, seeds := key1.seeds, pairs := s1
    }

/-- [pingo::engine::{pingo::engine::Parts<'_0>}::pad]: loop body 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Parts.pad_loop0_loop0.body
  (pad : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (message : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) pad i
    let i2 ← Slice.index_usize message i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update message i i3
    ok (cont (iter1, s))

/-- [pingo::engine::{pingo::engine::Parts<'_0>}::pad]: loop 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Parts.pad_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (message : Slice Std.U8)
  (pad : alloc.vec.Vec Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, message1) => engine.Parts.pad_loop0_loop0.body pad iter1
      message1)
    (iter, message)

/-- [pingo::engine::{pingo::engine::Parts<'_0>}::pad]: loop body 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Parts.pad_loop0.body
  (s : Slice Std.Usize) (i : Std.Usize) (s1 : Slice (Array Std.U8 32#usize))
  (label : Str) (input : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (message : Slice Std.U8) (pad : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    (alloc.vec.Vec Std.U8)) ((Slice Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (message, pad))
  | some l =>
    if l != i
    then
      let i1 ← Slice.index_usize s i
      let i2 ← 1#u64 <<< i1
      let i3 ← Slice.index_usize s l
      let i4 ← 1#u64 <<< i3
      let pair ← lift (i2 ||| i4)
      let a ← Slice.index_usize s1 l
      let s2 ← stream.one label a pair input
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pad)
      let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
      let pad1 := deref_mut_back s4
      let i5 := alloc.vec.Vec.len pad1
      let message1 ←
        engine.Parts.pad_loop0_loop0 { start := 0#usize, «end» := i5 } message
          pad1
      ok (cont (iter1, message1, pad1))
    else ok (cont (iter1, message, pad))

/-- [pingo::engine::{pingo::engine::Parts<'_0>}::pad]: loop 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Parts.pad_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : Slice (Array Std.U8 32#usize)) (label : Str) (input : Slice Std.U8)
  (message : Slice Std.U8) (pad : alloc.vec.Vec Std.U8) :
  Result ((Slice Std.U8) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, message1, pad1) => engine.Parts.pad_loop0.body s i s1 label
      input iter1 message1 pad1)
    (iter, message, pad)

/-- [pingo::engine::{pingo::engine::Parts<'_0>}::pad]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Parts.pad
  (self : engine.Parts) (label : Str) (input : Slice Std.U8)
  (message : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len message
  let pad ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 := Slice.len self.set
  let (message1, pad1) ←
    engine.Parts.pad_loop0 { start := 0#usize, «end» := i1 } self.set
      self.place self.pairs label input message pad
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) pad1
  ok message1

/-- [pingo::engine::chain]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.chain
  (r : Std.Usize) (before : Array Std.U8 64#usize) (reply : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × mldsa.keccak.Stream)
  := do
  let a ← hash.number r
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice before)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, reply ]))
  let coins ← hash.xof (Rust.toStr "pingo/coin-chain") s2
  let g := Array.repeat 64#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut g)
  let (coins1, s4) ← mldsa.keccak.Stream.squeeze coins s3
  let g1 := to_slice_mut_back s4
  ok (g1, coins1)

/-- [pingo::engine::element]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.element
  (s : mldsa.keccak.Stream) :
  Result (engine.ext.Ext × mldsa.keccak.Stream)
  := do
  let b := Array.repeat 32#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let b1 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice b1)
  let e ← engine.ext.Ext.decode s4
  ok (e, s2)

/-- [pingo::engine::levels]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.levels
  (row : params.Row) (layout : engine.Layout) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← engine.circuit.products row
  let i1 ← engine.Layout.count layout
  let i2 ← i * i1
  let i3 ← i2 + 1#usize
  engine.check.plan i3

/-- [pingo::engine::message_bits]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.message_bits
  (row : params.Row) (layout : engine.Layout) (r : Std.Usize) :
  Result Std.Usize
  := do
  let plan ← engine.levels row layout
  if r <= engine.circuit.ROUNDS
  then
    let i ← engine.circuit.outputs row r
    let i1 ← engine.Layout.count layout
    i * i1
  else
    let i := alloc.vec.Vec.len plan
    let i1 ← engine.circuit.ROUNDS + i
    if r <= i1
    then
      let i2 ← r - engine.circuit.ROUNDS
      let i3 ← i2 - 1#usize
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          plan i3
      let i5 ← 2#usize * i4
      let i6 ← i5 - 2#usize
      256#usize * i6
    else ok 256#usize

/-- [pingo::engine::fits]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.fits (bytes : Slice Std.U8) (bits : Std.Usize) : Result Bool := do
  let i := Slice.len bytes
  let i1 ← core.num.Usize.div_ceil bits 8#usize
  if i = i1
  then
    let b ← core.num.Usize.is_multiple_of bits 8#usize
    if b
    then ok true
    else
      let i2 ← bits / 8#usize
      let i3 ← Slice.index_usize bytes i2
      let i4 ← bits % 8#usize
      let i5 ← i3 >>> i4
      ok (i5 = 0#u8)
  else ok false

/-- [pingo::engine::masked]: loop body 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.masked_loop0_loop0.body
  (shown : Slice (alloc.vec.Vec Std.U64)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← Slice.index_usize shown l
    let i ← k / 64#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i2 ← k % 64#usize
    let i3 ← i1 >>> i2
    let i4 ← lift (UScalar.cast .U16 i3)
    let i5 ← lift (i4 &&& 1#u16)
    let i6 ← i5 <<< l
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        out k
    let i8 ← lift (i7 ||| i6)
    let out1 := index_mut_back i8
    ok (cont (iter1, out1))

/-- [pingo::engine::masked]: loop 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.masked_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (shown : Slice (alloc.vec.Vec Std.U64)) (out : alloc.vec.Vec Std.U16)
  (l : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => engine.masked_loop0_loop0.body shown l iter1 out1)
    (iter, out)

/-- [pingo::engine::masked]: loop body 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.masked_loop0.body
  (shown : Slice (alloc.vec.Vec Std.U64)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let out1 ←
      engine.masked_loop0_loop0 { start := 0#usize, «end» := count } shown out
        l
    ok (cont (iter1, out1))

/-- [pingo::engine::masked]: loop 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.masked_loop0
  (iter : core.ops.range.Range Std.Usize)
  (shown : Slice (alloc.vec.Vec Std.U64)) (count : Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => engine.masked_loop0.body shown count iter1 out1)
    (iter, out)

/-- [pingo::engine::masked]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.masked
  (shown : Slice (alloc.vec.Vec Std.U64)) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU16 0#u16 count
  engine.masked_loop0 { start := 0#usize, «end» := params.SCORE_BITS } shown
    count out

/-- [pingo::engine::{pingo::engine::Engine}::view]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.view
  (self : engine.Engine) : Result (Array Std.U8 64#usize) := do
  ok self.g

/-- [pingo::engine::{pingo::engine::Engine}::holds]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.holds
  (self : engine.Engine) (_rule : Std.U32) : Result Bool := do
  ok true

/-- [pingo::engine::{pingo::engine::Engine}::hide]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.hide
  (self : engine.Engine) (p : engine.Parts) (message : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← engine.Engine.holds self engine.rule.PADS
  let (self1, message1) ←
    if b
    then
      do
      let a ← hash.number self.round
      let s ← lift (Array.to_slice a)
      let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let a1 ← engine.Engine.view self
      let s1 ← lift (Array.to_slice a1)
      let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s1
      let s2 := alloc.vec.Vec.deref input1
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut message)
      let s4 ← engine.Parts.pad p (Rust.toStr "pingo/coin-pad") s2 s3
      let message2 := deref_mut_back s4
      ok (self, message2)
    else ok (self, message)
  let bits ← engine.message_bits p.d.row self1.layout self1.round
  let b1 ← core.num.Usize.is_multiple_of bits 8#usize
  let message2 ←
    if b1
    then ok message1
    else
      do
      let i ← bits % 8#usize
      let i1 ← 1#u8 <<< i
      let i2 ← i1 - 1#u8
      let i3 ← bits / 8#usize
      let (i4, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          message1 i3
      let i5 ← lift (i4 &&& i2)
      ok (index_mut_back i5)
  let s := alloc.vec.Vec.deref message2
  ct.open_slice core.marker.CopyU8 s
  ok message2

/-- [pingo::engine::{pingo::engine::Engine}::send_circuit]: loop body 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.send_circuit_loop0_loop0.body
  (v : alloc.vec.Vec (engine.small.Wire × engine.small.Wire))
  (iter : core.ops.range.Range Std.Usize) (term : engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.small.Wire)
    engine.small.Wire)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done term)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (engine.small.Wire × engine.small.Wire)) v t
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (engine.small.Wire × engine.small.Wire)) v t
    let term1 ← engine.small.Wire.add_product term w w1
    ok (cont (iter1, term1))

/-- [pingo::engine::{pingo::engine::Engine}::send_circuit]: loop 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.send_circuit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (engine.small.Wire × engine.small.Wire))
  (term : engine.small.Wire) :
  Result engine.small.Wire
  := do
  loop
    (fun (iter1, term1) => engine.Engine.send_circuit_loop0_loop0.body v iter1
      term1)
    (iter, term)

/-- [pingo::engine::{pingo::engine::Engine}::send_circuit]: loop body 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.send_circuit_loop0.body
  (p : engine.draw.Planes) (count : Std.Usize) (weight : Std.U8)
  (width : Std.Usize)
  (iter : alloc.vec.into_iter.IntoIter engine.circuit.Output) (i : Std.Usize)
  (bits : Std.Usize) (words : alloc.vec.Vec Std.U64)
  (waiting : alloc.vec.Vec (engine.circuit.Output × engine.small.Wire)) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter engine.circuit.Output) ×
    Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    (engine.circuit.Output × engine.small.Wire))) (Std.Usize × Std.Usize ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec (engine.circuit.Output ×
    engine.small.Wire))))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done (i, bits, words, waiting))
  | some output =>
    let mask ← engine.small.Wire.zero width
    let b := core.option.Option.is_some output.out
    let (i1, mask1) ←
      if b
      then
        do
        let mask2 ← engine.draw.Planes.wire p i width
        let i2 ← i + width
        ok (i2, mask2)
      else ok (i, mask)
    let term ← engine.small.Wire.plus output.linear mask1
    let i2 := alloc.vec.Vec.len output.products
    let term1 ←
      engine.Engine.send_circuit_loop0_loop0 { start := 0#usize, «end» := i2 }
        output.products term
    let sent ← engine.small.Wire.bit_times term1 weight
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut words)
    let s1 := alloc.vec.Vec.deref sent
    let s2 ← engine.small.put_bits s bits s1 count
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) sent
    let bits1 ← bits + count
    let waiting1 ← alloc.vec.Vec.push waiting (output, mask1)
    let words1 := deref_mut_back s2
    ok (cont (iter1, i1, bits1, words1, waiting1))

/-- [pingo::engine::{pingo::engine::Engine}::send_circuit]: loop 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.send_circuit_loop0
  (iter : alloc.vec.into_iter.IntoIter engine.circuit.Output)
  (p : engine.draw.Planes) (i : Std.Usize) (count : Std.Usize)
  (weight : Std.U8) (width : Std.Usize) (bits : Std.Usize)
  (words : alloc.vec.Vec Std.U64)
  (waiting : alloc.vec.Vec (engine.circuit.Output × engine.small.Wire)) :
  Result (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec
    (engine.circuit.Output × engine.small.Wire)))
  := do
  loop
    (fun (iter1, i1, bits1, words1, waiting1) =>
      engine.Engine.send_circuit_loop0.body p count weight width iter1 i1 bits1
      words1 waiting1)
    (iter, i, bits, words, waiting)

/-- [pingo::engine::{pingo::engine::Engine}::send_circuit]: loop body 2:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.send_circuit_loop1.body
  (words : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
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
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) words
        i1
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 >>> i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i
    let i6 ← lift (UScalar.cast .U8 i5)
    let out1 := index_mut_back i6
    ok (cont (iter1, out1))

/-- [pingo::engine::{pingo::engine::Engine}::send_circuit]: loop 2:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.send_circuit_loop1
  (iter : core.ops.range.Range Std.Usize) (words : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.Engine.send_circuit_loop1.body words iter1
      out1)
    (iter, out)

/-- [pingo::engine::{pingo::engine::Engine}::send_circuit]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.send_circuit
  (self : engine.Engine) (p : engine.Parts) (circuit : engine.circuit.Circuit)
  (lines : alloc.vec.Vec engine.check.Line) :
  Result (engine.Engine × (alloc.vec.Vec Std.U8))
  := do
  let count ← engine.Layout.count self.layout
  let i := Slice.len p.set
  let weight ← engine.small.lagrange i p.place
  let width ← core.num.Usize.div_ceil count 64#usize
  let i1 ← engine.message_bits p.d.row self.layout self.round
  let i2 ← core.num.Usize.div_ceil i1 64#usize
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let (v, circuit1) ← engine.circuit.Circuit.round circuit self.round
  let iter ← alloc.vec.IntoIteratorVec.into_iter v
  let (i3, bits, words1, waiting) ←
    engine.Engine.send_circuit_loop0 iter self.drawn self.at count weight width
      0#usize words (alloc.vec.Vec.new (engine.circuit.Output ×
      engine.small.Wire))
  let i4 ← core.num.Usize.div_ceil bits 8#usize
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
  let i5 := alloc.vec.Vec.len out
  let out1 ←
    engine.Engine.send_circuit_loop1 { start := 0#usize, «end» := i5 } words1
      out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) words1
  let out2 ← engine.Engine.hide { self with «at» := i3 } p out1
  ok
    ({
       self
         with
         «at» := i3, stage := (engine.Stage.Circuit circuit1 waiting lines)
     }, out2)

/-- [pingo::engine::{pingo::engine::Engine}::new]: loop body 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.new_loop0.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize) (rows : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some r =>
    let i ← engine.circuit.outputs row r
    let rows1 ← rows + i
    ok (cont (iter1, rows1))

/-- [pingo::engine::{pingo::engine::Engine}::new]: loop 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.new_loop0
  (iter : core.ops.range.Range Std.Usize) (row : params.Row) (rows : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (iter1, rows1) => engine.Engine.new_loop0.body row iter1 rows1)
    (iter, rows)

/-- [pingo::engine::{pingo::engine::Engine}::new]: loop body 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.new_loop1.body
  (plan : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (elements : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done elements)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        plan i
    let i2 ← 2#usize * i1
    let i3 ← i2 - 2#usize
    let elements1 ← elements + i3
    ok (cont (iter1, elements1))

/-- [pingo::engine::{pingo::engine::Engine}::new]: loop 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.new_loop1
  (iter : core.ops.range.Range Std.Usize) (elements : Std.Usize)
  (plan : alloc.vec.Vec Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, elements1) => engine.Engine.new_loop1.body plan iter1
      elements1)
    (iter, elements)

/-- [pingo::engine::{pingo::engine::Engine}::new]: loop body 2:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.new_loop2.body
  (width : Std.Usize) (drawn : engine.draw.Planes)
  (iter : core.ops.range.Range Std.Usize)
  (fair : alloc.vec.Vec engine.small.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.small.Wire)) (alloc.vec.Vec engine.small.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fair)
  | some i =>
    let i1 ← i * width
    let w ← engine.draw.Planes.wire drawn i1 width
    let fair1 ← alloc.vec.Vec.push fair w
    ok (cont (iter1, fair1))

/-- [pingo::engine::{pingo::engine::Engine}::new]: loop 2:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.new_loop2
  (iter : core.ops.range.Range Std.Usize) (width : Std.Usize)
  (drawn : engine.draw.Planes) (fair : alloc.vec.Vec engine.small.Wire) :
  Result (alloc.vec.Vec engine.small.Wire)
  := do
  loop
    (fun (iter1, fair1) => engine.Engine.new_loop2.body width drawn iter1
      fair1)
    (iter, fair)

/-- [pingo::engine::{pingo::engine::Engine}::new]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.new
  (p : engine.Parts) (pid : Array Std.U8 64#usize) (layout : engine.Layout) :
  Result (engine.Engine × engine.circuit.Circuit)
  := do
  let i ← engine.Layout.count layout
  let width ← core.num.Usize.div_ceil i 64#usize
  let order ← engine.draw.Order.new p
  let rows ← engine.circuit.fair p.d.row
  let plan ← engine.levels p.d.row layout
  let i1 ← engine.circuit.ROUNDS + 1#usize
  let rows1 ←
    engine.Engine.new_loop0 { start := 1#usize, «end» := i1 } p.d.row rows
  let i2 := alloc.vec.Vec.len plan
  let elements ←
    engine.Engine.new_loop1 { start := 0#usize, «end» := i2 } 1#usize plan
  let i3 ← rows1 - params.SCORE_BITS
  let i4 ← i3 * width
  let i5 ← 4#usize * elements
  let words ← i4 + i5
  let s ← lift (Array.to_slice pid)
  let drawn ← engine.draw.Planes.draw p order (Rust.toStr "pingo/coin-draw") s words
  let i6 ← engine.circuit.fair p.d.row
  let fair := alloc.vec.Vec.with_capacity engine.small.Wire i6
  let i7 ← engine.circuit.fair p.d.row
  let fair1 ←
    engine.Engine.new_loop2 { start := 0#usize, «end» := i7 } width drawn fair
  let i8 := alloc.vec.Vec.len fair1
  let «at» ← i8 * width
  let i9 ← lift (UScalar.cast .Usize p.d.far)
  let i10 ← i9 / 256#usize
  let v ← engine.draw.masks p order pid layout
  let circuit ← engine.circuit.Circuit.new p.d.row i10 width fair1 v
  ok
    ({
       layout,
       order,
       drawn,
       «at»,
       round := 1#usize,
       g := pid,
       masked := (alloc.vec.Vec.new Std.U16),
       stage := engine.Stage.Spent
     }, circuit)

/-- [pingo::engine::{pingo::engine::Engine}::start]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.start
  (key1 : key.Key) (pid : Array Std.U8 64#usize) (layout : engine.Layout) :
  Result (engine.Engine × (alloc.vec.Vec Std.U8))
  := do
  let p ← engine.Parts.of key1
  let (e, circuit) ← engine.Engine.new p pid layout
  engine.Engine.send_circuit e p circuit (alloc.vec.Vec.new engine.check.Line)

/-- [pingo::engine::{pingo::engine::Engine}::advance]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.advance
  (self : engine.Engine) (rule : Std.U32) (reply : Slice Std.U8) :
  Result (mldsa.keccak.Stream × engine.Engine)
  := do
  let b ← engine.Engine.holds self rule
  let i ← if b
          then ok (Slice.len reply)
          else ok 0#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) reply { «end» := i }
  let (g, coins) ← engine.chain self.round self.g s
  let i1 ← self.round + 1#usize
  ok (coins, { self with round := i1, g })

/-- [pingo::engine::{pingo::engine::Engine}::send_verdict]: loop body 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.send_verdict_loop.body
  (l : engine.Layout) (o : engine.draw.Order) (p : engine.draw.Planes)
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U16) (s : engine.Stage) (d : params.Derived)
  (s1 : Slice Std.Usize) (i2 : Std.Usize) (s2 : seeds.Seeds)
  (s3 : Slice (Array Std.U8 32#usize)) (error : engine.ext.Ext)
  (blinds : engine.draw.Planes) (weight : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (own : engine.ext.Ext)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.ext.Ext ×
    (alloc.vec.Vec Std.U8)) (engine.ext.Ext × (alloc.vec.Vec Std.U8)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (own, out))
  | some v1 =>
    let b ←
      engine.Engine.holds
        {
          layout := l,
          order := o,
          drawn := p,
          «at» := i,
          round := i1,
          g := a,
          masked := v,
          stage := s
        } engine.rule.BLIND_TARGET
    let i3 ← if b
             then 4#usize * v1
             else ok 0#usize
    let blind ← engine.draw.Planes.element blinds i3
    let b1 ←
      engine.Engine.holds
        {
          layout := l,
          order := o,
          drawn := p,
          «at» := i,
          round := i1,
          g := a,
          masked := v,
          stage := s
        } engine.rule.BLIND
    let blind1 ← if b1
                 then ok blind
                 else engine.ext.Ext.small 1#u8
    let message := alloc.vec.Vec.with_capacity Std.U8 32#usize
    let s4 ← lift (Array.to_slice a)
    let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
    let e ← engine.ext.Ext.times blind1 error
    let e1 ← engine.ext.Ext.scale e weight
    let message1 ← engine.ext.Ext.encode e1 message
    let b2 ←
      engine.Engine.holds
        {
          layout := l,
          order := o,
          drawn := p,
          «at» := i,
          round := i1,
          g := a,
          masked := v,
          stage := s
        } engine.rule.PAD_TARGET
    if b2
    then
      let a1 ← hash.number v1
      let s5 ← lift (Array.to_slice a1)
      let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s5
      let s6 := alloc.vec.Vec.deref input1
      let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut message1)
      let s8 ←
        engine.Parts.pad
          { d, set := s1, place := i2, seeds := s2, pairs := s3 } (Rust.toStr
          "pingo/coin-verdict") s6 s7
      let (own1, out1, message2) ←
        if v1 = i2
        then
          do
          let message3 := deref_mut_back s8
          let s9 := alloc.vec.Vec.deref message3
          let own2 ← engine.ext.Ext.decode s9
          ok (own2, out, message3)
        else
          do
          let message3 := deref_mut_back s8
          let s9 := alloc.vec.Vec.deref message3
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s9
          ok (own, out2, message3)
      let _ ← engine.ext.Ext.Insts.ZeroizeZeroize.zeroize blind1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) message2
      ok (cont (iter1, own1, out1))
    else
      let a1 ← hash.number 0#usize
      let s5 ← lift (Array.to_slice a1)
      let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s5
      let s6 := alloc.vec.Vec.deref input1
      let (s7, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut message1)
      let s8 ←
        engine.Parts.pad
          { d, set := s1, place := i2, seeds := s2, pairs := s3 } (Rust.toStr
          "pingo/coin-verdict") s6 s7
      let (own1, out1, message2) ←
        if v1 = i2
        then
          do
          let message3 := deref_mut_back s8
          let s9 := alloc.vec.Vec.deref message3
          let own2 ← engine.ext.Ext.decode s9
          ok (own2, out, message3)
        else
          do
          let message3 := deref_mut_back s8
          let s9 := alloc.vec.Vec.deref message3
          let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s9
          ok (own, out2, message3)
      let _ ← engine.ext.Ext.Insts.ZeroizeZeroize.zeroize blind1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) message2
      ok (cont (iter1, own1, out1))

/-- [pingo::engine::{pingo::engine::Engine}::send_verdict]: loop 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.send_verdict_loop
  (iter : core.ops.range.Range Std.Usize) (l : engine.Layout)
  (o : engine.draw.Order) (p : engine.draw.Planes) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U16)
  (s : engine.Stage) (d : params.Derived) (s1 : Slice Std.Usize)
  (i2 : Std.Usize) (s2 : seeds.Seeds) (s3 : Slice (Array Std.U8 32#usize))
  (error : engine.ext.Ext) (blinds : engine.draw.Planes) (weight : Std.U8)
  (own : engine.ext.Ext) (out : alloc.vec.Vec Std.U8) :
  Result (engine.ext.Ext × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, own1, out1) => engine.Engine.send_verdict_loop.body l o p i i1
      a v s d s1 i2 s2 s3 error blinds weight iter1 own1 out1)
    (iter, own, out)

/-- [pingo::engine::{pingo::engine::Engine}::send_verdict]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.send_verdict
  (self : engine.Engine) (p : engine.Parts) (error : engine.ext.Ext) :
  Result (engine.ext.Ext × (alloc.vec.Vec Std.U8))
  := do
  let t := Slice.len p.set
  let s ← lift (Array.to_slice self.g)
  let i ← 4#usize * t
  let blinds ←
    engine.draw.Planes.draw p self.order (Rust.toStr "pingo/coin-blind") s i
  let weight ← engine.small.lagrange t p.place
  let i1 ← 32#usize * t
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let (own, out1) ←
    engine.Engine.send_verdict_loop { start := 0#usize, «end» := t }
      self.layout self.order self.drawn self.at self.round self.g self.masked
      self.stage p.d p.set p.place p.seeds p.pairs error blinds weight
      engine.ext.Ext.ZERO out
  let s1 := alloc.vec.Vec.deref out1
  ct.open_slice core.marker.CopyU8 s1
  ok (own, out1)

/-- [pingo::engine::{pingo::engine::Engine}::send_check]: loop body 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.send_check_loop.body
  (p : engine.draw.Planes) (i : Std.Usize) (weight : Std.U8)
  (values : alloc.vec.Vec engine.ext.Ext)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.ext.Ext) values m
    let i1 ← 4#usize * m
    let i2 ← i + i1
    let e1 ← engine.draw.Planes.element p i2
    let e2 ← engine.ext.Ext.plus e e1
    let e3 ← engine.ext.Ext.scale e2 weight
    let out1 ← engine.ext.Ext.encode e3 out
    ok (cont (iter1, out1))

/-- [pingo::engine::{pingo::engine::Engine}::send_check]: loop 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.send_check_loop
  (iter : core.ops.range.Range Std.Usize) (p : engine.draw.Planes)
  (i : Std.Usize) (weight : Std.U8) (out : alloc.vec.Vec Std.U8)
  (values : alloc.vec.Vec engine.ext.Ext) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => engine.Engine.send_check_loop.body p i weight values
      iter1 out1)
    (iter, out)

/-- [pingo::engine::{pingo::engine::Engine}::send_check]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.send_check
  (self : engine.Engine) (p : engine.Parts) (claim : engine.check.Claim) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let plan ← engine.levels p.d.row self.layout
  let i ← self.round - engine.circuit.ROUNDS
  let level ← i - 1#usize
  let i1 := Slice.len p.set
  let weight ← engine.small.lagrange i1 p.place
  let i2 ← 32#usize * 14#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := alloc.vec.Vec.len plan
  if level < i3
  then
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        plan level
    let i5 := alloc.vec.Vec.len plan
    let i6 ← i5 - level
    let i7 ← i6 - 1#usize
    let i8 ← 3#usize * i7
    let i9 ← 1#usize <<< i8
    let values ← engine.check.Claim.values claim i4 i9
    let i10 := alloc.vec.Vec.len values
    let out1 ←
      engine.Engine.send_check_loop { start := 0#usize, «end» := i10 }
        self.drawn self.at weight out values
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        engine.ext.Ext.Insts.ZeroizeZeroize values
    engine.Engine.hide self p out1
  else
    let e ← engine.check.Claim.left claim
    let e1 ← engine.ext.Ext.scale e weight
    let out1 ← engine.ext.Ext.encode e1 out
    engine.Engine.hide self p out1

/-- [pingo::engine::{pingo::engine::Engine}::take]: loop body 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.take_loop0.body
  (l : engine.Layout) (o : engine.draw.Order) (p : engine.draw.Planes)
  (i : Std.Usize) (r : Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U16) (s : engine.Stage) (reply : Slice Std.U8)
  (count : Std.Usize)
  (iter : alloc.vec.into_iter.IntoIter (engine.circuit.Output ×
  engine.small.Wire)) (circuit : engine.circuit.Circuit)
  (lines : alloc.vec.Vec engine.check.Line) (bits : Std.Usize) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter (engine.circuit.Output ×
    engine.small.Wire)) × engine.circuit.Circuit × (alloc.vec.Vec
    engine.check.Line) × Std.Usize) (engine.circuit.Circuit × (alloc.vec.Vec
    engine.check.Line)))
  := do
  let (o1, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o1 with
  | none => ok (done (circuit, lines))
  | some p1 =>
    let (output, shown) := p1
    let e ← engine.small.take_bits reply bits count
    let bits1 ← bits + count
    let s1 := alloc.vec.Vec.deref e
    let shown1 ← engine.small.Wire.add_bits shown s1
    let w ← engine.small.Wire.plus output.linear shown1
    let b := core.option.Option.is_some output.out
    let (lines1, iter2) ←
      if b
      then
        do
        let lines2 ←
          alloc.vec.Vec.push lines ({ products := output.products, rest := w }
            : engine.check.Line)
        ok (lines2, iter1)
      else
        do
        let b1 ←
          engine.Engine.holds
            {
              layout := l,
              order := o,
              drawn := p,
              «at» := i,
              round := r,
              g := a,
              masked := v,
              stage := s
            } engine.rule.OPEN_OUTPUTS
        let v1 ←
          if b1
          then
            alloc.vec.Vec.push lines
              ({ products := output.products, rest := w } : engine.check.Line)
          else ok lines
        ok (v1, iter1)
    match output.out with
    | none =>
      let v1 ← alloc.vec.Vec.push circuit.shown e
      ok (cont (iter2, { circuit with shown := v1 }, lines1, bits1))
    | some wire1 =>
      let circuit1 ← engine.circuit.Circuit.set circuit wire1 shown1
      ok (cont (iter2, circuit1, lines1, bits1))

/-- [pingo::engine::{pingo::engine::Engine}::take]: loop 0:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.take_loop0
  (iter : alloc.vec.into_iter.IntoIter (engine.circuit.Output ×
  engine.small.Wire)) (l : engine.Layout) (o : engine.draw.Order)
  (p : engine.draw.Planes) (i : Std.Usize) (r : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U16) (s : engine.Stage)
  (reply : Slice Std.U8) (count : Std.Usize) (circuit : engine.circuit.Circuit)
  (lines : alloc.vec.Vec engine.check.Line) (bits : Std.Usize) :
  Result (engine.circuit.Circuit × (alloc.vec.Vec engine.check.Line))
  := do
  loop
    (fun (iter1, circuit1, lines1, bits1) => engine.Engine.take_loop0.body l o
      p i r a v s reply count iter1 circuit1 lines1 bits1)
    (iter, circuit, lines, bits)

/-- [pingo::engine::{pingo::engine::Engine}::take]: loop body 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.take_loop1.body
  (plan : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (last : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        plan i
    let i2 ← 2#usize * i1
    let i3 ← i2 - 2#usize
    let i4 ← 4#usize * i3
    let last1 ← last + i4
    ok (cont (iter1, last1))

/-- [pingo::engine::{pingo::engine::Engine}::take]: loop 1:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.take_loop1
  (iter : core.ops.range.Range Std.Usize) (plan : alloc.vec.Vec Std.Usize)
  (last : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, last1) => engine.Engine.take_loop1.body plan iter1 last1)
    (iter, last)

/-- [pingo::engine::{pingo::engine::Engine}::take]: loop body 2:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.take_loop2.body
  (self : engine.Engine) (reply : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (shown : alloc.vec.Vec engine.ext.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.ext.Ext)) (engine.Engine × (alloc.vec.Vec engine.ext.Ext)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, shown))
  | some m =>
    let i ← 32#usize * m
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
        { start := i }
    let e ← engine.ext.Ext.decode s
    let i1 ← 4#usize * m
    let i2 ← self.at + i1
    let e1 ← engine.draw.Planes.element self.drawn i2
    let e2 ← engine.ext.Ext.plus e e1
    let shown1 ← alloc.vec.Vec.push shown e2
    ok (cont (iter1, shown1))

/-- [pingo::engine::{pingo::engine::Engine}::take]: loop 2:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.take_loop2
  (iter : core.ops.range.Range Std.Usize) (self : engine.Engine)
  (reply : Slice Std.U8) (shown : alloc.vec.Vec engine.ext.Ext) :
  Result (engine.Engine × (alloc.vec.Vec engine.ext.Ext))
  := do
  loop
    (fun (iter1, shown1) => engine.Engine.take_loop2.body self reply iter1
      shown1)
    (iter, shown)

/-- [pingo::engine::{pingo::engine::Engine}::take]: loop body 3:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop_body]
def _root_.pingo.engine.Engine.take_loop3.body
  (iter : core.ops.range.Range Std.Usize) (gap : engine.ext.Ext)
  (differs : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.ext.Ext ×
    Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differs)
  | some c =>
    let i ← Array.index_usize gap c
    let differs1 ← lift (differs ||| i)
    ok (cont (iter1, gap, differs1))

/-- [pingo::engine::{pingo::engine::Engine}::take]: loop 3:
    Source: 'glaze/shared/src/engine.rs' -/
@[rust_loop]
def _root_.pingo.engine.Engine.take_loop3
  (iter : core.ops.range.Range Std.Usize) (gap : engine.ext.Ext)
  (differs : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, gap1, differs1) => engine.Engine.take_loop3.body iter1 gap1
      differs1)
    (iter, gap, differs)

/-- [pingo::engine::{pingo::engine::Engine}::take]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.take
  (self : engine.Engine) (p : engine.Parts) (reply : Slice Std.U8) :
  Result (core.result.Result engine.Next Abort)
  := do
  let count ← engine.Layout.count self.layout
  let i ← engine.message_bits p.d.row self.layout self.round
  let b ← engine.fits reply i
  if b
  then
    let plan ← engine.levels p.d.row self.layout
    let (s, s1) := core.mem.replace self.stage engine.Stage.Spent
    match s with
    | engine.Stage.Circuit circuit waiting lines =>
      let iter ← alloc.vec.IntoIteratorVec.into_iter waiting
      let (circuit1, lines1) ←
        engine.Engine.take_loop0 iter self.layout self.order self.drawn 
          self.at self.round self.g self.masked s1 reply count circuit lines
          0#usize
      let (coins, self1) ←
        engine.Engine.advance { self with stage := s1 } engine.rule.WEIGHTS
          reply
      if self.round < engine.circuit.ROUNDS
      then
        let (next, out) ← engine.Engine.send_circuit self1 p circuit1 lines1
        ok (core.result.Result.Ok (engine.Next.Send next out))
      else
        let s2 := alloc.vec.Vec.deref circuit1.shown
        let v ← engine.masked s2 count
        let i1 := alloc.vec.Vec.len plan
        let last ←
          engine.Engine.take_loop1 { start := 0#usize, «end» := i1 } plan
            self1.at
        let b1 ←
          engine.Engine.holds { self1 with masked := v } engine.rule.LAST_MASK
        let last1 ←
          if b1
          then engine.draw.Planes.element self1.drawn last
          else ok engine.ext.Ext.ZERO
        let s3 := alloc.vec.Vec.deref lines1
        let (r, _) ← engine.check.Claim.batch s3 count coins last1
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let out ← engine.Engine.send_check { self1 with masked := v } p val
          ok (core.result.Result.Ok (engine.Next.Send
            { self1 with masked := v, stage := (engine.Stage.Check val) } out))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            engine.Next (core.convert.FromSame Abort) residual
    | engine.Stage.Check claim =>
      let (s2, self1) ←
        engine.Engine.advance { self with stage := s1 } engine.rule.COINS reply
      let (coin1, _) ← engine.element s2
      let i1 ← self.round - engine.circuit.ROUNDS
      let level ← i1 - 1#usize
      let i2 := alloc.vec.Vec.len plan
      if level < i2
      then
        let b1 ← engine.Engine.holds self1 engine.rule.HASHED_COIN
        let coin2 ← if b1
                    then ok coin1
                    else engine.ext.Ext.small 14#u8
        let b2 ← engine.ext.Ext.is_node coin2
        if b2
        then ok (core.result.Result.Err Abort.Test)
        else
          let i3 := Slice.len reply
          let i4 ← i3 / 32#usize
          let shown := alloc.vec.Vec.with_capacity engine.ext.Ext i4
          let i5 := Slice.len reply
          let i6 ← i5 / 32#usize
          let (self2, shown1) ←
            engine.Engine.take_loop2 { start := 0#usize, «end» := i6 } self1
              reply shown
          let i7 := alloc.vec.Vec.len shown1
          let i8 ← 4#usize * i7
          let i9 ← self2.at + i8
          let i10 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) plan level
          let i11 := alloc.vec.Vec.len plan
          let i12 ← i11 - level
          let i13 ← i12 - 1#usize
          let i14 ← 3#usize * i13
          let i15 ← 1#usize <<< i14
          let s3 := alloc.vec.Vec.deref shown1
          let next ← engine.check.Claim.fold claim i10 i15 s3 coin2
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
              engine.ext.Ext.Insts.ZeroizeZeroize shown1
          let cf ← core.result.Result.Insts.CoreOpsTry.branch next
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let out ← engine.Engine.send_check { self2 with «at» := i9 } p val
            ok (core.result.Result.Ok (engine.Next.Send
              { self2 with «at» := i9, stage := (engine.Stage.Check val) }
              out))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              engine.Next (core.convert.FromSame Abort) residual
      else
        let e ← engine.ext.Ext.decode reply
        let error ← engine.check.Claim.error claim e coin1
        let (own, out) ← engine.Engine.send_verdict self1 p error
        let _ ← engine.ext.Ext.Insts.ZeroizeZeroize.zeroize error
        let z ← zeroize.Zeroizing.new engine.ext.Ext.Insts.ZeroizeZeroize own
        ok (core.result.Result.Ok (engine.Next.Send
          { self1 with stage := (engine.Stage.Verdict z) } out))
    | engine.Stage.Verdict own =>
      let e ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          engine.ext.Ext.Insts.ZeroizeZeroize own
      let e1 ← engine.ext.Ext.decode reply
      let gap ← engine.ext.Ext.plus e e1
      let differs ←
        engine.Engine.take_loop3 { start := 0#usize, «end» := 8#usize } gap
          0#u32
      let i1 ← core.hint.black_box differs
      let b1 ← ct.open core.core.marker.CopyBool (i1 != 0#u32)
      if b1
      then ok (core.result.Result.Err Abort.Test)
      else
        ok (core.result.Result.Ok (engine.Next.Pass
          { masked := self.masked, digest := self.g }))
    | engine.Stage.Spent => ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [pingo::engine::{pingo::engine::Engine}::step]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.step
  (self : engine.Engine) (key1 : key.Key) (reply : Slice Std.U8) :
  Result (core.result.Result engine.Next Abort)
  := do
  let p ← engine.Parts.of key1
  engine.Engine.take self p reply

/-- [pingo::engine::{pingo::engine::Engine}::at_verdict]:
    Source: 'glaze/shared/src/engine.rs' -/
def _root_.pingo.engine.Engine.at_verdict (self : engine.Engine) : Result Bool := do
  match self.stage with
  | engine.Stage.Circuit _ _ _ => ok false
  | engine.Stage.Check _ => ok false
  | engine.Stage.Verdict _ => ok true
  | engine.Stage.Spent => ok false

end pingo
