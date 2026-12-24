-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.Pingo.Models
import Rust.PingoKeys.Models
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::ramp::carry::add]: loop body 0:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.carry.add_loop.body
  (piece : Slice (Array Std.I32 256#usize)) (keep : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ← Slice.index_usize sum c
    let i1 ← c / 256#usize
    let i2 ← c % 256#usize
    let a ← Slice.index_usize piece i1
    let i3 ← Array.index_usize a i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (i4 &&& keep)
    let i6 ← lift (core.num.I64.wrapping_add i i5)
    let s ← Slice.update sum c i6
    ok (cont (iter1, s))

/-- [pingo::ramp::carry::add]: loop 0:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
@[rust_loop]
def _root_.pingo.ramp.carry.add_loop
  (iter : core.ops.range.Range Std.Usize)
  (piece : Slice (Array Std.I32 256#usize)) (sum : Slice Std.I64)
  (keep : Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sum1) => ramp.carry.add_loop.body piece keep iter1 sum1)
    (iter, sum)

/-- [pingo::ramp::carry::add]:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
def _root_.pingo.ramp.carry.add
  (piece : Slice (Array Std.I32 256#usize)) (good : Bool) (sum : Slice Std.I64)
  :
  Result (Slice Std.I64)
  := do
  let i ← lift (IScalar.cast_fromBool .I64 good)
  let i1 ← core.hint.black_box i
  let keep ← core.num.I64.wrapping_neg i1
  let i2 ← ramp.SIZE
  ramp.carry.add_loop { start := 0#usize, «end» := i2 } piece sum keep

/-- [pingo::ramp::carry::drawn]:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
def _root_.pingo.ramp.carry.drawn
  (s : gauss.Shape) (blocks : Slice (Array Std.U8 136#usize))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i ← params.L
  let ((one, two), split_at_mut_back) ← core.slice.Slice.split_at_mut out i
  let (b, one1, two1) ← gauss.Shape.sample s blocks one two
  let out1 := split_at_mut_back (one1, two1)
  ok (b, out1)

/-- [pingo::ramp::carry::{pingo::ramp::Ramp}::carry]: loop body 1:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.carry.Ramp.carry_loop0_loop0.body
  (i : Std.Usize) (sid : Array Std.U8 64#usize) (salt : Array Std.U8 64#usize)
  (holders : Slice Std.U64) (seeds1 : Slice Std.U8) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (input : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.U64 4#usize) 17#usize))) (zeroize.Zeroizing (Array (Array
    Std.U64 4#usize) 17#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some l =>
    let m ← «from» + l
    let i1 ← Slice.index_usize holders m
    let x ← ramp.root sid i1
    let i2 ← 32#usize * m
    let i3 ← 32#usize * m
    let i4 ← i3 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds1 { start := i2, «end» := i4 }
    let x1 ← mldsa.keccak.Xof.with x s
    let a ← mldsa.keccak.Xof.digest64 x1
    let root ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        input
    let i5 ← 1#u64 <<< i
    let i6 ← i5 - 1#u64
    let i7 ← Slice.index_usize holders m
    let i8 ← lift (i6 ^^^ i7)
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let a3 ← ramp.lay a1 l salt i8 a2
    let input1 := deref_mut_back a3
    ok (cont (iter1, input1))

/-- [pingo::ramp::carry::{pingo::ramp::Ramp}::carry]: loop 1:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
@[rust_loop]
def _root_.pingo.ramp.carry.Ramp.carry_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (sid : Array Std.U8 64#usize) (salt : Array Std.U8 64#usize)
  (holders : Slice Std.U64) (seeds1 : Slice Std.U8)
  (input : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  («from» : Std.Usize) :
  Result (zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  := do
  loop
    (fun (iter1, input1) => ramp.carry.Ramp.carry_loop0_loop0.body i sid salt
      holders seeds1 «from» iter1 input1)
    (iter, input)

/-- [pingo::ramp::carry::{pingo::ramp::Ramp}::carry]: loop body 2:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.carry.Ramp.carry_loop0_loop1.body
  (s : gauss.Shape) (count : Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.I64)
  (piece : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))) ((Slice
    Std.I64) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, piece))
  | some l =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        blocks
    let i ← l * count
    let i1 ← l + 1#usize
    let i2 ← i1 * count
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 136#usize)) v { start := i, «end» := i2 }
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        piece
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let (good, s3) ← ramp.carry.drawn s s1 s2
    let v2 := deref_mut_back1 s3
    let piece1 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        piece1
    let s4 := alloc.vec.Vec.deref v3
    let sum1 ← ramp.carry.add s4 good sum
    ok (cont (iter1, sum1, piece1))

/-- [pingo::ramp::carry::{pingo::ramp::Ramp}::carry]: loop 2:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
@[rust_loop]
def _root_.pingo.ramp.carry.Ramp.carry_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (s : gauss.Shape)
  (sum : Slice Std.I64) (count : Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (piece : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result ((Slice Std.I64) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32
    256#usize))))
  := do
  loop
    (fun (iter1, sum1, piece1) => ramp.carry.Ramp.carry_loop0_loop1.body s
      count blocks iter1 sum1 piece1)
    (iter, sum, piece)

/-- [pingo::ramp::carry::{pingo::ramp::Ramp}::carry]: loop body 0:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.carry.Ramp.carry_loop0.body
  (i : Std.Usize) (s : gauss.Shape) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (holders : Slice Std.U64)
  (seeds1 : Slice Std.U8) (label : stream.Label) (count : Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (sum : Slice Std.I64)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (input : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  (piece : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (Slice Std.I64) × (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.U8 136#usize))) × (zeroize.Zeroizing (Array (Array Std.U64 4#usize)
    17#usize)) × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done sum)
  | some «from» =>
    let i1 := Slice.len holders
    let i2 ← i1 - «from»
    let used ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize stream.LANES i2
    let input1 ←
      ramp.carry.Ramp.carry_loop0_loop0 { start := 0#usize, «end» := used } i
        sid salt holders seeds1 input «from»
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        input1
    let f ← stream.Four.labelled label a
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        blocks
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (_, s2) ← ramp.squeeze f count s1
    let v1 := deref_mut_back1 s2
    let blocks1 := deref_mut_back v1
    let (sum1, piece1) ←
      ramp.carry.Ramp.carry_loop0_loop1 { start := 0#usize, «end» := used } s
        sum count blocks1 piece
    ok (cont (iter1, sum1, blocks1, input1, piece1))

/-- [pingo::ramp::carry::{pingo::ramp::Ramp}::carry]: loop 0:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
@[rust_loop]
def _root_.pingo.ramp.carry.Ramp.carry_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (i : Std.Usize) (s : gauss.Shape) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (holders : Slice Std.U64)
  (seeds1 : Slice Std.U8) (sum : Slice Std.I64) (label : stream.Label)
  (count : Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (input : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  (piece : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, sum1, blocks1, input1, piece1) =>
      ramp.carry.Ramp.carry_loop0.body i s sid salt holders seeds1 label count
      iter1 sum1 blocks1 input1 piece1)
    (iter, sum, blocks, input, piece)

/-- [pingo::ramp::carry::{pingo::ramp::Ramp}::carry]:
    Source: 'glaze/shared/src/ramp/carry.rs' -/
def _root_.pingo.ramp.carry.Ramp.carry
  (self : ramp.Ramp) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (holders : Slice Std.U64)
  (seeds1 : Slice Std.U8) (sum : Slice Std.I64) :
  Result ((core.result.Result Unit Abort) × (Slice Std.I64))
  := do
  let label ← stream.Label.new (Rust.toStr "pingo/key-piece")
  let count ← gauss.Shape.blocks self.piece
  let i ← stream.LANES * count
  let a := Array.repeat 136#usize 0#u8
  let r ←
    memory.room (core.clone.CloneArray 136#usize core.clone.CloneU8)
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) i a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a1 := Array.repeat 4#usize 0#u64
    let a2 := Array.repeat 17#usize a1
    let input ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 17#usize
        (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes))) a2
    let a3 := Array.repeat 256#usize 0#i32
    let i1 ← params.L
    let i2 ← params.K
    let i3 ← i1 + i2
    let v ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
        a3 i3
    let piece ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes))) v
    let i4 := Slice.len holders
    let iter ←
      core.iter.traits.iterator.Iterator.step_by.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { start := 0#usize, «end» := i4 } stream.LANES
    let sum1 ←
      ramp.carry.Ramp.carry_loop0 iter self.n self.piece sid salt holders
        seeds1 sum label count val input piece
    ok (core.result.Result.Ok (), sum1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, sum)

end pingo
