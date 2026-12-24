-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.GlazeKeygen.Funs.Class
import Rust.GlazeKeygen.Funs.Lib
import Rust.GlazeKeygen.Funs.Sets
import Rust.GlazeKeygen.Funs.ZeroizeSrcLib
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

mutual
/-- [glaze_keygen::draws::feed]:
    Source: 'glaze/keygen/src/draws.rs' -/
def _root_.glaze_keygen.draws.feed
  (x : mldsa.keccak.Xof) (seeds : Slice Std.U8) (n : Std.Usize) (p : Std.Usize)
  (left : Std.Usize) (must : Std.U32) («at» : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let after ← n - p
  if must = 0#u32
  then
    let i ← 32#usize * «at»
    let i1 ← sets.choose after left
    let i2 ← «at» + i1
    let i3 ← 32#usize * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) seeds { start := i, «end» := i3 }
    mldsa.keccak.Xof.absorb x s
  else
    let i ← must >>> p
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 ← p + 1#usize
      let i3 ← left - 1#usize
      let i4 ← 1#u32 <<< p
      let i5 ← lift (must ^^^ i4)
      draws.feed x seeds n i2 i3 i5 «at»
    else
      let i2 ← sets.size must
      if left > i2
      then
        let i3 ← p + 1#usize
        let i4 ← left - 1#usize
        let x1 ← draws.feed x seeds n i3 i4 must «at»
        draws.skip x1 seeds n p left must «at»
      else draws.skip x seeds n p left must «at»
partial_fixpoint

/-- [glaze_keygen::draws::skip]:
    Source: 'glaze/keygen/src/draws.rs' -/
def _root_.glaze_keygen.draws.skip
  (x : mldsa.keccak.Xof) (seeds : Slice Std.U8) (n : Std.Usize) (p : Std.Usize)
  (left : Std.Usize) (must : Std.U32) («at» : Std.Usize) :
  Result mldsa.keccak.Xof
  := do
  let i ← n - p
  if i > left
  then
    let i1 ← p + 1#usize
    let i2 ← n - p
    let i3 ← i2 - 1#usize
    let i4 ← left - 1#usize
    let i5 ← sets.choose i3 i4
    let i6 ← «at» + i5
    draws.feed x seeds n i1 left must i6
  else ok x
partial_fixpoint
end

/-- [glaze_keygen::draws::root]:
    Source: 'glaze/keygen/src/draws.rs' -/
def _root_.glaze_keygen.draws.root
  (sid : Array Std.U8 64#usize) (i : Std.Usize)
  (shape : (Std.Usize × Std.Usize)) (seeds : Slice Std.U8) (others : Std.U32) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice sid)
  let i1 ← sets.with i others
  let a ← named i1
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let x ← hash (Rust.toStr "glaze/key-root") s2
  let (i2, i3) := shape
  let x1 ← draws.feed x seeds i2 0#usize i3 others 0#usize
  secret 64#usize x1

/-- [glaze_keygen::draws::word]: loop body 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.word_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some x =>
    let i ← 8#usize * «at»
    let i1 ← i + x
    let i2 ← Slice.index_usize b i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← 8#usize * x
    let i5 ← i3 <<< i4
    let w1 ← lift (w ||| i5)
    ok (cont (iter1, w1))

/-- [glaze_keygen::draws::word]: loop 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.word_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (w : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, w1) => draws.word_loop.body b «at» iter1 w1)
    (iter, w)

/-- [glaze_keygen::draws::word]:
    Source: 'glaze/keygen/src/draws.rs' -/
@[reducible]
def _root_.glaze_keygen.draws.word (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  draws.word_loop { start := 0#usize, «end» := 8#usize } b «at» 0#u64

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::new]: loop body 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.Source.new_loop.body
  (class1 : class.Class) (iter : core.ops.range.Range Std.Usize)
  (shapes : alloc.vec.Vec gauss.Shape) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    gauss.Shape)) (class.Class × (alloc.vec.Vec gauss.Shape)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (class1, shapes))
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        2#usize)) class1.levels a
    let s ← class.Class.shape class1 a1
    let shapes1 ← alloc.vec.Vec.push shapes s
    ok (cont (iter1, shapes1))

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::new]: loop 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.Source.new_loop
  (iter : core.ops.range.Range Std.Usize) (class1 : class.Class)
  (shapes : alloc.vec.Vec gauss.Shape) :
  Result (class.Class × (alloc.vec.Vec gauss.Shape))
  := do
  loop
    (fun (iter1, shapes1) => draws.Source.new_loop.body class1 iter1 shapes1)
    (iter, shapes)

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::new]:
    Source: 'glaze/keygen/src/draws.rs' -/
def _root_.glaze_keygen.draws.Source.new
  (class1 : class.Class) (sid : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (i : Std.Usize) :
  Result draws.Source
  := do
  let i1 ← class.Class.m class1
  let shapes := alloc.vec.Vec.with_capacity gauss.Shape i1
  let i2 ← class.Class.m class1
  let (class2, shapes1) ←
    draws.Source.new_loop { start := 0#usize, «end» := i2 } class1 shapes
  let l ← pingo.stream.Label.new (Rust.toStr "glaze/key-noise")
  let l1 ← pingo.stream.Label.new (Rust.toStr "glaze/key-piece")
  let c ← class.Class.Insts.CoreCloneClone.clone class2
  ok
    {
      «class» := c,
      i,
      sid,
      salt,
      shapes := shapes1,
      labels := (Array.make 2#usize [ l, l1 ])
    }

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::scratch]:
    Source: 'glaze/keygen/src/draws.rs' -/
def _root_.glaze_keygen.draws.Source.scratch
  (self : draws.Source) :
  Result (core.result.Result draws.Room pingo.Abort)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      self.shapes 0#usize
  let i ← gauss.Shape.blocks s
  let i1 ← pingo.stream.LANES * i
  let a := Array.repeat 136#usize 0#u8
  let r ←
    room (core.clone.CloneArray 136#usize core.clone.CloneU8)
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) i1 a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a1 := Array.repeat 4#usize 0#u64
    let a2 := Array.repeat 17#usize a1
    let z ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 17#usize
        (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes))) a2
    ok (core.result.Result.Ok { blocks := val, input := z })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      draws.Room (core.convert.FromSame pingo.Abort) residual

/-- [glaze_keygen::draws::spread]: loop body 1:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.spread_loop0_loop0.body
  (words : Slice (Array Std.U64 4#usize)) (count : Std.Usize) (b : Std.Usize)
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    136#usize))) (Slice (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some w =>
    let i ← l * count
    let i1 ← i + b
    let (a, index_mut_back) ← Slice.index_mut_usize blocks i1
    let i2 ← 8#usize * w
    let i3 ← 8#usize * w
    let i4 ← i3 + 8#usize
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i2, «end» := i4 }
    let a1 ← Slice.index_usize words w
    let i5 ← Array.index_usize a1 l
    let a2 ← lift (core.num.U64.to_le_bytes i5)
    let s1 ← lift (Array.to_slice a2)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a3 := index_mut_back1 s2
    let s3 := index_mut_back a3
    ok (cont (iter1, s3))

/-- [glaze_keygen::draws::spread]: loop 1:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.spread_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (words : Slice (Array Std.U64 4#usize)) (count : Std.Usize) (b : Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) (l : Std.Usize) :
  Result (Slice (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, blocks1) => draws.spread_loop0_loop0.body words count b l
      iter1 blocks1)
    (iter, blocks)

/-- [glaze_keygen::draws::spread]: loop body 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.spread_loop0.body
  (words : Slice (Array Std.U64 4#usize)) (count : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    136#usize))) (Slice (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some l =>
    let blocks1 ←
      draws.spread_loop0_loop0
        { start := 0#usize, «end» := pingo.stream.WORDS } words count b blocks
        l
    ok (cont (iter1, blocks1))

/-- [glaze_keygen::draws::spread]: loop 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.spread_loop0
  (iter : core.ops.range.Range Std.Usize)
  (words : Slice (Array Std.U64 4#usize)) (count : Std.Usize) (b : Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) :
  Result (Slice (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, blocks1) => draws.spread_loop0.body words count b iter1
      blocks1)
    (iter, blocks)

/-- [glaze_keygen::draws::spread]:
    Source: 'glaze/keygen/src/draws.rs' -/
@[reducible]
def _root_.glaze_keygen.draws.spread
  (words : Slice (Array Std.U64 4#usize)) (count : Std.Usize) (b : Std.Usize)
  (blocks : Slice (Array Std.U8 136#usize)) :
  Result (Slice (Array Std.U8 136#usize))
  := do
  draws.spread_loop0 { start := 0#usize, «end» := pingo.stream.LANES } words
    count b blocks

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::name]: loop body 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.Source.name_loop.body
  (a : Array Std.U8 64#usize) (l : Std.Usize)
  (root : zeroize.Zeroizing (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (input : Array (Array Std.U64 4#usize) 17#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    4#usize) 17#usize)) (Array (Array Std.U64 4#usize) 17#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some w =>
    let s ← lift (Array.to_slice a)
    let i ← draws.word s w
    let (a1, index_mut_back) ← Array.index_mut_usize input w
    let a2 ← Array.update a1 l i
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) root
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
    let i1 ← draws.word s1 w
    let i2 ← 9#usize + w
    let input1 := index_mut_back a2
    let (a4, index_mut_back1) ← Array.index_mut_usize input1 i2
    let a5 ← Array.update a4 l i1
    let a6 := index_mut_back1 a5
    ok (cont (iter1, a6))

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::name]: loop 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.Source.name_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (l : Std.Usize) (input : Array (Array Std.U64 4#usize) 17#usize)
  (root : zeroize.Zeroizing (Array Std.U8 64#usize)) :
  Result (Array (Array Std.U64 4#usize) 17#usize)
  := do
  loop
    (fun (iter1, input1) => draws.Source.name_loop.body a l root iter1 input1)
    (iter, input)

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::name]:
    Source: 'glaze/keygen/src/draws.rs' -/
def _root_.glaze_keygen.draws.Source.name
  (self : draws.Source) (seeds : Slice Std.U8) (others : Std.U32)
  (l : Std.Usize) (input : Array (Array Std.U64 4#usize) 17#usize) :
  Result (Array (Array Std.U64 4#usize) 17#usize)
  := do
  let i ← class.Class.n self.class
  let i1 ← i - 1#usize
  let i2 ← class.Class.m self.class
  let i3 ← i2 - 1#usize
  let root ← draws.root self.sid self.i (i1, i3) seeds others
  let input1 ←
    draws.Source.name_loop { start := 0#usize, «end» := 8#usize } self.salt l
      input root
  let i4 ← sets.with self.i others
  let (a, index_mut_back) ← Array.index_mut_usize input1 8#usize
  let i5 ← lift (UScalar.cast .U64 i4)
  let a1 ← Array.update a l i5
  ok (index_mut_back a1)

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::four]: loop body 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.Source.four_loop0.body
  (c : class.Class) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape)
  (a2 : Array pingo.stream.Label 2#usize) (seeds : Slice Std.U8)
  (others : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (room1 : draws.Room) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draws.Room)
    draws.Room)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done room1)
  | some l =>
    let i1 ← Slice.index_usize others l
    let (a3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        room1.input
    let a4 ←
      draws.Source.name
        { «class» := c, i, sid := a, salt := a1, shapes := v, labels := a2 }
        seeds i1 l a3
    let z := deref_mut_back a4
    ok (cont (iter1, { room1 with input := z }))

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::four]: loop 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.Source.four_loop0
  (iter : core.ops.range.Range Std.Usize) (c : class.Class) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (a2 : Array pingo.stream.Label 2#usize)
  (seeds : Slice Std.U8) (others : Slice Std.U32) (room1 : draws.Room) :
  Result draws.Room
  := do
  loop
    (fun (iter1, room2) => draws.Source.four_loop0.body c i a a1 v a2 seeds
      others iter1 room2)
    (iter, room1)

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::four]: loop body 1:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.Source.four_loop1.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (four : pingo.stream.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 136#usize))) × pingo.stream.Four)
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some b =>
    let (s, four1) ← pingo.stream.Four.block four
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s2 ← draws.spread s count b s1
    let v1 := deref_mut_back1 s2
    let z1 := deref_mut_back v1
    ok (cont (iter1, z1, four1))

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::four]: loop 1:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.Source.four_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (count : Std.Usize) (four : pingo.stream.Four) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, z1, four1) => draws.Source.four_loop1.body count iter1 z1
      four1)
    (iter, z, four)

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::four]: loop body 2:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.Source.four_loop2.body
  (c : class.Class)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (shape : gauss.Shape) (count : Std.Usize) (polys : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize)) × Bool) ((Slice (Array Std.I32 256#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some l =>
    let i ← polys * l
    let i1 ← l + 1#usize
    let i2 ← polys * i1
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.I32 256#usize))
        out { start := i, «end» := i2 }
    let (i3, _) ← class.Class.parts c
    let ((one, two), split_at_mut_back) ← core.slice.Slice.split_at_mut s i3
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let i4 ← l * count
    let i5 ← l + 1#usize
    let i6 ← i5 * count
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 136#usize)) v { start := i4, «end» := i6 }
    let (b, one1, two1) ← gauss.Shape.sample shape s1 one two
    let fine ← ct.open core.core.marker.CopyBool b
    let s2 := split_at_mut_back (one1, two1)
    let out1 := index_mut_back s2
    ok (cont (iter1, out1, good && fine))

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::four]: loop 2:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.Source.four_loop2
  (iter : core.ops.range.Range Std.Usize) (c : class.Class)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (out : Slice (Array Std.I32 256#usize)) (shape : gauss.Shape)
  (count : Std.Usize) (polys : Std.Usize) (good : Bool) :
  Result ((Slice (Array Std.I32 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => draws.Source.four_loop2.body c z shape count
      polys iter1 out1 good1)
    (iter, out, good)

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::four]:
    Source: 'glaze/keygen/src/draws.rs' -/
def _root_.glaze_keygen.draws.Source.four
  (self : draws.Source) (seeds : Slice Std.U8) (level : Std.Usize)
  (others : Slice Std.U32) (room1 : draws.Room)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × draws.Room × (Slice (Array Std.I32 256#usize)))
  := do
  let shape ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice gauss.Shape)
      self.shapes level
  let i ← level + 1#usize
  let i1 ← class.Class.m self.class
  let i2 ← lift (core.convert.num.FromUsizeBool.from (i = i1))
  let label ← Array.index_usize self.labels i2
  let count ← gauss.Shape.blocks shape
  let polys ← class.Class.polys self.class
  let i3 := Slice.len others
  let room2 ←
    draws.Source.four_loop0 { start := 0#usize, «end» := i3 } self.class 
      self.i self.sid self.salt self.shapes self.labels seeds others room1
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      17#usize (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) room2.input
  let four ← pingo.stream.Four.labelled label a
  let z ←
    draws.Source.four_loop1 { start := 0#usize, «end» := count } room2.blocks
      count four
  let i4 := Slice.len others
  let (out1, good) ←
    draws.Source.four_loop2 { start := 0#usize, «end» := i4 } self.class z out
      shape count polys true
  ok (good, { room2 with blocks := z }, out1)

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::draw]: loop body 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.Source.draw_loop.body
  (c : class.Class) (i : Std.Usize) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec gauss.Shape)
  (a2 : Array pingo.stream.Label 2#usize) (seeds : Slice Std.U8)
  (level : Std.Usize) (others : Slice Std.U32) (polys : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room1 : draws.Room)
  (out : Slice (Array Std.I32 256#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draws.Room × (Slice
    (Array Std.I32 256#usize)) × Bool) (Bool × draws.Room × (Slice (Array
    Std.I32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, room1, out))
  | some «at» =>
    let «from» ← pingo.stream.LANES * «at»
    let i1 := Slice.len others
    let i2 ← «at» + 1#usize
    let i3 ← pingo.stream.LANES * i2
    let «to» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) others { start := «from», «end» := «to» }
    let i4 ← polys * «from»
    let i5 ← polys * «to»
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.I32 256#usize))
        out { start := i4, «end» := i5 }
    let (b, room2, s2) ←
      draws.Source.four
        { «class» := c, i, sid := a, salt := a1, shapes := v, labels := a2 }
        seeds level s room1 s1
    let out1 := index_mut_back s2
    ok (cont (iter1, room2, out1, good && b))

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::draw]: loop 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.Source.draw_loop
  (iter : core.ops.range.Range Std.Usize) (c : class.Class) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec gauss.Shape) (a2 : Array pingo.stream.Label 2#usize)
  (seeds : Slice Std.U8) (level : Std.Usize) (others : Slice Std.U32)
  (room1 : draws.Room) (out : Slice (Array Std.I32 256#usize))
  (polys : Std.Usize) (good : Bool) :
  Result (Bool × draws.Room × (Slice (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, room2, out1, good1) => draws.Source.draw_loop.body c i a a1 v
      a2 seeds level others polys iter1 room2 out1 good1)
    (iter, room1, out, good)

/-- [glaze_keygen::draws::{glaze_keygen::draws::Source}::draw]:
    Source: 'glaze/keygen/src/draws.rs' -/
def _root_.glaze_keygen.draws.Source.draw
  (self : draws.Source) (seeds : Slice Std.U8) (level : Std.Usize)
  (others : Slice Std.U32) (room1 : draws.Room)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Bool × draws.Room × (Slice (Array Std.I32 256#usize)))
  := do
  let polys ← class.Class.polys self.class
  let i := Slice.len others
  let i1 ← core.num.Usize.div_ceil i pingo.stream.LANES
  draws.Source.draw_loop { start := 0#usize, «end» := i1 } self.class 
    self.i self.sid self.salt self.shapes self.labels seeds level others room1
    out polys true

/-- [glaze_keygen::draws::centre]: loop body 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop_body]
def _root_.glaze_keygen.draws.centre_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))))
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some b =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        blocks
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 136#usize)) v b
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let a1 := to_slice_mut_back s1
    let v1 := index_mut_back a1
    let blocks1 := deref_mut_back v1
    ok (cont (iter1, stream1, blocks1))

/-- [glaze_keygen::draws::centre]: loop 0:
    Source: 'glaze/keygen/src/draws.rs' -/
@[rust_loop]
def _root_.glaze_keygen.draws.centre_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, stream1, blocks1) => draws.centre_loop.body iter1 stream1
      blocks1)
    (iter, stream, blocks)

/-- [glaze_keygen::draws::centre]:
    Source: 'glaze/keygen/src/draws.rs' -/
def _root_.glaze_keygen.draws.centre
  (class1 : class.Class) (v : Array Std.U64 2#usize)
  (salt : Array Std.U8 64#usize) (i : Std.Usize) (key : Array Std.U8 64#usize)
  :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  let shape ← class.Class.shape class1 v
  let a := Array.repeat 256#usize 0#i32
  let i1 ← class.Class.polys class1
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  let s ← lift (Array.to_slice salt)
  let i2 ← 1#u32 <<< i
  let a1 ← named i2
  let s1 ← lift (Array.to_slice a1)
  let s2 ← lift (Array.to_slice key)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let x ← hash (Rust.toStr "glaze/key-centre") s3
  let stream ← mldsa.keccak.Xof.finish x
  let a2 := Array.repeat 136#usize 0#u8
  let i3 ← gauss.Shape.blocks shape
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a2
      i3
  let blocks ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 136#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) blocks
  let i4 := alloc.vec.Vec.len v3
  let blocks1 ←
    draws.centre_loop { start := 0#usize, «end» := i4 } stream blocks
  let (v4, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) out
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
  let (i5, _) ← class.Class.parts class1
  let ((one, two), split_at_mut_back) ← core.slice.Slice.split_at_mut s4 i5
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 136#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) blocks1
  let s5 := alloc.vec.Vec.deref v5
  let (b, one1, two1) ← gauss.Shape.sample shape s5 one two
  let good ← ct.open core.core.marker.CopyBool b
  if good
  then
    let s6 := split_at_mut_back (one1, two1)
    let v6 := deref_mut_back1 s6
    let out1 := deref_mut_back v6
    ok (some out1)
  else ok none

end glaze_keygen
