-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
import Rust.Nilas.Funs.Commit
import Rust.Nilas.Funs.Suite
import Rust.Nilas.Funs.Vector
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::challenge::OFFSETS]
    Source: 'nilas/src/challenge.rs' -/
@[global_simps, irreducible] def _root_.nilas.challenge.OFFSETS : Std.U16 := 16#u16

/-- [nilas::challenge::GAMMA2]
    Source: 'nilas/src/challenge.rs' -/
@[global_simps, irreducible] def _root_.nilas.challenge.GAMMA2 : Std.U32 := 261888#u32

/-- [nilas::challenge::first_column]: loop body 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop_body]
def _root_.nilas.challenge.first_column_loop.body
  (a : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (column : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some i =>
    let a1 ← Array.index_usize a.rows i
    let a2 ← Array.index_usize a1 0#usize
    let column1 ← Array.update column i a2
    let (a3, index_mut_back) ← Array.index_mut_usize column1 i
    let a4 ← mldsa.ring.intt a3
    let a5 := index_mut_back a4
    ok (cont (iter1, a5))

/-- [nilas::challenge::first_column]: loop 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop]
def _root_.nilas.challenge.first_column_loop
  (iter : core.ops.range.Range Std.Usize) (a : mldsa.ring.Matrix)
  (column : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, column1) => challenge.first_column_loop.body a iter1 column1)
    (iter, column)

/-- [nilas::challenge::first_column]:
    Source: 'nilas/src/challenge.rs' -/
def _root_.nilas.challenge.first_column
  (a : mldsa.ring.Matrix) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let column := Array.repeat 6#usize a1
  challenge.first_column_loop { start := 0#usize, «end» := suite.K } a column

/-- [nilas::challenge::shifted]: loop body 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop_body]
def _root_.nilas.challenge.shifted_loop.body
  (column : Array (Array Std.U32 256#usize) 6#usize) (kappa : Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize out i
    let a1 ← Array.index_usize column i
    let a2 ← vector.rotate a1 kappa
    let a3 ← mldsa.ring.add_assign a a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [nilas::challenge::shifted]: loop 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop]
def _root_.nilas.challenge.shifted_loop
  (iter : core.ops.range.Range Std.Usize)
  (column : Array (Array Std.U32 256#usize) 6#usize) (kappa : Std.U16)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => challenge.shifted_loop.body column kappa iter1 out1)
    (iter, out)

/-- [nilas::challenge::shifted]:
    Source: 'nilas/src/challenge.rs' -/
@[reducible]
def _root_.nilas.challenge.shifted
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (column : Array (Array Std.U32 256#usize) 6#usize) (kappa : Std.U16) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  challenge.shifted_loop { start := 0#usize, «end» := suite.K } column kappa w

/-- [nilas::challenge::poly_score]: loop body 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop_body]
def _root_.nilas.challenge.poly_score_loop.body
  (radius : Std.U32) (low : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (score : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done score)
  | some j =>
    let i ← Array.index_usize low j
    let i1 ← mldsa.ring.size i
    let reach ← radius + i1
    if reach > challenge.GAMMA2
    then
      let i2 ← reach - challenge.GAMMA2
      let «over» ← lift (UScalar.cast .U64 i2)
      let i3 ← «over» * «over»
      let score1 ← score + i3
      ok (cont (iter1, score1))
    else ok (cont (iter1, score))

/-- [nilas::challenge::poly_score]: loop 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop]
def _root_.nilas.challenge.poly_score_loop
  (iter : core.ops.range.Range Std.Usize) (radius : Std.U32)
  (low : Array Std.I32 256#usize) (score : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, score1) => challenge.poly_score_loop.body radius low iter1
      score1)
    (iter, score)

/-- [nilas::challenge::poly_score]:
    Source: 'nilas/src/challenge.rs' -/
def _root_.nilas.challenge.poly_score
  (p : Array Std.U32 256#usize) (radius : Std.U32) : Result Std.U64 := do
  let low ← mldsa.round.low_bits suite.SET p
  challenge.poly_score_loop { start := 0#usize, «end» := 256#usize } radius low
    0#u64

/-- [nilas::challenge::score]: loop body 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop_body]
def _root_.nilas.challenge.score_loop.body
  (w : Array (Array Std.U32 256#usize) 6#usize) (radius : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (total : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some i =>
    let a ← Array.index_usize w i
    let i1 ← challenge.poly_score a radius
    let total1 ← total + i1
    ok (cont (iter1, total1))

/-- [nilas::challenge::score]: loop 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop]
def _root_.nilas.challenge.score_loop
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 6#usize) (radius : Std.U32)
  (total : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, total1) => challenge.score_loop.body w radius iter1 total1)
    (iter, total)

/-- [nilas::challenge::score]:
    Source: 'nilas/src/challenge.rs' -/
@[reducible]
def _root_.nilas.challenge.score
  (w : Array (Array Std.U32 256#usize) 6#usize) (radius : Std.U32) :
  Result Std.U64
  := do
  challenge.score_loop { start := 0#usize, «end» := suite.K } w radius 0#u64

/-- [nilas::challenge::steer]: loop body 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop_body]
def _root_.nilas.challenge.steer_loop.body
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (column : Array (Array Std.U32 256#usize) 6#usize) (radius : Std.U32)
  (iter : core.ops.range.Range Std.U16) (best : Std.U16) (least : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.U16 × Std.U64)
    Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done best)
  | some kappa =>
    let a ← challenge.shifted w column kappa
    let s ← challenge.score a radius
    if s < least
    then ok (cont (iter1, kappa, s))
    else ok (cont (iter1, best, least))

/-- [nilas::challenge::steer]: loop 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop]
def _root_.nilas.challenge.steer_loop
  (iter : core.ops.range.Range Std.U16)
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (column : Array (Array Std.U32 256#usize) 6#usize) (radius : Std.U32)
  (best : Std.U16) (least : Std.U64) :
  Result Std.U16
  := do
  loop
    (fun (iter1, best1, least1) => challenge.steer_loop.body w column radius
      iter1 best1 least1)
    (iter, best, least)

/-- [nilas::challenge::steer]:
    Source: 'nilas/src/challenge.rs' -/
@[reducible]
def _root_.nilas.challenge.steer
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (column : Array (Array Std.U32 256#usize) 6#usize) (radius : Std.U32) :
  Result Std.U16
  := do
  challenge.steer_loop { start := 0#u16, «end» := challenge.OFFSETS } w column
    radius 0#u16 core.num.U64.MAX

/-- [nilas::challenge::key_hash]:
    Source: 'nilas/src/challenge.rs' -/
def _root_.nilas.challenge.key_hash
  (pk : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let a ← hash.h pk
  let s ← lift (Array.to_slice a)
  commit.digest_from s 0#usize

/-- [nilas::challenge::message_hash]:
    Source: 'nilas/src/challenge.rs' -/
def _root_.nilas.challenge.message_hash
  (tr : Array Std.U8 64#usize) (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let i := Slice.len ctx
  if i > 255#usize
  then ok none
  else
    let s ← lift (Array.to_slice tr)
    let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let input1 ← alloc.vec.Vec.push input 0#u8
    let i1 := Slice.len ctx
    let i2 ← lift (UScalar.cast .U8 i1)
    let input2 ← alloc.vec.Vec.push input1 i2
    let input3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input2 ctx
    let input4 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input3 message
    let s1 := alloc.vec.Vec.deref input4
    let a ← hash.h s1
    let s2 ← lift (Array.to_slice a)
    let a1 ← commit.digest_from s2 0#usize
    ok (some a1)

/-- [nilas::challenge::ball]: loop body 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop_body]
def _root_.nilas.challenge.ball_loop.body
  (bytes : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U32 256#usize) (i : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × Std.Usize) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some «at» =>
    let i1 ← Array.index_usize bytes «at»
    let j ← lift (UScalar.cast .Usize i1)
    if i < 256#usize
    then
      if j <= i
      then
        let i2 ← i + suite.TAU
        let n ← i2 - 256#usize
        let i3 ← Array.index_usize c j
        let c1 ← Array.update c i i3
        let i4 ← n / 8#usize
        let i5 ← Array.index_usize bytes i4
        let i6 ← n % 8#usize
        let i7 ← i5 >>> i6
        let i8 ← i7 % 2#u8
        let i9 ← if i8 = 1#u8
                 then mldsa.ring.Q - 1#u32
                 else ok 1#u32
        let a ← Array.update c1 j i9
        let i10 ← i + 1#usize
        ok (cont (iter1, a, i10))
      else ok (cont (iter1, c, i))
    else ok (cont (iter1, c, i))

/-- [nilas::challenge::ball]: loop 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop]
def _root_.nilas.challenge.ball_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 256#usize)
  (c : Array Std.U32 256#usize) (i : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, c1, i1) => challenge.ball_loop.body bytes iter1 c1 i1)
    (iter, c, i)

/-- [nilas::challenge::ball]:
    Source: 'nilas/src/challenge.rs' -/
def _root_.nilas.challenge.ball
  (bytes : Array Std.U8 256#usize) : Result (Array Std.U32 256#usize) := do
  let c := Array.repeat 256#usize 0#u32
  let i ← 256#usize - suite.TAU
  challenge.ball_loop { start := 8#usize, «end» := 256#usize } bytes c i

/-- [nilas::challenge::{nilas::challenge::Challenge}::new]: loop body 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop_body]
def _root_.nilas.challenge.Challenge.new_loop.body
  (moved : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some i =>
    let a ← Array.index_usize moved i
    let a1 ← mldsa.round.high_bits suite.SET a
    let a2 ← Array.update w1 i a1
    ok (cont (iter1, a2))

/-- [nilas::challenge::{nilas::challenge::Challenge}::new]: loop 0:
    Source: 'nilas/src/challenge.rs' -/
@[rust_loop]
def _root_.nilas.challenge.Challenge.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (moved : Array (Array Std.U32 256#usize) 6#usize)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, w11) => challenge.Challenge.new_loop.body moved iter1 w11)
    (iter, w1)

/-- [nilas::challenge::{nilas::challenge::Challenge}::new]:
    Source: 'nilas/src/challenge.rs' -/
def _root_.nilas.challenge.Challenge.new
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (column : Array (Array Std.U32 256#usize) 6#usize) (radius : Std.U32)
  (mu : Array Std.U8 64#usize) :
  Result challenge.Challenge
  := do
  let kappa ← challenge.steer w column radius
  let moved ← challenge.shifted w column kappa
  let a := Array.repeat 256#usize 0#u32
  let w1 := Array.repeat 6#usize a
  let w11 ←
    challenge.Challenge.new_loop { start := 0#usize, «end» := suite.K } moved
      w1
  let s ← lift (Array.to_slice mu)
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice w11)
  let input1 ← vector.put_polys input s1 suite.K 4#u32
  let c_tilde := Array.repeat 48#usize 0#u8
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut c_tilde)
  let s3 := alloc.vec.Vec.deref input1
  let a1 ← hash.h s3
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
      { «end» := suite.HASH }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s4
  let c_tilde1 := to_slice_mut_back s5
  let s6 ← lift (Array.to_slice c_tilde1)
  let a2 ← hash.h s6
  let a3 ← challenge.ball a2
  ok { kappa, w1 := w11, c_tilde := c_tilde1, c := a3 }

end nilas
