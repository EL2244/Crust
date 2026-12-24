-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::steer::phase]:
    Source: 'freshet/src/steer.rs' -/
def _root_.freshet.steer.phase (x : Std.U32) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← i <<< 20#i32
  let i2 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i3 ← i2 - 1#u64
  let i4 ← i1 / i3
  ok (UScalar.cast .U16 i4)

/-- [freshet::steer::unrolled]: loop body 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet.steer.unrolled_loop.body
  (p : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U16 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    768#usize)) (Array Std.U16 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize p j
    let i1 ← steer.phase i
    let out1 ← Array.update out j i1
    let i2 ← Array.index_usize p j
    let i3 ← steer.phase i2
    let i4 ← lift (core.num.U16.wrapping_sub 0#u16 i3)
    let i5 ← 256#usize + j
    let out2 ← Array.update out1 i5 i4
    let i6 ← Array.index_usize p j
    let i7 ← steer.phase i6
    let i8 ← 512#usize + j
    let a ← Array.update out2 i8 i7
    ok (cont (iter1, a))

/-- [freshet::steer::unrolled]: loop 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet.steer.unrolled_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (out : Array Std.U16 768#usize) :
  Result (Array Std.U16 768#usize)
  := do
  loop
    (fun (iter1, out1) => steer.unrolled_loop.body p iter1 out1)
    (iter, out)

/-- [freshet::steer::unrolled]:
    Source: 'freshet/src/steer.rs' -/
def _root_.freshet.steer.unrolled
  (p : Array Std.U32 256#usize) : Result (Array Std.U16 768#usize) := do
  let out := Array.repeat 768#usize 0#u16
  steer.unrolled_loop { start := 0#usize, «end» := 256#usize } p out

/-- [freshet::steer::{freshet::steer::Steer}::new]: loop body 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet.steer.Steer.new_loop.body
  (a : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (columns : Array (Array (Array Std.U32 256#usize) 6#usize) 2#usize)
  (turned : alloc.vec.Vec (Array Std.U16 768#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U32 256#usize) 6#usize) 2#usize) × (alloc.vec.Vec (Array Std.U16
    768#usize))) ((Array (Array (Array Std.U32 256#usize) 6#usize) 2#usize) ×
    (alloc.vec.Vec (Array Std.U16 768#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (columns, turned))
  | some i =>
    let a1 ← Array.index_usize a.rows i
    let a2 ← Array.index_usize a1 0#usize
    let (a3, index_mut_back) ← Array.index_mut_usize columns 0#usize
    let a4 ← Array.update a3 i a2
    let a5 ← Array.index_usize a.rows i
    let a6 ← Array.index_usize a5 1#usize
    let columns1 := index_mut_back a4
    let (a7, index_mut_back1) ← Array.index_mut_usize columns1 1#usize
    let a8 ← Array.update a7 i a6
    let columns2 := index_mut_back1 a8
    let (a9, index_mut_back2) ← Array.index_mut_usize columns2 0#usize
    let (a10, index_mut_back3) ← Array.index_mut_usize a9 i
    let a11 ← mldsa.ring.intt a10
    let a12 := index_mut_back3 a11
    let columns3 := index_mut_back2 a12
    let (a13, index_mut_back4) ← Array.index_mut_usize columns3 1#usize
    let (a14, index_mut_back5) ← Array.index_mut_usize a13 i
    let a15 ← mldsa.ring.intt a14
    let a16 := index_mut_back5 a15
    let columns4 := index_mut_back4 a16
    let a17 ← Array.index_usize columns4 0#usize
    let a18 ← Array.index_usize a17 i
    let a19 ← steer.unrolled a18
    let turned1 ← alloc.vec.Vec.push turned a19
    ok (cont (iter1, columns4, turned1))

/-- [freshet::steer::{freshet::steer::Steer}::new]: loop 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet.steer.Steer.new_loop
  (iter : core.ops.range.Range Std.Usize) (a : mldsa.ring.Matrix)
  (columns : Array (Array (Array Std.U32 256#usize) 6#usize) 2#usize)
  (turned : alloc.vec.Vec (Array Std.U16 768#usize)) :
  Result ((Array (Array (Array Std.U32 256#usize) 6#usize) 2#usize) ×
    (alloc.vec.Vec (Array Std.U16 768#usize)))
  := do
  loop
    (fun (iter1, columns1, turned1) => steer.Steer.new_loop.body a iter1
      columns1 turned1)
    (iter, columns, turned)

/-- [freshet::steer::{freshet::steer::Steer}::new]:
    Source: 'freshet/src/steer.rs' -/
def _root_.freshet.steer.Steer.new (a : mldsa.ring.Matrix) : Result steer.Steer := do
  let a1 := Array.repeat 256#usize 0#u32
  let a2 := Array.repeat 6#usize a1
  let columns := Array.repeat 2#usize a2
  let (columns1, turned) ←
    steer.Steer.new_loop { start := 0#usize, «end» := nilas.suite.K } a columns
      (alloc.vec.Vec.new (Array Std.U16 768#usize))
  ok { columns := columns1, turned }

/-- [freshet::steer::{freshet::steer::Steer}::score]: loop body 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet.steer.Steer.score_loop.body
  (self : steer.Steer) (w : Array (Array Std.U16 256#usize) 6#usize)
  (a : Std.Usize) (iter : core.ops.range.Range Std.Usize) (total : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some i =>
    let a1 ← Array.index_usize w i
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) self.turned i
    let i1 ← 512#usize - a
    let i2 ← 768#usize - a
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)) a2
        { start := i1, «end» := i2 }
    let i3 ← steer.row_score a1 s
    let total1 ← lift (core.num.U32.wrapping_add total i3)
    ok (cont (iter1, total1))

/-- [freshet::steer::{freshet::steer::Steer}::score]: loop 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet.steer.Steer.score_loop
  (iter : core.ops.range.Range Std.Usize) (self : steer.Steer)
  (w : Array (Array Std.U16 256#usize) 6#usize) (a : Std.Usize)
  (total : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, total1) => steer.Steer.score_loop.body self w a iter1 total1)
    (iter, total)

/-- [freshet::steer::{freshet::steer::Steer}::score]:
    Source: 'freshet/src/steer.rs' -/
@[reducible]
def _root_.freshet.steer.Steer.score
  (self : steer.Steer) (w : Array (Array Std.U16 256#usize) 6#usize)
  (a : Std.Usize) :
  Result Std.U32
  := do
  steer.Steer.score_loop { start := 0#usize, «end» := nilas.suite.K } self w a
    0#u32

/-- [freshet::steer::phases]: loop body 1:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet.steer.phases_loop0_loop0.body
  (w : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U16 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U16
    256#usize) 6#usize)) (Array (Array Std.U16 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Array.index_usize w i
    let i1 ← Array.index_usize a j
    let i2 ← steer.phase i1
    let (a1, index_mut_back) ← Array.index_mut_usize out i
    let a2 ← Array.update a1 j i2
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [freshet::steer::phases]: loop 1:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet.steer.phases_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (out : Array (Array Std.U16 256#usize) 6#usize) (i : Std.Usize) :
  Result (Array (Array Std.U16 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => steer.phases_loop0_loop0.body w i iter1 out1)
    (iter, out)

/-- [freshet::steer::phases]: loop body 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet.steer.phases_loop0.body
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U16 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U16
    256#usize) 6#usize)) (Array (Array Std.U16 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      steer.phases_loop0_loop0 { start := 0#usize, «end» := 256#usize } w out i
    ok (cont (iter1, out1))

/-- [freshet::steer::phases]: loop 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet.steer.phases_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (out : Array (Array Std.U16 256#usize) 6#usize) :
  Result (Array (Array Std.U16 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => steer.phases_loop0.body w iter1 out1)
    (iter, out)

/-- [freshet::steer::phases]:
    Source: 'freshet/src/steer.rs' -/
def _root_.freshet.steer.phases
  (w : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U16 256#usize) 6#usize)
  := do
  let a := Array.repeat 256#usize 0#u16
  let out := Array.repeat 6#usize a
  steer.phases_loop0 { start := 0#usize, «end» := nilas.suite.K } w out

/-- [freshet::steer::{freshet::steer::Steer}::best]: loop body 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet.steer.Steer.best_loop.body
  (self : steer.Steer) («at» : Array (Array Std.U16 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (least : Std.U32) (found : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U16)
    (Std.U32 × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (least, found))
  | some a =>
    let score ← steer.Steer.score self «at» a
    if score < least
    then
      let found1 ← lift (UScalar.cast .U16 a)
      ok (cont (iter1, score, found1))
    else ok (cont (iter1, least, found))

/-- [freshet::steer::{freshet::steer::Steer}::best]: loop 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet.steer.Steer.best_loop
  (iter : core.ops.range.Range Std.Usize) (self : steer.Steer)
  («at» : Array (Array Std.U16 256#usize) 6#usize) (least : Std.U32)
  (found : Std.U16) :
  Result (Std.U32 × Std.U16)
  := do
  loop
    (fun (iter1, least1, found1) => steer.Steer.best_loop.body self «at» iter1
      least1 found1)
    (iter, least, found)

/-- [freshet::steer::{freshet::steer::Steer}::best]:
    Source: 'freshet/src/steer.rs' -/
def _root_.freshet.steer.Steer.best
  (self : steer.Steer) (w : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Std.U32 × Std.U16)
  := do
  let «at» ← steer.phases w
  steer.Steer.best_loop { start := 0#usize, «end» := 512#usize } self «at»
    core.num.U32.MAX 0#u16

/-- [freshet::steer::shifted]: loop body 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet.steer.shifted_loop.body
  (column : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16)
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
    let a2 ← nilas.vector.rotate a1 g
    let a3 ← mldsa.ring.add_assign a a2
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [freshet::steer::shifted]: loop 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet.steer.shifted_loop
  (iter : core.ops.range.Range Std.Usize)
  (column : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => steer.shifted_loop.body column g iter1 out1)
    (iter, out)

/-- [freshet::steer::shifted]:
    Source: 'freshet/src/steer.rs' -/
@[reducible]
def _root_.freshet.steer.shifted
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (column : Array (Array Std.U32 256#usize) 6#usize) (g : Std.U16) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  steer.shifted_loop { start := 0#usize, «end» := nilas.suite.K } column g w

/-- [freshet::steer::{freshet::steer::Steer}::entry]: loop body 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet.steer.Steer.entry_loop0.body
  (self : steer.Steer) (w : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.U16) (least : Std.U32) (shift : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.U32 × Std.U16)
    (steer.Steer × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (self, shift))
  | some b =>
    let a ← Array.index_usize self.columns 1#usize
    let a1 ← steer.shifted w a b
    let (score, a2) ← steer.Steer.best self a1
    if score < least
    then
      let i ← 512#u16 * b
      let shift1 ← i + a2
      ok (cont (iter1, score, shift1))
    else ok (cont (iter1, least, shift))

/-- [freshet::steer::{freshet::steer::Steer}::entry]: loop 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet.steer.Steer.entry_loop0
  (iter : core.ops.range.Range Std.U16) (self : steer.Steer)
  (w : Array (Array Std.U32 256#usize) 6#usize) (least : Std.U32)
  (shift : Std.U16) :
  Result (steer.Steer × Std.U16)
  := do
  loop
    (fun (iter1, least1, shift1) => steer.Steer.entry_loop0.body self w iter1
      least1 shift1)
    (iter, least, shift)

/-- [freshet::steer::{freshet::steer::Steer}::entry]: loop body 1:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet.steer.Steer.entry_loop1.body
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
    let a1 ← mldsa.round.high_bits mldsa.params.Set.MlDsa65 a
    let a2 ← Array.update w1 i a1
    ok (cont (iter1, a2))

/-- [freshet::steer::{freshet::steer::Steer}::entry]: loop 1:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet.steer.Steer.entry_loop1
  (iter : core.ops.range.Range Std.Usize)
  (moved : Array (Array Std.U32 256#usize) 6#usize)
  (w1 : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, w11) => steer.Steer.entry_loop1.body moved iter1 w11)
    (iter, w1)

/-- [freshet::steer::{freshet::steer::Steer}::entry]:
    Source: 'freshet/src/steer.rs' -/
def _root_.freshet.steer.Steer.entry
  (self : steer.Steer) (nonce : Std.U32)
  (w : Array (Array Std.U32 256#usize) 6#usize) (count : Std.U16) :
  Result table.Entry
  := do
  let (self1, shift) ←
    steer.Steer.entry_loop0 { start := 0#u16, «end» := count } self w
      core.num.U32.MAX 0#u16
  let a ← Array.index_usize self1.columns 0#usize
  let i ← shift % 512#u16
  let a1 ← steer.shifted w a i
  let a2 ← Array.index_usize self1.columns 1#usize
  let i1 ← shift / 512#u16
  let moved ← steer.shifted a1 a2 i1
  let a3 := Array.repeat 256#usize 0#u32
  let w1 := Array.repeat 6#usize a3
  let w11 ←
    steer.Steer.entry_loop1 { start := 0#usize, «end» := nilas.suite.K } moved
      w1
  ok { nonce, shift, w1 := w11 }

/-- [freshet::steer::SAFE]
    Source: 'freshet/src/steer.rs' -/
@[global_simps, irreducible]
def _root_.freshet.steer.SAFE : Result Std.U16 := 32768#u16 - 5900#u16

end freshet
