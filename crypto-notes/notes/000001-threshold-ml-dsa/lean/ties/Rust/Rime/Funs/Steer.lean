-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Frame
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::steer::monomial]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.monomial (e : Std.Usize) : Result (Array Std.I32 256#usize) := do
  let p := Array.repeat 256#usize 0#i32
  let i ← if e < 256#usize
          then ok 1#i32
          else ok (-1)#i32
  let i1 ← e % 256#usize
  Array.update p i1 i

/-- [rime::steer::offset]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.offset
  (level : params.Level) (kappa : Std.U32) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let y ← arith.zeros level.l
  let i ← lift (UScalar.cast .Usize kappa)
  let i1 ← i % 512#usize
  let a ← steer.monomial i1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.I32 256#usize)) y 0#usize
  let i2 ← lift (UScalar.cast .Usize kappa)
  let i3 ← i2 / 512#usize
  let a1 ← steer.monomial i3
  let y1 := index_mut_back a
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.I32 256#usize)) y1 1#usize
  ok (index_mut_back1 a1)

/-- [rime::steer::Q]
    Source: 'rime/src/steer.rs' -/
@[global_simps, irreducible] def _root_.rime.steer.Q : Std.U64 := 8380417#u64

/-- [rime::steer::phase]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.phase (x : Std.I32) : Result Std.U16 := do
  let i ← lift (IScalar.hcast .U64 x)
  let i1 ← 1#u64 <<< 16#i32
  let i2 ← i * i1
  let i3 ← steer.Q / 2#u64
  let i4 ← i2 + i3
  let i5 ← i4 / steer.Q
  ok (UScalar.cast .U16 i5)

/-- [rime::steer::phases]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.phases_loop.body
  (p : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.U16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    256#usize)) (Array Std.U16 256#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← steer.phase i1
    let a ← Array.update o i i2
    ok (cont (iter1, a))

/-- [rime::steer::phases]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.phases_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (o : Array Std.U16 256#usize) :
  Result (Array Std.U16 256#usize)
  := do
  loop
    (fun (iter1, o1) => steer.phases_loop.body p iter1 o1)
    (iter, o)

/-- [rime::steer::phases]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.phases
  (p : Array Std.I32 256#usize) : Result (Array Std.U16 256#usize) := do
  let o := Array.repeat 256#usize 0#u16
  steer.phases_loop { start := 0#usize, «end» := 256#usize } p o

/-- [rime::steer::vec_phases]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.vec_phases_loop.body
  (w : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (o : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some l =>
    let a ← Slice.index_usize w l
    let a1 ← steer.phases a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 256#usize)) o l
    let o2 := index_mut_back a1
    ok (cont (iter1, o2))

/-- [rime::steer::vec_phases]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.vec_phases_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.I32 256#usize))
  (o : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, o1) => steer.vec_phases_loop.body w iter1 o1)
    (iter, o)

/-- [rime::steer::vec_phases]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.vec_phases
  (w : Slice (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u16
  let i := Slice.len w
  let o ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU16) a
      i
  let i1 := Slice.len w
  steer.vec_phases_loop { start := 0#usize, «end» := i1 } w o

/-- [rime::steer::candidate]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.candidate
  (level : params.Level) (mu : Array Std.U8 64#usize) (offset : Std.U32)
  (w1 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result steer.Pick
  := do
  let s := alloc.vec.Vec.deref w1
  let ctilde ← frame.commitment_hash level mu s
  let s1 := alloc.vec.Vec.deref ctilde
  let c ← fips.sample_in_ball s1 level.tau
  ok { shift := offset, w1, ctilde, c }

/-- [rime::steer::admissible]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.admissible_loop.body
  (a : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some m =>
    let i ← Array.index_usize a m
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← Array.index_usize a m
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← i1 * i3
    let s1 ← s + i4
    ok (cont (iter1, s1))

/-- [rime::steer::admissible]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.admissible_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 256#usize)
  (s : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => steer.admissible_loop.body a iter1 s1)
    (iter, s)

/-- [rime::steer::admissible]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.admissible
  (level : params.Level) (filter : Std.I64) (c : Array Std.I32 256#usize) :
  Result Bool
  := do
  let terms ← arith.turns c
  let a ← arith.conj c
  let a1 ← arith.mul_turns terms a
  let s ←
    steer.admissible_loop { start := 1#usize, «end» := 128#usize } a1 0#i64
  if terms.count = level.tau
  then ok (s <= filter)
  else ok false

/-- [rime::steer::hint_part]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.hint_part_loop.body
  (x : Array Std.I16 64#usize) (reach : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (s : Std.I32) (outside : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32 × Std.U16)
    (Std.I32 × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, outside))
  | some i =>
    let i1 ← Array.index_usize x i
    let m ←
      if i1 < 0#i16
      then
        do
        let i2 ← Array.index_usize x i
        let i3 ← lift (IScalar.hcast .U16 i2)
        ok (core.num.U16.wrapping_sub 0#u16 i3)
      else do
           let i2 ← Array.index_usize x i
           ok (IScalar.hcast .U16 i2)
    let «over» ← lift (core.num.U16.saturating_sub m 16384#u16)
    let i2 ← lift (core.num.U16.saturating_sub 16384#u16 m)
    let i3 ← lift («over» ||| i2)
    let i4 ← lift (core.num.U16.saturating_sub reach i3)
    let i5 ← i4 >>> 2#i32
    let g ← lift (UScalar.hcast .I16 i5)
    let signed ←
      if «over» = 0#u16
      then ok g
      else ok (core.num.I16.wrapping_sub 0#i16 g)
    let i6 ← lift (IScalar.cast .I32 g)
    let i7 ← lift (IScalar.cast .I32 signed)
    let i8 ← lift (core.num.I32.wrapping_mul i6 i7)
    let s1 ← lift (core.num.I32.wrapping_add s i8)
    let i9 ← lift (core.convert.num.FromU16Bool.from («over» != 0#u16))
    let outside1 ← lift (core.num.U16.wrapping_add outside i9)
    ok (cont (iter1, s1, outside1))

/-- [rime::steer::hint_part]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.hint_part_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I16 64#usize)
  (reach : Std.U16) (s : Std.I32) (outside : Std.U16) :
  Result (Std.I32 × Std.U16)
  := do
  loop
    (fun (iter1, s1, outside1) => steer.hint_part_loop.body x reach iter1 s1
      outside1)
    (iter, s, outside)

/-- [rime::steer::hint_part]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.hint_part
  (x : Array Std.I16 64#usize) (reach : Std.U16) : Result Std.I64 := do
  let (s, outside) ←
    steer.hint_part_loop { start := 0#usize, «end» := 64#usize } x reach 0#i32
      0#u16
  let i ← lift (IScalar.cast .I64 s)
  let i1 ← reach / 4#u16
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← 2#i64 * i2
  let i4 ← reach / 4#u16
  let i5 ← lift (UScalar.hcast .I64 i4)
  let i6 ← i3 * i5
  let i7 ← lift (UScalar.hcast .I64 outside)
  let i8 ← i6 * i7
  i + i8

/-- [rime::steer::add_low]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.add_low_loop.body
  (turned : Slice Std.I16) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.I16 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    64#usize)) (Array Std.I16 64#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize o i
    let i2 ← Slice.index_usize turned i
    let i3 ← lift (core.num.I16.wrapping_add i1 i2)
    let a ← Array.update o i i3
    ok (cont (iter1, a))

/-- [rime::steer::add_low]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.add_low_loop
  (iter : core.ops.range.Range Std.Usize) (turned : Slice Std.I16)
  (o : Array Std.I16 64#usize) :
  Result (Array Std.I16 64#usize)
  := do
  loop
    (fun (iter1, o1) => steer.add_low_loop.body turned iter1 o1)
    (iter, o)

/-- [rime::steer::add_low]:
    Source: 'rime/src/steer.rs' -/
@[reducible]
def _root_.rime.steer.add_low
  (turned : Slice Std.I16) (o : Array Std.I16 64#usize) :
  Result (Array Std.I16 64#usize)
  := do
  steer.add_low_loop { start := 0#usize, «end» := 64#usize } turned o

/-- [rime::steer::predicted]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.predicted_loop.body
  (low : Array Std.I16 768#usize) (a : Array Std.U16 256#usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.I16 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    64#usize)) (Array Std.I16 64#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some m =>
    let i ← Array.index_usize a m
    let i1 ← lift (UScalar.cast .Usize i)
    let «from» ← i1 + «at»
    let i2 ← «from» + 64#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I16)) low
        { start := «from», «end» := i2 }
    let o2 ← steer.add_low s o
    ok (cont (iter1, o2))

/-- [rime::steer::predicted]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.predicted_loop
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.I16 768#usize)
  (a : Array Std.U16 256#usize) («at» : Std.Usize) (o : Array Std.I16 64#usize)
  :
  Result (Array Std.I16 64#usize)
  := do
  loop
    (fun (iter1, o1) => steer.predicted_loop.body low a «at» iter1 o1)
    (iter, o)

/-- [rime::steer::predicted]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.predicted
  (low : Array Std.I16 768#usize) (c : arith.Turns)
  (off : Array Std.I16 256#usize) («at» : Std.Usize) :
  Result (Array Std.I16 64#usize)
  := do
  let o := Array.repeat 64#usize 0#i16
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut o)
  let i ← «at» + 64#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.I16)) off
      { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI16 s s1
  let o1 := to_slice_mut_back s2
  steer.predicted_loop { start := 0#usize, «end» := c.count } low c.starts «at»
    o1

/-- [rime::steer::hint_row]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.hint_row_loop.body
  (low : Array Std.I16 768#usize) (c : arith.Turns)
  (off : Array Std.I16 256#usize) (reach : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some m =>
    let i ← 64#usize * m
    let a ← steer.predicted low c off i
    let i1 ← steer.hint_part a reach
    let s1 ← s + i1
    ok (cont (iter1, s1))

/-- [rime::steer::hint_row]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.hint_row_loop
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.I16 768#usize)
  (c : arith.Turns) (off : Array Std.I16 256#usize) (reach : Std.U16)
  (s : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => steer.hint_row_loop.body low c off reach iter1 s1)
    (iter, s)

/-- [rime::steer::hint_row]:
    Source: 'rime/src/steer.rs' -/
@[reducible]
def _root_.rime.steer.hint_row
  (low : Array Std.I16 768#usize) (c : arith.Turns)
  (off : Array Std.I16 256#usize) (reach : Std.U16) :
  Result Std.I64
  := do
  steer.hint_row_loop { start := 0#usize, «end» := 4#usize } low c off reach
    0#i64

/-- [rime::steer::hint_score]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.hint_score_loop.body
  (low : Slice (Array Std.I16 768#usize)) (c : arith.Turns)
  (o : Slice (Array Std.I16 256#usize)) (reach : Std.U16) (best : Std.I64)
  (s : Std.I64) (l : Std.Usize) :
  Result (ControlFlow (Std.I64 × Std.Usize) Std.I64)
  := do
  let i := Slice.len low
  if l < i
  then
    if s < best
    then
      let a ← Slice.index_usize low l
      let a1 ← Slice.index_usize o l
      let i1 ← steer.hint_row a c a1 reach
      let s1 ← s + i1
      let l1 ← l + 1#usize
      ok (cont (s1, l1))
    else ok (done s)
  else ok (done s)

/-- [rime::steer::hint_score]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.hint_score_loop
  (low : Slice (Array Std.I16 768#usize)) (c : arith.Turns)
  (o : Slice (Array Std.I16 256#usize)) (reach : Std.U16) (best : Std.I64)
  (s : Std.I64) (l : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (s1, l1) => steer.hint_score_loop.body low c o reach best s1 l1)
    (s, l)

/-- [rime::steer::hint_score]:
    Source: 'rime/src/steer.rs' -/
@[reducible]
def _root_.rime.steer.hint_score
  (low : Slice (Array Std.I16 768#usize)) (c : arith.Turns)
  (o : Slice (Array Std.I16 256#usize)) (reach : Std.U16) (best : Std.I64) :
  Result Std.I64
  := do
  steer.hint_score_loop low c o reach best 0#i64 0#usize

/-- [rime::steer::flipped]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.flipped_loop.body
  (w1 : Slice (Array Std.I32 256#usize))
  (off : Slice (Array Std.I16 256#usize)) (near : Array Std.Usize 4#usize)
  (mask : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec (Array Std.I32 256#usize))
  (o : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize)) × (alloc.vec.Vec (Array Std.I16 256#usize)))
    ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (Array Std.I16
    256#usize))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (w, o))
  | some e =>
    let i ← mask >>> e
    let i1 ← i % 2#usize
    if i1 = 1#usize
    then
      let i2 ← Array.index_usize near e
      let l ← i2 / 256#usize
      let i3 ← Array.index_usize near e
      let i4 ← i3 % 256#usize
      let a ← Slice.index_usize off l
      let i5 ← Array.index_usize a i4
      let s ← if i5 >= 0#i16
              then ok 1#i32
              else ok (-1)#i32
      let a1 ← Slice.index_usize w1 l
      let i6 ← Array.index_usize a1 i4
      let i7 ← i6 + s
      let i8 ← i7 + 16#i32
      let bucket ← i8 % 16#i32
      let a2 ← Slice.index_usize off l
      let i9 ← Array.index_usize a2 i4
      let i10 ← lift (IScalar.cast .I32 i9)
      let i11 ← 32768#i32 * s
      let i12 ← i10 - i11
      let place ← lift (IScalar.cast .I16 i12)
      let (a3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I32 256#usize)) w l
      let a4 ← Array.update a3 i4 bucket
      let (a5, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I16 256#usize)) o l
      let a6 ← Array.update a5 i4 place
      let v := index_mut_back1 a6
      let v1 := index_mut_back a4
      ok (cont (iter1, v1, v))
    else ok (cont (iter1, w, o))

/-- [rime::steer::flipped]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.flipped_loop
  (iter : core.ops.range.Range Std.Usize)
  (w1 : Slice (Array Std.I32 256#usize))
  (off : Slice (Array Std.I16 256#usize)) (near : Array Std.Usize 4#usize)
  (mask : Std.Usize) (w : alloc.vec.Vec (Array Std.I32 256#usize))
  (o : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (Array
    Std.I16 256#usize)))
  := do
  loop
    (fun (iter1, w2, o1) => steer.flipped_loop.body w1 off near mask iter1 w2
      o1)
    (iter, w, o)

/-- [rime::steer::flipped]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.flipped
  (w1 : Slice (Array Std.I32 256#usize))
  (off : Slice (Array Std.I16 256#usize)) (near : Array Std.Usize 4#usize)
  (mask : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (Array
    Std.I16 256#usize)))
  := do
  let w ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI32) w1
  let o ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneI16) off
  steer.flipped_loop { start := 0#usize, «end» := 4#usize } w1 off near mask w
    o

/-- [rime::steer::size]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.size (x : Std.I32) : Result Std.I32 := do
  if x < 0#i32
  then -. x
  else ok x

/-- [rime::steer::least_but]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.least_but_loop.body
  (off : Slice (Array Std.I16 256#usize)) (a : Std.Usize) (b : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize) (most : Std.I32)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32 × Std.Usize)
    Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a1 ← Slice.index_usize off i
    let i2 ← Array.index_usize a1 i1
    let i3 ← lift (IScalar.cast .I32 i2)
    let s ← steer.size i3
    if s > most
    then
      if p != a
      then
        if p != b
        then
          if p != c
          then ok (cont (iter1, s, p))
          else ok (cont (iter1, most, «at»))
        else ok (cont (iter1, most, «at»))
      else ok (cont (iter1, most, «at»))
    else ok (cont (iter1, most, «at»))

/-- [rime::steer::least_but]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.least_but_loop
  (iter : core.ops.range.Range Std.Usize)
  (off : Slice (Array Std.I16 256#usize)) (a : Std.Usize) (b : Std.Usize)
  (c : Std.Usize) (most : Std.I32) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, most1, at1) => steer.least_but_loop.body off a b c iter1 most1
      at1)
    (iter, most, «at»)

/-- [rime::steer::least_but]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.least_but
  (off : Slice (Array Std.I16 256#usize)) (a : Std.Usize) (b : Std.Usize)
  (c : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len off
  let i1 ← 256#usize * i
  steer.least_but_loop { start := 0#usize, «end» := i1 } off a b c (-1)#i32
    0#usize

/-- [rime::steer::nearest]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.nearest
  (off : Slice (Array Std.I16 256#usize)) :
  Result (Array Std.Usize 4#usize)
  := do
  let i := Slice.len off
  let none1 ← 256#usize * i
  let a ← steer.least_but off none1 none1 none1
  let b ← steer.least_but off a a a
  let c ← steer.least_but off a b b
  let i1 ← steer.least_but off a b c
  ok (Array.make 4#usize [ a, b, c, i1 ])

/-- [rime::steer::cell_row]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.cell_row_loop.body
  (w : Array Std.U16 256#usize) (first : Array Std.U16 768#usize)
  (a0 : Std.Usize) (second : Array Std.U16 768#usize) (a1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w1 : Array Std.I32 256#usize)
  (off : Array Std.I16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize) × (Array Std.I16 256#usize)) ((Array Std.I32 256#usize) × (Array
    Std.I16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w1, off))
  | some i =>
    let i1 ← Array.index_usize w i
    let i2 ← a1 + i
    let i3 ← Array.index_usize second i2
    let i4 ← lift (core.num.U16.wrapping_add i1 i3)
    let i5 ← a0 + i
    let i6 ← Array.index_usize first i5
    let i7 ← lift (core.num.U16.wrapping_add i4 i6)
    let v ← lift (core.num.U16.wrapping_add i7 2048#u16)
    let i8 ← v / 4096#u16
    let i9 ← lift (UScalar.hcast .I32 i8)
    let a ← Array.update w1 i i9
    let i10 ← v % 4096#u16
    let i11 ← lift (UScalar.hcast .I16 i10)
    let i12 ← i11 - 2048#i16
    let i13 ← 8#i16 * i12
    let a2 ← Array.update off i i13
    ok (cont (iter1, a, a2))

/-- [rime::steer::cell_row]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.cell_row_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U16 256#usize)
  (first : Array Std.U16 768#usize) (a0 : Std.Usize)
  (second : Array Std.U16 768#usize) (a1 : Std.Usize)
  (w1 : Array Std.I32 256#usize) (off : Array Std.I16 256#usize) :
  Result ((Array Std.I32 256#usize) × (Array Std.I16 256#usize))
  := do
  loop
    (fun (iter1, w11, off1) => steer.cell_row_loop.body w first a0 second a1
      iter1 w11 off1)
    (iter, w1, off)

/-- [rime::steer::cell_row]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.cell_row
  (w : Array Std.U16 256#usize) (first : Array Std.U16 768#usize)
  (a0 : Std.Usize) (second : Array Std.U16 768#usize) (a1 : Std.Usize) :
  Result ((Array Std.I32 256#usize) × (Array Std.I16 256#usize))
  := do
  let w1 := Array.repeat 256#usize 0#i32
  let off := Array.repeat 256#usize 0#i16
  steer.cell_row_loop { start := 0#usize, «end» := 256#usize } w first a0
    second a1 w1 off

/-- [rime::steer::cells]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.cells_loop.body
  (t : steer.Table) (w : Slice (Array Std.U16 256#usize)) (kappa : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (off : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize)) × (alloc.vec.Vec (Array Std.I16 256#usize)))
    ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (Array Std.I16
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w1, off))
  | some l =>
    let a ← Slice.index_usize w l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) t.first l
    let i ← kappa % 512#usize
    let i1 ← arith.start i
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) t.second l
    let i2 ← kappa / 512#usize
    let i3 ← arith.start i2
    let (a3, b) ← steer.cell_row a a1 i1 a2 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) w1 l
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I16 256#usize)) off l
    let off1 := index_mut_back1 b
    let w11 := index_mut_back a3
    ok (cont (iter1, w11, off1))

/-- [rime::steer::cells]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.cells_loop
  (iter : core.ops.range.Range Std.Usize) (t : steer.Table)
  (w : Slice (Array Std.U16 256#usize)) (kappa : Std.Usize)
  (w1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (off : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (Array
    Std.I16 256#usize)))
  := do
  loop
    (fun (iter1, w11, off1) => steer.cells_loop.body t w kappa iter1 w11 off1)
    (iter, w1, off)

/-- [rime::steer::cells]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.cells
  (t : steer.Table) (w : Slice (Array Std.U16 256#usize)) (kappa : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (Array
    Std.I16 256#usize)))
  := do
  let i := Slice.len w
  let w1 ← arith.zeros i
  let a := Array.repeat 256#usize 0#i16
  let i1 := Slice.len w
  let off ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI16) a
      i1
  let i2 := Slice.len w
  steer.cells_loop { start := 0#usize, «end» := i2 } t w kappa w1 off

/-- [rime::steer::tent]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.tent (u : Std.U8) (top : Std.U8) : Result Std.U8 := do
  let down ← lift (core.num.U8.saturating_sub top u)
  if u < down
  then ok u
  else ok down

/-- [rime::steer::add_steps]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.add_steps_loop.body
  (base : Slice Std.U8) (turned : Slice Std.U8) (cut : Std.U8) (h : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Slice.index_usize base i
    let i2 ← Slice.index_usize turned i
    let i3 ← lift (core.num.U8.wrapping_add i1 i2)
    let i4 ← lift (core.num.U8.wrapping_add i3 cut)
    let i5 ← 2#u8 * cut
    let x ← steer.tent i4 i5
    let i6 ← Array.index_usize sums i
    let i7 ← lift (core.num.U8.saturating_add i6 x)
    let i8 ← 2#u8 * h
    let i9 ← lift (core.num.U8.saturating_sub x i8)
    let i10 ← lift (core.num.U8.saturating_add i7 i9)
    let a ← Array.update sums i i10
    ok (cont (iter1, a))

/-- [rime::steer::add_steps]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.add_steps_loop
  (iter : core.ops.range.Range Std.Usize) (base : Slice Std.U8)
  (turned : Slice Std.U8) (cut : Std.U8) (h : Std.U8)
  (sums : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, sums1) => steer.add_steps_loop.body base turned cut h iter1
      sums1)
    (iter, sums)

/-- [rime::steer::add_steps]:
    Source: 'rime/src/steer.rs' -/
@[reducible]
def _root_.rime.steer.add_steps
  (base : Slice Std.U8) (turned : Slice Std.U8) (cut : Std.U8) (h : Std.U8)
  (sums : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  steer.add_steps_loop { start := 0#usize, «end» := 64#usize } base turned cut
    h sums

/-- [rime::steer::steps_row]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.steps_row_loop.body
  (base : Array Std.U8 256#usize) (turned : Slice Std.U8) (cut : Std.U8)
  (h : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some m =>
    let i ← 64#usize * m
    let i1 ← 64#usize * m
    let i2 ← i1 + 64#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) base
        { start := i, «end» := i2 }
    let i3 ← 64#usize * m
    let i4 ← 64#usize * m
    let i5 ← i4 + 64#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) turned { start := i3, «end» := i5 }
    let sums1 ← steer.add_steps s s1 cut h sums
    ok (cont (iter1, sums1))

/-- [rime::steer::steps_row]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.steps_row_loop
  (iter : core.ops.range.Range Std.Usize) (base : Array Std.U8 256#usize)
  (turned : Slice Std.U8) (cut : Std.U8) (h : Std.U8)
  (sums : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, sums1) => steer.steps_row_loop.body base turned cut h iter1
      sums1)
    (iter, sums)

/-- [rime::steer::steps_row]:
    Source: 'rime/src/steer.rs' -/
@[reducible]
def _root_.rime.steer.steps_row
  (base : Array Std.U8 256#usize) (turned : Slice Std.U8) (cut : Std.U8)
  (h : Std.U8) (sums : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  steer.steps_row_loop { start := 0#usize, «end» := 4#usize } base turned cut h
    sums

/-- [rime::steer::total]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.total_loop.body
  {N : Std.Usize} (sums : Array Std.U8 N)
  (iter : core.ops.range.Range Std.Usize) (s : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize sums i
    let i2 ← lift (UScalar.cast .U32 i1)
    let s1 ← lift (core.num.U32.wrapping_add s i2)
    ok (cont (iter1, s1))

/-- [rime::steer::total]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.total_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U8 N) (s : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, s1) => steer.total_loop.body sums iter1 s1)
    (iter, s)

/-- [rime::steer::total]:
    Source: 'rime/src/steer.rs' -/
@[reducible]
def _root_.rime.steer.total {N : Std.Usize} (sums : Array Std.U8 N) : Result Std.U32 := do
  steer.total_loop { start := 0#usize, «end» := N } sums 0#u32

/-- [rime::steer::closer_floor]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.closer_floor_loop.body
  (base : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) («at» : Std.Usize) (reach : Std.U8)
  (h : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sums : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let a ← Slice.index_usize base l
    let a1 ← Slice.index_usize column l
    let i ← «at» + 256#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a1
        { start := «at», «end» := i }
    let i1 ← reach - h
    let sums1 ← steer.steps_row a s i1 h sums
    ok (cont (iter1, sums1))

/-- [rime::steer::closer_floor]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.closer_floor_loop
  (iter : core.ops.range.Range Std.Usize)
  (base : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) («at» : Std.Usize) (reach : Std.U8)
  (h : Std.U8) (sums : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, sums1) => steer.closer_floor_loop.body base column «at» reach
      h iter1 sums1)
    (iter, sums)

/-- [rime::steer::closer_floor]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.closer_floor
  (base : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) («at» : Std.Usize) (reach : Std.U8)
  :
  Result Std.U32
  := do
  let h ← reach / 5#u8
  let sums := Array.repeat 64#usize 0#u8
  let i := Slice.len base
  let sums1 ←
    steer.closer_floor_loop { start := 0#usize, «end» := i } base column «at»
      reach h sums
  let i1 ← lift (UScalar.cast .U32 h)
  let i2 ← 4#u32 * i1
  let i3 ← steer.total sums1
  i2 * i3

/-- [rime::steer::squares]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.squares_loop.body
  (t : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (s : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize t i
    let i2 ← lift (UScalar.hcast .I16 i1)
    let x ← lift (IScalar.cast .I32 i2)
    let i3 ← lift (core.num.I32.wrapping_mul x x)
    let s1 ← lift (core.num.I32.wrapping_add s i3)
    ok (cont (iter1, s1))

/-- [rime::steer::squares]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.squares_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U8 256#usize)
  (s : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, s1) => steer.squares_loop.body t iter1 s1)
    (iter, s)

/-- [rime::steer::squares]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.squares (t : Array Std.U8 256#usize) : Result Std.U32 := do
  let s ← steer.squares_loop { start := 0#usize, «end» := 256#usize } t 0#i32
  ok (IScalar.hcast .U32 s)

/-- [rime::steer::closeness]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.closeness (g : Std.U8) (reach : Std.U8) : Result Std.U8 := do
  let back ← lift (core.num.U8.wrapping_sub 0#u8 g)
  let size ← if g < back
             then ok g
             else ok back
  ok (core.num.U8.saturating_sub reach size)

/-- [rime::steer::row_score]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.row_score_loop.body
  (base : Array Std.U8 256#usize) (reach : Std.U8) (turned : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (Array Std.U8 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let i1 ← Array.index_usize base i
    let i2 ← Slice.index_usize turned i
    let i3 ← lift (core.num.U8.wrapping_add i1 i2)
    let i4 ← steer.closeness i3 reach
    let a ← Array.update t i i4
    ok (cont (iter1, a))

/-- [rime::steer::row_score]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.row_score_loop
  (iter : core.ops.range.Range Std.Usize) (base : Array Std.U8 256#usize)
  (reach : Std.U8) (turned : Slice Std.U8) (t : Array Std.U8 256#usize) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, t1) => steer.row_score_loop.body base reach turned iter1 t1)
    (iter, t)

/-- [rime::steer::row_score]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.row_score
  (base : Array Std.U8 256#usize) (column : Array Std.U8 768#usize)
  («at» : Std.Usize) (reach : Std.U8) :
  Result Std.U32
  := do
  let i ← «at» + 256#usize
  let turned ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) column
      { start := «at», «end» := i }
  let t := Array.repeat 256#usize 0#u8
  let t1 ←
    steer.row_score_loop { start := 0#usize, «end» := 256#usize } base reach
      turned t
  steer.squares t1

/-- [rime::steer::shift_score]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.shift_score_loop.body
  (base : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) («at» : Std.Usize) (reach : Std.U8)
  (best : Std.U32) (s : Std.U32) (l : Std.Usize) :
  Result (ControlFlow (Std.U32 × Std.Usize) Std.U32)
  := do
  let i := Slice.len base
  if l < i
  then
    if s < best
    then
      let a ← Slice.index_usize base l
      let a1 ← Slice.index_usize column l
      let i1 ← steer.row_score a a1 «at» reach
      let s1 ← s + i1
      let l1 ← l + 1#usize
      ok (cont (s1, l1))
    else ok (done s)
  else ok (done s)

/-- [rime::steer::shift_score]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.shift_score_loop
  (base : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) («at» : Std.Usize) (reach : Std.U8)
  (best : Std.U32) (s : Std.U32) (l : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (s1, l1) => steer.shift_score_loop.body base column «at» reach best s1
      l1)
    (s, l)

/-- [rime::steer::shift_score]:
    Source: 'rime/src/steer.rs' -/
@[reducible]
def _root_.rime.steer.shift_score
  (base : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) («at» : Std.Usize) (reach : Std.U8)
  (best : Std.U32) :
  Result Std.U32
  := do
  steer.shift_score_loop base column «at» reach best 0#u32 0#usize

/-- [rime::steer::score]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.score
  (base : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) (kappa : Std.Usize)
  (reach : Std.U8) (best : Std.U32) :
  Result Std.U32
  := do
  let k := Slice.len column
  let e ← kappa / 512#usize
  let i ← kappa % 512#usize
  let «at» ← arith.start i
  let i1 ← k * e
  let i2 ← e + 1#usize
  let i3 ← k * i2
  let rows ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      (Array Std.U8 256#usize)) base { start := i1, «end» := i3 }
  let floor ← steer.closer_floor rows column «at» reach
  if floor >= best
  then ok floor
  else steer.shift_score rows column «at» reach best

/-- [rime::steer::lowest]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.lowest_loop.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some p =>
    let i ← Slice.index_usize x p
    let i1 ← Slice.index_usize x «at»
    if i < i1
    then ok (cont (iter1, p))
    else ok (cont (iter1, «at»))

/-- [rime::steer::lowest]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.lowest_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => steer.lowest_loop.body x iter1 at1)
    (iter, «at»)

/-- [rime::steer::lowest]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.lowest (x : Slice Std.U32) : Result Std.Usize := do
  let i := Slice.len x
  steer.lowest_loop { start := 0#usize, «end» := i } x 0#usize

/-- [rime::steer::add_tents]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.add_tents_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (turned : Slice Std.U8) (top : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sa : Array Std.U8 32#usize)
  (sb : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × (Array Std.U8 32#usize)) ((Array Std.U8 32#usize) × (Array
    Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sa, sb))
  | some i =>
    let i1 ← Array.index_usize sa i
    let i2 ← Slice.index_usize a i
    let i3 ← Slice.index_usize turned i
    let i4 ← lift (core.num.U8.wrapping_add i2 i3)
    let i5 ← steer.tent i4 top
    let i6 ← lift (core.num.U8.saturating_add i1 i5)
    let a1 ← Array.update sa i i6
    let i7 ← Array.index_usize sb i
    let i8 ← Slice.index_usize b i
    let i9 ← Slice.index_usize turned i
    let i10 ← lift (core.num.U8.wrapping_add i8 i9)
    let i11 ← steer.tent i10 top
    let i12 ← lift (core.num.U8.saturating_add i7 i11)
    let a2 ← Array.update sb i i12
    ok (cont (iter1, a1, a2))

/-- [rime::steer::add_tents]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.add_tents_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (turned : Slice Std.U8) (top : Std.U8) (sa : Array Std.U8 32#usize)
  (sb : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, sa1, sb1) => steer.add_tents_loop.body a b turned top iter1
      sa1 sb1)
    (iter, sa, sb)

/-- [rime::steer::add_tents]:
    Source: 'rime/src/steer.rs' -/
@[reducible]
def _root_.rime.steer.add_tents
  (a : Slice Std.U8) (b : Slice Std.U8) (turned : Slice Std.U8) (top : Std.U8)
  (sa : Array Std.U8 32#usize) (sb : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  steer.add_tents_loop { start := 0#usize, «end» := 32#usize } a b turned top
    sa sb

/-- [rime::steer::add_row]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.add_row_loop.body
  (a : Array Std.U8 256#usize) (b : Array Std.U8 256#usize)
  (turned : Slice Std.U8) (top : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sa : Array Std.U8 32#usize)
  (sb : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × (Array Std.U8 32#usize)) ((Array Std.U8 32#usize) × (Array
    Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sa, sb))
  | some m =>
    let «from» ← 32#usize * m
    let i ← 32#usize * m
    let «to» ← i + 32#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := «from», «end» := «to» }
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) b
        { start := «from», «end» := «to» }
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) turned { start := «from», «end» := «to» }
    let (sa1, sb1) ← steer.add_tents s s1 s2 top sa sb
    ok (cont (iter1, sa1, sb1))

/-- [rime::steer::add_row]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.add_row_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 256#usize)
  (b : Array Std.U8 256#usize) (turned : Slice Std.U8) (top : Std.U8)
  (sa : Array Std.U8 32#usize) (sb : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, sa1, sb1) => steer.add_row_loop.body a b turned top iter1 sa1
      sb1)
    (iter, sa, sb)

/-- [rime::steer::add_row]:
    Source: 'rime/src/steer.rs' -/
@[reducible]
def _root_.rime.steer.add_row
  (a : Array Std.U8 256#usize) (b : Array Std.U8 256#usize)
  (turned : Slice Std.U8) (top : Std.U8) (sa : Array Std.U8 32#usize)
  (sb : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  steer.add_row_loop { start := 0#usize, «end» := 8#usize } a b turned top sa
    sb

/-- [rime::steer::tents]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.tents_loop.body
  (a : Slice (Array Std.U8 256#usize)) (b : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) («at» : Std.Usize) (top : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sa : Array Std.U8 32#usize)
  (sb : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize) × (Array Std.U8 32#usize)) ((Array Std.U8 32#usize) × (Array
    Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sa, sb))
  | some l =>
    let a1 ← Slice.index_usize a l
    let a2 ← Slice.index_usize b l
    let a3 ← Slice.index_usize column l
    let i ← «at» + 256#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a3
        { start := «at», «end» := i }
    let (sa1, sb1) ← steer.add_row a1 a2 s top sa sb
    ok (cont (iter1, sa1, sb1))

/-- [rime::steer::tents]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.tents_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U8 256#usize))
  (b : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) («at» : Std.Usize) (top : Std.U8)
  (sa : Array Std.U8 32#usize) (sb : Array Std.U8 32#usize) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, sa1, sb1) => steer.tents_loop.body a b column «at» top iter1
      sa1 sb1)
    (iter, sa, sb)

/-- [rime::steer::tents]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.tents
  (a : Slice (Array Std.U8 256#usize)) (b : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) («at» : Std.Usize) (top : Std.U8) :
  Result (Std.U32 × Std.U32)
  := do
  let sa := Array.repeat 32#usize 0#u8
  let sb := Array.repeat 32#usize 0#u8
  let i := Slice.len a
  let (sa1, sb1) ←
    steer.tents_loop { start := 0#usize, «end» := i } a b column «at» top sa sb
  let i1 ← steer.total sa1
  let i2 ← steer.total sb1
  ok (i1, i2)

/-- [rime::steer::lift_row]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.lift_row_loop.body
  (base : Array Std.U8 256#usize) (cut : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (o : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (Array Std.U8 256#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize base i
    let i2 ← lift (core.num.U8.wrapping_add i1 cut)
    let a ← Array.update o i i2
    ok (cont (iter1, a))

/-- [rime::steer::lift_row]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.lift_row_loop
  (iter : core.ops.range.Range Std.Usize) (base : Array Std.U8 256#usize)
  (cut : Std.U8) (o : Array Std.U8 256#usize) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, o1) => steer.lift_row_loop.body base cut iter1 o1)
    (iter, o)

/-- [rime::steer::lift_row]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.lift_row
  (base : Array Std.U8 256#usize) (cut : Std.U8) :
  Result (Array Std.U8 256#usize)
  := do
  let o := Array.repeat 256#usize 0#u8
  steer.lift_row_loop { start := 0#usize, «end» := 256#usize } base cut o

/-- [rime::steer::lift]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.lift_loop.body
  (base : Slice (Array Std.U8 256#usize)) (cut : Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (o : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some l =>
    let a ← Slice.index_usize base l
    let a1 ← steer.lift_row a cut
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 256#usize)) o l
    let o2 := index_mut_back a1
    ok (cont (iter1, o2))

/-- [rime::steer::lift]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.lift_loop
  (iter : core.ops.range.Range Std.Usize)
  (base : Slice (Array Std.U8 256#usize)) (cut : Std.U8)
  (o : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, o1) => steer.lift_loop.body base cut iter1 o1)
    (iter, o)

/-- [rime::steer::lift]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.lift
  (base : Slice (Array Std.U8 256#usize)) (cut : Std.U8) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u8
  let i := Slice.len base
  let o ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU8) a
      i
  let i1 := Slice.len base
  steer.lift_loop { start := 0#usize, «end» := i1 } base cut o

/-- [rime::steer::floors]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.floors_loop.body
  (column : Slice (Array Std.U8 768#usize)) (reach : Std.U8) (h : Std.U8)
  (k : Std.Usize) (lifted : alloc.vec.Vec (Array Std.U8 256#usize))
  (iter : core.ops.range.Range Std.Usize) (o : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some p =>
    let i ← p / 512#usize
    let e ← 2#usize * i
    let turn ← p % 512#usize
    let i1 ← k * e
    let i2 ← e + 1#usize
    let i3 ← k * i2
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 256#usize)) lifted { start := i1, «end» := i3 }
    let i4 ← e + 1#usize
    let i5 ← k * i4
    let i6 ← e + 2#usize
    let i7 ← k * i6
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U8 256#usize)) lifted { start := i5, «end» := i7 }
    let i8 ← arith.start turn
    let i9 ← reach - h
    let i10 ← 2#u8 * i9
    let (x, y) ← steer.tents a b column i8 i10
    let i11 ← lift (UScalar.cast .U32 h)
    let i12 ← 4#u32 * i11
    let x1 ← i12 * x
    let i13 ← lift (UScalar.cast .U32 h)
    let i14 ← 4#u32 * i13
    let y1 ← i14 * y
    let i15 ← 512#usize * e
    let i16 ← i15 + turn
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) o
        i16
    let o2 := index_mut_back x1
    let i17 ← e + 1#usize
    let i18 ← 512#usize * i17
    let i19 ← i18 + turn
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        o2 i19
    let o3 := index_mut_back1 y1
    ok (cont (iter1, o3))

/-- [rime::steer::floors]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.floors_loop
  (iter : core.ops.range.Range Std.Usize)
  (column : Slice (Array Std.U8 768#usize)) (reach : Std.U8) (h : Std.U8)
  (k : Std.Usize) (lifted : alloc.vec.Vec (Array Std.U8 256#usize))
  (o : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, o1) => steer.floors_loop.body column reach h k lifted iter1
      o1)
    (iter, o)

/-- [rime::steer::floors]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.floors
  (base : Slice (Array Std.U8 256#usize))
  (column : Slice (Array Std.U8 768#usize)) (reach : Std.U8) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let h ← reach / 3#u8
  let k := Slice.len column
  let i ← reach - h
  let lifted ← steer.lift base i
  let o ← alloc.vec.from_elem core.clone.CloneU32 0#u32 4096#usize
  steer.floors_loop { start := 0#usize, «end» := 2048#usize } column reach h k
    lifted o

/-- [rime::steer::co]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.co (v : Std.U16) : Result Std.U8 := do
  let i ← lift (core.num.U16.wrapping_add v 8#u16)
  let i1 ← i >>> 4#i32
  ok (UScalar.cast .U8 i1)

/-- [rime::steer::base_row]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.base_row_loop.body
  (w : Array Std.U16 256#usize) (column : Array Std.U16 768#usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.U8 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize)) (Array Std.U8 256#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize w i
    let i2 ← «at» + i
    let i3 ← Array.index_usize column i2
    let i4 ← lift (core.num.U16.wrapping_add i1 i3)
    let i5 ← steer.co i4
    let i6 ← lift (i5 ^^^ 128#u8)
    let a ← Array.update o i i6
    ok (cont (iter1, a))

/-- [rime::steer::base_row]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.base_row_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U16 256#usize)
  (column : Array Std.U16 768#usize) («at» : Std.Usize)
  (o : Array Std.U8 256#usize) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, o1) => steer.base_row_loop.body w column «at» iter1 o1)
    (iter, o)

/-- [rime::steer::base_row]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.base_row
  (w : Array Std.U16 256#usize) (column : Array Std.U16 768#usize)
  («at» : Std.Usize) :
  Result (Array Std.U8 256#usize)
  := do
  let o := Array.repeat 256#usize 0#u8
  steer.base_row_loop { start := 0#usize, «end» := 256#usize } w column «at» o

/-- [rime::steer::bases]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.bases_loop.body
  (t : steer.Table) (w : Slice (Array Std.U16 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (o : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some p =>
    let i := Slice.len w
    let i1 ← p % i
    let a ← Slice.index_usize w i1
    let i2 := Slice.len w
    let i3 ← p % i2
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) t.second i3
    let i4 := Slice.len w
    let i5 ← p / i4
    let i6 ← arith.start i5
    let a2 ← steer.base_row a a1 i6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 256#usize)) o p
    let o2 := index_mut_back a2
    ok (cont (iter1, o2))

/-- [rime::steer::bases]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.bases_loop
  (iter : core.ops.range.Range Std.Usize) (t : steer.Table)
  (w : Slice (Array Std.U16 256#usize))
  (o : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, o1) => steer.bases_loop.body t w iter1 o1)
    (iter, o)

/-- [rime::steer::bases]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.bases
  (t : steer.Table) (w : Slice (Array Std.U16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u8
  let i := Slice.len w
  let i1 ← 8#usize * i
  let o ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU8) a
      i1
  let i2 := Slice.len w
  let i3 ← 8#usize * i2
  steer.bases_loop { start := 0#usize, «end» := i3 } t w o

/-- [rime::steer::best_offset]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.best_offset_loop.body
  (v : alloc.vec.Vec (Array Std.U8 768#usize)) (reach : Std.U8)
  (base : alloc.vec.Vec (Array Std.U8 256#usize))
  (floor : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (best : Std.U32) (kappa : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kappa)
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) floor
        p
    if i < best
    then
      let s := alloc.vec.Vec.deref base
      let s1 := alloc.vec.Vec.deref v
      let s2 ← steer.score s s1 p reach best
      if s2 < best
      then
        let kappa1 ← lift (UScalar.cast .U32 p)
        ok (cont (iter1, s2, kappa1))
      else ok (cont (iter1, best, kappa))
    else ok (cont (iter1, best, kappa))

/-- [rime::steer::best_offset]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.best_offset_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 768#usize)) (reach : Std.U8)
  (base : alloc.vec.Vec (Array Std.U8 256#usize))
  (floor : alloc.vec.Vec Std.U32) (best : Std.U32) (kappa : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, best1, kappa1) => steer.best_offset_loop.body v reach base
      floor iter1 best1 kappa1)
    (iter, best, kappa)

/-- [rime::steer::best_offset]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.best_offset
  (level : params.Level) (t : steer.Table) (hidden : Std.U64)
  (w : Slice (Array Std.U16 256#usize)) :
  Result Std.U32
  := do
  let i ← hidden * hidden
  let i1 ← lift (UScalar.cast .U64 level.tau)
  let i2 ← 1#u64 <<< 26#i32
  let i3 ← i1 * i2
  let i4 ← i3 / 12#u64
  let i5 ← i + i4
  let total ← arith.isqrt i5
  let i6 ← total * 24#u64
  let i7 ← i6 / 10#u64
  let i8 ← i7 * 4096#u64
  let i9 ← steer.Q / 2#u64
  let i10 ← i8 + i9
  let i11 ← i10 / steer.Q
  let reach ← lift (UScalar.cast .U8 i11)
  let base ← steer.bases t w
  let s := alloc.vec.Vec.deref base
  let s1 := alloc.vec.Vec.deref t.coarse
  let floor ← steer.floors s s1 reach
  let s2 := alloc.vec.Vec.deref base
  let s3 := alloc.vec.Vec.deref t.coarse
  let s4 := alloc.vec.Vec.deref floor
  let i12 ← steer.lowest s4
  let i13 ← steer.score s2 s3 i12 reach core.num.U32.MAX
  let best ← i13 + 1#u32
  steer.best_offset_loop { start := 0#usize, «end» := 4096#usize } t.coarse
    reach base floor best 0#u32

/-- [rime::steer::steer]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.steer_loop.body
  (level : params.Level) (t : steer.Table) (filter : Std.I64)
  (mu : Array Std.U8 64#usize) (kappa : Std.U32)
  (w1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (off : alloc.vec.Vec (Array Std.I16 256#usize))
  (near : Array Std.Usize 4#usize) (reach : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (best : Std.I64)
  (pick : Option steer.Pick) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64 × (Option
    steer.Pick)) (Option steer.Pick))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pick)
  | some mask =>
    let s := alloc.vec.Vec.deref w1
    let s1 := alloc.vec.Vec.deref off
    let (w, o1) ← steer.flipped s s1 near mask
    let next ← steer.candidate level mu kappa w
    let s2 := alloc.vec.Vec.deref t.low
    let t1 ← arith.turns next.c
    let s3 := alloc.vec.Vec.deref o1
    let score ← steer.hint_score s2 t1 s3 reach best
    if score < best
    then
      let b ← steer.admissible level filter next.c
      if b
      then ok (cont (iter1, score, some next))
      else ok (cont (iter1, best, pick))
    else ok (cont (iter1, best, pick))

/-- [rime::steer::steer]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.steer_loop
  (iter : core.ops.range.Range Std.Usize) (level : params.Level)
  (t : steer.Table) (filter : Std.I64) (mu : Array Std.U8 64#usize)
  (kappa : Std.U32) (w1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (off : alloc.vec.Vec (Array Std.I16 256#usize))
  (near : Array Std.Usize 4#usize) (reach : Std.U16) (best : Std.I64)
  (pick : Option steer.Pick) :
  Result (Option steer.Pick)
  := do
  loop
    (fun (iter1, best1, pick1) => steer.steer_loop.body level t filter mu kappa
      w1 off near reach iter1 best1 pick1)
    (iter, best, pick)

/-- [rime::steer::steer]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.steer
  (level : params.Level) (t : steer.Table) (hidden : Std.U64)
  (filter : Std.I64) (choices : Std.Usize) (mu : Array Std.U8 64#usize)
  (w : Slice (Array Std.I32 256#usize)) :
  Result (Option steer.Pick)
  := do
  let phased ← steer.vec_phases w
  let s := alloc.vec.Vec.deref phased
  let kappa ← steer.best_offset level t hidden s
  let s1 := alloc.vec.Vec.deref phased
  let i ← lift (UScalar.cast .Usize kappa)
  let (w1, off) ← steer.cells t s1 i
  let s2 := alloc.vec.Vec.deref off
  let near ← steer.nearest s2
  let i1 ← hidden * 24#u64
  let i2 ← i1 / 10#u64
  let i3 ← 1#u64 <<< 19#i32
  let i4 ← i2 * i3
  let i5 ← i4 / steer.Q
  let reach ← lift (UScalar.cast .U16 i5)
  steer.steer_loop { start := 0#usize, «end» := choices } level t filter mu
    kappa w1 off near reach core.num.I64.MAX none

/-- [rime::steer::fine]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.fine (x : Std.I32) : Result Std.I16 := do
  let i ← lift (IScalar.cast .I64 x)
  let i1 ← lift (UScalar.hcast .I64 steer.Q)
  let i2 ← i + i1
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← 1#u64 <<< 19#i32
  let i5 ← i3 * i4
  let i6 ← steer.Q / 2#u64
  let i7 ← i5 + i6
  let i8 ← i7 / steer.Q
  let i9 ← lift (UScalar.hcast .I64 i8)
  let i10 ← 1#i64 <<< 19#i32
  let i11 ← i9 - i10
  ok (IScalar.cast .I16 i11)

/-- [rime::steer::low_row]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.low_row_loop.body
  (p : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.I16 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    768#usize)) (Array Std.I16 768#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize p i
    let v ← steer.fine i1
    let i2 ← -. v
    let o2 ← Array.update o i i2
    let i3 ← 256#usize + i
    let o3 ← Array.update o2 i3 v
    let i4 ← 512#usize + i
    let i5 ← -. v
    let a ← Array.update o3 i4 i5
    ok (cont (iter1, a))

/-- [rime::steer::low_row]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.low_row_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (o : Array Std.I16 768#usize) :
  Result (Array Std.I16 768#usize)
  := do
  loop
    (fun (iter1, o1) => steer.low_row_loop.body p iter1 o1)
    (iter, o)

/-- [rime::steer::low_row]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.low_row
  (p : Array Std.I32 256#usize) : Result (Array Std.I16 768#usize) := do
  let o := Array.repeat 768#usize 0#i16
  steer.low_row_loop { start := 0#usize, «end» := 256#usize } p o

/-- [rime::steer::coarse_row]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.coarse_row_loop.body
  (r : Array Std.U16 768#usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.U8 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    768#usize)) (Array Std.U8 768#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize r i
    let i2 ← steer.co i1
    let a ← Array.update o i i2
    ok (cont (iter1, a))

/-- [rime::steer::coarse_row]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.coarse_row_loop
  (iter : core.ops.range.Range Std.Usize) (r : Array Std.U16 768#usize)
  (o : Array Std.U8 768#usize) :
  Result (Array Std.U8 768#usize)
  := do
  loop
    (fun (iter1, o1) => steer.coarse_row_loop.body r iter1 o1)
    (iter, o)

/-- [rime::steer::coarse_row]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.coarse_row
  (r : Array Std.U16 768#usize) : Result (Array Std.U8 768#usize) := do
  let o := Array.repeat 768#usize 0#u8
  steer.coarse_row_loop { start := 0#usize, «end» := 768#usize } r o

/-- [rime::steer::column_row]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.column_row_loop.body
  (a : Array Std.U16 256#usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.U16 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    768#usize)) (Array Std.U16 768#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (core.num.U16.wrapping_sub 0#u16 i1)
    let o2 ← Array.update o i i2
    let i3 ← Array.index_usize a i
    let i4 ← 256#usize + i
    let o3 ← Array.update o2 i4 i3
    let i5 ← Array.index_usize a i
    let i6 ← lift (core.num.U16.wrapping_sub 0#u16 i5)
    let i7 ← 512#usize + i
    let a1 ← Array.update o3 i7 i6
    ok (cont (iter1, a1))

/-- [rime::steer::column_row]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.column_row_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U16 256#usize)
  (o : Array Std.U16 768#usize) :
  Result (Array Std.U16 768#usize)
  := do
  loop
    (fun (iter1, o1) => steer.column_row_loop.body a iter1 o1)
    (iter, o)

/-- [rime::steer::column_row]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.column_row
  (p : Array Std.I32 256#usize) : Result (Array Std.U16 768#usize) := do
  let a ← steer.phases p
  let o := Array.repeat 768#usize 0#u16
  steer.column_row_loop { start := 0#usize, «end» := 256#usize } a o

/-- [rime::steer::table]: loop body 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime.steer.table_loop.body
  (i : Std.Usize) (i1 : Std.Usize)
  (a : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize)
  (t0 : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U16 768#usize))
  (v1 : alloc.vec.Vec (Array Std.U16 768#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 768#usize))
  (v3 : alloc.vec.Vec (Array Std.I16 768#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 768#usize)) × (alloc.vec.Vec (Array Std.U16 768#usize)) ×
    (alloc.vec.Vec (Array Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.I16
    768#usize))) ((alloc.vec.Vec (Array Std.U16 768#usize)) × (alloc.vec.Vec
    (Array Std.U16 768#usize)) × (alloc.vec.Vec (Array Std.U8 768#usize)) ×
    (alloc.vec.Vec (Array Std.I16 768#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2, v3))
  | some l =>
    let a1 ← fips.entry { k := i, l := i1, rows := a } l 0#usize
    let a2 ← steer.column_row a1
    let v4 ← alloc.vec.Vec.push v a2
    let a3 ← fips.entry { k := i, l := i1, rows := a } l 1#usize
    let a4 ← steer.column_row a3
    let v5 ← alloc.vec.Vec.push v1 a4
    let a5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) v4 l
    let a6 ← steer.coarse_row a5
    let v6 ← alloc.vec.Vec.push v2 a6
    let a7 ← Slice.index_usize t0 l
    let a8 ← steer.low_row a7
    let v7 ← alloc.vec.Vec.push v3 a8
    ok (cont (iter1, v4, v5, v6, v7))

/-- [rime::steer::table]: loop 0:
    Source: 'rime/src/steer.rs' -/
@[rust_loop]
def _root_.rime.steer.table_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize)
  (t0 : Slice (Array Std.I32 256#usize))
  (v : alloc.vec.Vec (Array Std.U16 768#usize))
  (v1 : alloc.vec.Vec (Array Std.U16 768#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 768#usize))
  (v3 : alloc.vec.Vec (Array Std.I16 768#usize)) :
  Result ((alloc.vec.Vec (Array Std.U16 768#usize)) × (alloc.vec.Vec (Array
    Std.U16 768#usize)) × (alloc.vec.Vec (Array Std.U8 768#usize)) ×
    (alloc.vec.Vec (Array Std.I16 768#usize)))
  := do
  loop
    (fun (iter1, v4, v5, v6, v7) => steer.table_loop.body i i1 a t0 iter1 v4 v5
      v6 v7)
    (iter, v, v1, v2, v3)

/-- [rime::steer::table]:
    Source: 'rime/src/steer.rs' -/
def _root_.rime.steer.table
  (a : mldsa.ring.Matrix) (t0 : Slice (Array Std.I32 256#usize)) :
  Result steer.Table
  := do
  let (v, v1, v2, v3) ←
    steer.table_loop { start := 0#usize, «end» := a.k } a.k a.l a.rows t0
      (alloc.vec.Vec.new (Array Std.U16 768#usize)) (alloc.vec.Vec.new (Array
      Std.U16 768#usize)) (alloc.vec.Vec.new (Array Std.U8 768#usize))
      (alloc.vec.Vec.new (Array Std.I16 768#usize))
  ok { first := v, second := v1, coarse := v2, low := v3 }

end rime
