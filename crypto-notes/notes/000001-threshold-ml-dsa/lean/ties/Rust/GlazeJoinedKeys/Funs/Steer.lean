-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedKeys.Types
import Rust.Std.Extra.AbsI16
import Rust.Std.Extra.IsqrtWords
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::steer::start]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.start (e : Std.Usize) : Result Std.Usize := do
  let i ← 768#usize - e
  i % 512#usize

/-- [glaze_joined::steer::DROP]
    Source: 'glaze/joined/src/steer.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.steer.DROP : Std.U32 := 6#u32

/-- [glaze_joined::steer::EDGE]
    Source: 'glaze/joined/src/steer.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.steer.EDGE : Result Std.I16 := do
  let i ← glaze.params.Q - 1#i64
  let i1 ← i / 32#i64
  let i2 ← i1 >>> steer.DROP
  ok (IScalar.cast .I16 i2)

/-- [glaze_joined::steer::hints]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.hints_loop0_loop0.body
  (part : Slice Std.I16) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← Slice.index_usize part i
    let i3 ← lift (core.num.I16.wrapping_add i1 i2)
    let a ← Array.update x i i3
    ok (cont (iter1, a))

/-- [glaze_joined::steer::hints]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.hints_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I16 128#usize)
  (part : Slice Std.I16) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, x1) => steer.hints_loop0_loop0.body part iter1 x1)
    (iter, x)

/-- [glaze_joined::steer::hints]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.hints_loop0.body
  (t0 : Array Std.I16 768#usize) (a : Array Std.U16 64#usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some n =>
    let i ← Array.index_usize a n
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← steer.start i1
    let i3 ← i2 + «at»
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.I16)) t0
        { start := i3 }
    let part ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.I16) s
        { «end» := 128#usize }
    let x1 ←
      steer.hints_loop0_loop0 { start := 0#usize, «end» := 128#usize } x part
    ok (cont (iter1, x1))

/-- [glaze_joined::steer::hints]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.hints_loop0
  (iter : core.ops.range.Range Std.Usize) (t0 : Array Std.I16 768#usize)
  (a : Array Std.U16 64#usize) («at» : Std.Usize) (x : Array Std.I16 128#usize)
  :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, x1) => steer.hints_loop0.body t0 a «at» iter1 x1)
    (iter, x)

/-- [glaze_joined::steer::hints]: loop body 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.hints_loop1.body
  (r : Std.I16) (x : Array Std.I16 128#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) (past : Std.I16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32 × Std.I16)
    (Std.I32 × Std.I16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, past))
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← core.num.I16.unsigned_abs i1
    let i3 ← lift (UScalar.hcast .I16 i2)
    let i4 ← steer.EDGE
    let g ← lift (core.num.I16.wrapping_sub i4 i3)
    let i5 ← core.num.I16.unsigned_abs g
    let i6 ← lift (UScalar.hcast .I16 i5)
    let i7 ← lift (core.num.I16.wrapping_sub r i6)
    let close ← core.cmp.Ord.max.trait_default core.cmp.OrdI16 i7 0#i16
    let out ← g >>> 15#i32
    let i8 ← lift (IScalar.cast .I32 close)
    let i9 ← lift (close ^^^ out)
    let i10 ← lift (core.num.I16.wrapping_sub i9 out)
    let i11 ← lift (IScalar.cast .I32 i10)
    let i12 ← lift (core.num.I32.wrapping_mul i8 i11)
    let sum1 ← lift (core.num.I32.wrapping_add sum i12)
    let past1 ← lift (core.num.I16.wrapping_sub past out)
    ok (cont (iter1, sum1, past1))

/-- [glaze_joined::steer::hints]: loop 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.hints_loop1
  (iter : core.ops.range.Range Std.Usize) (r : Std.I16)
  (x : Array Std.I16 128#usize) (sum : Std.I32) (past : Std.I16) :
  Result (Std.I32 × Std.I16)
  := do
  loop
    (fun (iter1, sum1, past1) => steer.hints_loop1.body r x iter1 sum1 past1)
    (iter, sum, past)

/-- [glaze_joined::steer::hints]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.hints
  (low : Slice Std.I16) (t0 : Array Std.I16 768#usize) (b : steer.Ball)
  («at» : Std.Usize) (r : Std.I16) :
  Result Std.U32
  := do
  let x := Array.repeat 128#usize 0#i16
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x)
  let i ← «at» + 128#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I16) low { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI16 s s1
  let x1 := to_slice_mut_back s2
  let x2 ←
    steer.hints_loop0 { start := 0#usize, «end» := b.count } t0 b.powers «at»
      x1
  let (sum, past) ←
    steer.hints_loop1 { start := 0#usize, «end» := 128#usize } r x2 0#i32 0#i16
  let i1 ← lift (IScalar.cast .I32 r)
  let i2 ← 2#i32 * i1
  let i3 ← lift (IScalar.cast .I32 r)
  let i4 ← i2 * i3
  let i5 ← lift (IScalar.cast .I32 past)
  let i6 ← i4 * i5
  let i7 ← lift (core.num.I32.wrapping_add sum i6)
  ok (IScalar.hcast .U32 i7)

/-- [glaze_joined::steer::score]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.score_loop0_loop0.body
  (moves : Slice (Std.Usize × Std.I16)) (choice : Std.Usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.I16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    256#usize)) (Array Std.I16 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some n =>
    let (i, _) ← Slice.index_usize moves n
    let i1 ← i / 256#usize
    if i1 = r
    then
      let i2 ← choice >>> n
      let i3 ← lift (i2 &&& 1#usize)
      if i3 = 1#usize
      then
        let (_, i4) ← Slice.index_usize moves n
        let (i5, _) ← Slice.index_usize moves n
        let i6 ← i5 % 256#usize
        let i7 ← Array.index_usize row i6
        let i8 ← i7 + i4
        let a ← Array.update row i6 i8
        ok (cont (iter1, a))
      else ok (cont (iter1, row))
    else ok (cont (iter1, row))

/-- [glaze_joined::steer::score]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.score_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (moves : Slice (Std.Usize × Std.I16))
  (choice : Std.Usize) (r : Std.Usize) (row : Array Std.I16 256#usize) :
  Result (Array Std.I16 256#usize)
  := do
  loop
    (fun (iter1, row1) => steer.score_loop0_loop0.body moves choice r iter1
      row1)
    (iter, row)

/-- [glaze_joined::steer::score]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.score_loop0.body
  (table : steer.Table) (low : Slice (Array Std.I16 256#usize))
  (moves : Slice (Std.Usize × Std.I16)) (choice : Std.Usize) (b : steer.Ball)
  (bound1 : Std.U64) (sum : Std.U64) (r : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  let i := Slice.len low
  if r < i
  then
    if sum < bound1
    then
      let row ← Slice.index_usize low r
      let i1 := Slice.len moves
      let row1 ←
        steer.score_loop0_loop0 { start := 0#usize, «end» := i1 } moves choice
          r row
      let s ← lift (Array.to_slice row1)
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I16 768#usize)) table.t0 r
      let (_, i2) := table.reach
      let i3 ← steer.hints s a b 0#usize i2
      let i4 ← lift (UScalar.cast .U64 i3)
      let sum1 ← sum + i4
      let s1 ← lift (Array.to_slice row1)
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I16 768#usize)) table.t0 r
      let i5 ← steer.hints s1 a1 b 128#usize i2
      let i6 ← lift (UScalar.cast .U64 i5)
      let sum2 ← sum1 + i6
      let r1 ← r + 1#usize
      ok (cont (sum2, r1))
    else ok (done sum)
  else ok (done sum)

/-- [glaze_joined::steer::score]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.score_loop0
  (table : steer.Table) (low : Slice (Array Std.I16 256#usize))
  (moves : Slice (Std.Usize × Std.I16)) (choice : Std.Usize) (b : steer.Ball)
  (bound1 : Std.U64) (sum : Std.U64) (r : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (sum1, r1) => steer.score_loop0.body table low moves choice b bound1
      sum1 r1)
    (sum, r)

/-- [glaze_joined::steer::score]:
    Source: 'glaze/joined/src/steer.rs' -/
@[reducible]
def _root_.glaze_joined.steer.score
  (table : steer.Table) (low : Slice (Array Std.I16 256#usize))
  (moves : Slice (Std.Usize × Std.I16)) (choice : Std.Usize) (b : steer.Ball)
  (bound1 : Std.U64) :
  Result Std.U64
  := do
  steer.score_loop0 table low moves choice b bound1 0#u64 0#usize

/-- [glaze_joined::steer::admissible]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.admissible_loop0_loop0.body
  (part : Slice Std.I8) (iter : core.ops.range.Range Std.Usize)
  (u : Array Std.I8 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I8
    128#usize)) (Array Std.I8 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some i =>
    let i1 ← Array.index_usize u i
    let i2 ← Slice.index_usize part i
    let i3 ← lift (core.num.I8.wrapping_add i1 i2)
    let a ← Array.update u i i3
    ok (cont (iter1, a))

/-- [glaze_joined::steer::admissible]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.admissible_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.I8 128#usize)
  (part : Slice Std.I8) :
  Result (Array Std.I8 128#usize)
  := do
  loop
    (fun (iter1, u1) => steer.admissible_loop0_loop0.body part iter1 u1)
    (iter, u)

/-- [glaze_joined::steer::admissible]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.admissible_loop0.body
  (a : Array Std.I8 768#usize) (a1 : Array Std.U16 64#usize)
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.I8 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I8
    128#usize)) (Array Std.I8 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some n =>
    let i ← Array.index_usize a1 n
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 % 512#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.I8)) a
        { start := i2 }
    let part ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.I8) s
        { «end» := 128#usize }
    let u1 ←
      steer.admissible_loop0_loop0 { start := 0#usize, «end» := 128#usize } u
        part
    ok (cont (iter1, u1))

/-- [glaze_joined::steer::admissible]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.admissible_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I8 768#usize)
  (a1 : Array Std.U16 64#usize) (u : Array Std.I8 128#usize) :
  Result (Array Std.I8 128#usize)
  := do
  loop
    (fun (iter1, u1) => steer.admissible_loop0.body a a1 iter1 u1)
    (iter, u)

/-- [glaze_joined::steer::admissible]: loop body 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.admissible_loop1.body
  (u : Array Std.I8 128#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize u i
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← Array.index_usize u i
    let i4 ← lift (IScalar.cast .I32 i3)
    let i5 ← lift (core.num.I32.wrapping_mul i2 i4)
    let sum1 ← lift (core.num.I32.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [glaze_joined::steer::admissible]: loop 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.admissible_loop1
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.I8 128#usize)
  (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => steer.admissible_loop1.body u iter1 sum1)
    (iter, sum)

/-- [glaze_joined::steer::admissible]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.admissible
  (format : glaze.params.Format) (b : steer.Ball) : Result Bool := do
  let u := Array.repeat 128#usize 0#i8
  let u1 ←
    steer.admissible_loop0 { start := 0#usize, «end» := b.count } b.c 
      b.powers u
  let sum ←
    steer.admissible_loop1 { start := 0#usize, «end» := 128#usize } u1 0#i32
  let i ← glaze.params.Format.tau format
  let tau ← lift (UScalar.hcast .I64 i)
  let spread ← glaze.params.Format.spread_hundredths format
  let i1 ← lift (IScalar.cast .I64 sum)
  let i2 ← 2#i64 * i1
  let i3 ← Array.index_usize u1 0#usize
  let i4 ← lift (IScalar.cast .I64 i3)
  let i5 ← Array.index_usize u1 0#usize
  let i6 ← lift (IScalar.cast .I64 i5)
  let i7 ← i4 * i6
  let i8 ← i2 - i7
  let i9 ← tau * tau
  let i10 ← i8 - i9
  let i11 ← 10000#i64 * i10
  let i12 ← spread * spread
  ok (i11 <= i12)

/-- [glaze_joined::steer::RATE]
    Source: 'glaze/joined/src/steer.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.steer.RATE : Std.Usize := 136#usize

/-- [glaze_joined::steer::ball]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.ball_loop0.body
  (tau : Std.Usize) (stream : mldsa.keccak.Stream)
  (bytes : Array Std.U8 256#usize) (a : Array Std.I8 768#usize) (n : Std.Usize)
  (t : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U8 256#usize) × (Array
    Std.I8 768#usize) × Std.Usize × Std.Usize) (Array Std.I8 768#usize))
  := do
  if n < tau
  then
    if t < 256#usize
    then
      let (stream1, bytes1) ←
        if t = steer.RATE
        then
          do
          let (s, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) bytes
              { start := steer.RATE }
          let (stream2, s1) ← mldsa.keccak.Stream.squeeze stream s
          let bytes2 := index_mut_back s1
          ok (stream2, bytes2)
        else ok (stream, bytes)
      let i ← Array.index_usize bytes1 t
      let j ← lift (UScalar.cast .Usize i)
      let i1 ← 256#usize - tau
      let i2 ← i1 + n
      let (a1, n1) ←
        if j <= i2
        then
          do
          let i3 ← Array.index_usize a j
          let i4 ← 256#usize - tau
          let i5 ← i4 + n
          let a2 ← Array.update a i5 i3
          let i6 ← n / 8#usize
          let i7 ← Array.index_usize bytes1 i6
          let i8 ← n % 8#usize
          let i9 ← i7 >>> i8
          let i10 ← lift (i9 &&& 1#u8)
          let i11 ← lift (UScalar.hcast .I8 i10)
          let i12 ← 2#i8 * i11
          let i13 ← 1#i8 - i12
          let a3 ← Array.update a2 j i13
          let n2 ← n + 1#usize
          ok (a3, n2)
        else ok (a, n)
      let t1 ← t + 1#usize
      ok (cont (stream1, bytes1, a1, n1, t1))
    else ok (done a)
  else ok (done a)

/-- [glaze_joined::steer::ball]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.ball_loop0
  (tau : Std.Usize) (stream : mldsa.keccak.Stream)
  (bytes : Array Std.U8 256#usize) (a : Array Std.I8 768#usize) (n : Std.Usize)
  (t : Std.Usize) :
  Result (Array Std.I8 768#usize)
  := do
  loop
    (fun (stream1, bytes1, a1, n1, t1) => steer.ball_loop0.body tau stream1
      bytes1 a1 n1 t1)
    (stream, bytes, a, n, t)

/-- [glaze_joined::steer::ball]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.ball_loop1.body
  (a : Array Std.I8 768#usize) (iter : core.ops.range.Range Std.Usize)
  (a1 : Array Std.U16 64#usize) (i : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    64#usize) × Std.Usize) ((Array Std.U16 64#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a1, i))
  | some p =>
    let i1 ← lift (UScalar.cast .U16 p)
    let i2 ← Array.index_usize a p
    let i3 ← lift (IScalar.hcast .U16 i2)
    let i4 ← lift (i3 &&& 256#u16)
    let i5 ← i % 64#usize
    let i6 ← lift (i1 ||| i4)
    let a2 ← Array.update a1 i5 i6
    let i7 ← Array.index_usize a p
    let i8 ← lift (i7 &&& 1#i8)
    let i9 ← lift (IScalar.hcast .Usize i8)
    let i10 ← i + i9
    ok (cont (iter1, a2, i10))

/-- [glaze_joined::steer::ball]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.ball_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I8 768#usize)
  (a1 : Array Std.U16 64#usize) (i : Std.Usize) :
  Result ((Array Std.U16 64#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, a2, i1) => steer.ball_loop1.body a iter1 a2 i1)
    (iter, a1, i)

/-- [glaze_joined::steer::ball]: loop body 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.ball_loop2.body
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I8 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I8
    768#usize)) (Array Std.I8 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some p =>
    let i ← Array.index_usize a p
    let i1 ← lift (core.num.I8.wrapping_sub 0#i8 i)
    let i2 ← 256#usize + p
    let a1 ← Array.update a i2 i1
    let i3 ← Array.index_usize a1 p
    let i4 ← 512#usize + p
    let a2 ← Array.update a1 i4 i3
    ok (cont (iter1, a2))

/-- [glaze_joined::steer::ball]: loop 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.ball_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I8 768#usize) :
  Result (Array Std.I8 768#usize)
  := do
  loop
    (fun (iter1, a1) => steer.ball_loop2.body iter1 a1)
    (iter, a)

/-- [glaze_joined::steer::ball]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.ball
  (c_tilde : Slice Std.U8) (tau : Std.Usize) : Result steer.Ball := do
  let x ← mldsa.keccak.Xof.shake256
  let x1 ← mldsa.keccak.Xof.with x c_tilde
  let stream ← mldsa.keccak.Xof.finish x1
  let bytes := Array.repeat 256#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := steer.RATE }
  let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
  let a := Array.repeat 768#usize 0#i8
  let a1 := Array.repeat 64#usize 0#u16
  let bytes1 := index_mut_back s1
  let a2 ← steer.ball_loop0 tau stream1 bytes1 a 0#usize 8#usize
  let (a3, i) ←
    steer.ball_loop1 { start := 0#usize, «end» := 256#usize } a2 a1 0#usize
  let a4 ← steer.ball_loop2 { start := 0#usize, «end» := 256#usize } a2
  ok { c := a4, powers := a3, count := i }

/-- [glaze_joined::steer::hashes]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.hashes_loop0_loop0.body
  (flips : Slice (Std.Usize × Std.U8)) («from» : Std.Usize) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (here : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done here)
  | some n =>
    let (i, _) ← Slice.index_usize flips n
    if «from» <= i
    then
      let (i1, _) ← Slice.index_usize flips n
      if i1 < «to»
      then let here1 ← alloc.vec.Vec.push here n
           ok (cont (iter1, here1))
      else ok (cont (iter1, here))
    else ok (cont (iter1, here))

/-- [glaze_joined::steer::hashes]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.hashes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (flips : Slice (Std.Usize × Std.U8))
  («from» : Std.Usize) («to» : Std.Usize) (here : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, here1) => steer.hashes_loop0_loop0.body flips «from» «to»
      iter1 here1)
    (iter, here)

/-- [glaze_joined::steer::hashes]: loop body 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.hashes_loop0_loop1_loop0.body
  (flips : Slice (Std.Usize × Std.U8)) («from» : Std.Usize)
  (here : alloc.vec.Vec Std.Usize) (part : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (block : alloc.vec.Vec Std.U8)
  (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.Usize) ((alloc.vec.Vec Std.U8) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (block, bits))
  | some j =>
    let i ← part >>> j
    let i1 ← lift (i &&& 1#usize)
    if i1 = 1#usize
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          here j
      let (_, i3) ← Slice.index_usize flips i2
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          here j
      let (i5, _) ← Slice.index_usize flips i4
      let i6 ← i5 - «from»
      let (i7, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          block i6
      let i8 ← lift (i7 ^^^ i3)
      let i9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          here j
      let i10 ← 1#usize <<< i9
      let bits1 ← lift (bits ||| i10)
      let block1 := index_mut_back i8
      ok (cont (iter1, block1, bits1))
    else ok (cont (iter1, block, bits))

/-- [glaze_joined::steer::hashes]: loop 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.hashes_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (flips : Slice (Std.Usize × Std.U8))
  («from» : Std.Usize) (here : alloc.vec.Vec Std.Usize) (part : Std.Usize)
  (block : alloc.vec.Vec Std.U8) (bits : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.Usize)
  := do
  loop
    (fun (iter1, block1, bits1) => steer.hashes_loop0_loop1_loop0.body flips
      «from» here part iter1 block1 bits1)
    (iter, block, bits)

/-- [glaze_joined::steer::hashes]: loop body 4:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.hashes_loop0_loop1_loop1.body
  (sponges : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize))
  (block : alloc.vec.Vec Std.U8) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (mldsa.keccak.Xof × Std.Usize))) (alloc.vec.Vec (mldsa.keccak.Xof ×
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some s =>
    let (x, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (mldsa.keccak.Xof × Std.Usize)) sponges s
    let x1 ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone x
    let s1 := alloc.vec.Vec.deref block
    let x2 ← mldsa.keccak.Xof.with x1 s1
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (mldsa.keccak.Xof × Std.Usize)) sponges s
    let i1 ← lift (i ||| bits)
    let next1 ← alloc.vec.Vec.push next (x2, i1)
    ok (cont (iter1, next1))

/-- [glaze_joined::steer::hashes]: loop 4:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.hashes_loop0_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sponges : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize))
  (next : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize))
  (block : alloc.vec.Vec Std.U8) (bits : Std.Usize) :
  Result (alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize))
  := do
  loop
    (fun (iter1, next1) => steer.hashes_loop0_loop1_loop1.body sponges block
      bits iter1 next1)
    (iter, next)

/-- [glaze_joined::steer::hashes]: loop body 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.hashes_loop0_loop1.body
  (input : Slice Std.U8) (flips : Slice (Std.Usize × Std.U8))
  (sponges : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize)) («from» : Std.Usize)
  («to» : Std.Usize) (here : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (mldsa.keccak.Xof × Std.Usize))) (alloc.vec.Vec (mldsa.keccak.Xof ×
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some part =>
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) input { start := «from», «end» := «to» }
    let block ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let i := alloc.vec.Vec.len here
    let (block1, bits) ←
      steer.hashes_loop0_loop1_loop0 { start := 0#usize, «end» := i } flips
        «from» here part block 0#usize
    let i1 := alloc.vec.Vec.len sponges
    let next1 ←
      steer.hashes_loop0_loop1_loop1 { start := 0#usize, «end» := i1 } sponges
        next block1 bits
    ok (cont (iter1, next1))

/-- [glaze_joined::steer::hashes]: loop 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.hashes_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (input : Slice Std.U8)
  (flips : Slice (Std.Usize × Std.U8))
  (sponges : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize)) («from» : Std.Usize)
  («to» : Std.Usize) (here : alloc.vec.Vec Std.Usize)
  (next : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize)) :
  Result (alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize))
  := do
  loop
    (fun (iter1, next1) => steer.hashes_loop0_loop1.body input flips sponges
      «from» «to» here iter1 next1)
    (iter, next)

/-- [glaze_joined::steer::hashes]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.hashes_loop0.body
  (input : Slice Std.U8) (flips : Slice (Std.Usize × Std.U8))
  (sponges : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize)) («from» : Std.Usize)
  :
  Result (ControlFlow ((alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize)) ×
    Std.Usize) (alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize)))
  := do
  let i := Slice.len input
  if «from» < i
  then
    let i1 := Slice.len input
    let i2 ← «from» + steer.RATE
    let «to» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let i3 := Slice.len flips
    let here ←
      steer.hashes_loop0_loop0 { start := 0#usize, «end» := i3 } flips «from»
        «to» (alloc.vec.Vec.new Std.Usize)
    let i4 := alloc.vec.Vec.len sponges
    let i5 := alloc.vec.Vec.len here
    let i6 ← i4 <<< i5
    let next := alloc.vec.Vec.with_capacity (mldsa.keccak.Xof × Std.Usize) i6
    let i7 := alloc.vec.Vec.len here
    let i8 ← 1#usize <<< i7
    let next1 ←
      steer.hashes_loop0_loop1 { start := 0#usize, «end» := i8 } input flips
        sponges «from» «to» here next
    ok (cont (next1, «to»))
  else ok (done sponges)

/-- [glaze_joined::steer::hashes]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.hashes_loop0
  (input : Slice Std.U8) (flips : Slice (Std.Usize × Std.U8))
  (sponges : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize)) («from» : Std.Usize)
  :
  Result (alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize))
  := do
  loop
    (fun (sponges1, from1) => steer.hashes_loop0.body input flips sponges1
      from1)
    (sponges, «from»)

/-- [glaze_joined::steer::hashes]: loop body 5:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.hashes_loop1.body
  (bytes : Std.Usize) (sponges : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let (x, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (mldsa.keccak.Xof × Std.Usize)) sponges s
    let x1 ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone x
    let s1 ← mldsa.keccak.Xof.finish x1
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (mldsa.keccak.Xof × Std.Usize)) sponges s
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i
    let (s2, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := bytes }
    let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
    let a1 := index_mut_back1 s3
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [glaze_joined::steer::hashes]: loop 5:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.hashes_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes : Std.Usize)
  (sponges : alloc.vec.Vec (mldsa.keccak.Xof × Std.Usize))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => steer.hashes_loop1.body bytes sponges iter1 out1)
    (iter, out)

/-- [glaze_joined::steer::hashes]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.hashes
  (input : Slice Std.U8) (flips : Slice (Std.Usize × Std.U8))
  (bytes : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let x ← mldsa.keccak.Xof.shake256
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (x, 0#usize) ] : Array
      (mldsa.keccak.Xof × Std.Usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let sponges ← steer.hashes_loop0 input flips ret 0#usize
  let a := Array.repeat 64#usize 0#u8
  let i := alloc.vec.Vec.len sponges
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let i1 := alloc.vec.Vec.len sponges
  steer.hashes_loop1 { start := 0#usize, «end» := i1 } bytes sponges out

/-- [glaze_joined::steer::nearest]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.nearest_loop0_loop0.body
  (size : Std.I32) (near : alloc.vec.Vec (Std.I32 × Std.Usize))
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Std.I32 × Std.Usize)) × Std.Usize)
    (alloc.vec.Vec (Std.I32 × Std.Usize)))
  := do
  if «at» > 0#usize
  then
    let i ← «at» - 1#usize
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.I32 ×
        Std.Usize)) near i
    if i1 < size
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut near)
      let i2 ← «at» - 1#usize
      let s1 ← core.slice.Slice.swap s i2 «at»
      let at1 ← «at» - 1#usize
      let near1 := deref_mut_back s1
      ok (cont (near1, at1))
    else ok (done near)
  else ok (done near)

/-- [glaze_joined::steer::nearest]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.nearest_loop0_loop0
  (near : alloc.vec.Vec (Std.I32 × Std.Usize)) (size : Std.I32)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (Std.I32 × Std.Usize))
  := do
  loop
    (fun (near1, at1) => steer.nearest_loop0_loop0.body size near1 at1)
    (near, «at»)

/-- [glaze_joined::steer::nearest]: loop body 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.nearest_loop0_loop1.body
  (size : Std.I32) (near : alloc.vec.Vec (Std.I32 × Std.Usize))
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Std.I32 × Std.Usize)) × Std.Usize)
    (alloc.vec.Vec (Std.I32 × Std.Usize)))
  := do
  if «at» > 0#usize
  then
    let i ← «at» - 1#usize
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.I32 ×
        Std.Usize)) near i
    if i1 < size
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut near)
      let i2 ← «at» - 1#usize
      let s1 ← core.slice.Slice.swap s i2 «at»
      let at1 ← «at» - 1#usize
      let near1 := deref_mut_back s1
      ok (cont (near1, at1))
    else ok (done near)
  else ok (done near)

/-- [glaze_joined::steer::nearest]: loop 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.nearest_loop0_loop1
  (near : alloc.vec.Vec (Std.I32 × Std.Usize)) (size : Std.I32)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (Std.I32 × Std.Usize))
  := do
  loop
    (fun (near1, at1) => steer.nearest_loop0_loop1.body size near1 at1)
    (near, «at»)

/-- [glaze_joined::steer::nearest]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.nearest_loop0.body
  (lo : Slice (Array Std.I32 256#usize)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (near : alloc.vec.Vec (Std.I32 × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.I32 × Std.Usize))) (alloc.vec.Vec (Std.I32 × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done near)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize lo i
    let i2 ← Array.index_usize a i1
    let size ← core.num.I32.abs i2
    let i3 := alloc.vec.Vec.len near
    if i3 < count
    then
      let i4 ← count - 1#usize
      let near1 ← alloc.vec.Vec.truncate Global near i4
      let near2 ← alloc.vec.Vec.push near1 (size, p)
      let i5 := alloc.vec.Vec.len near2
      let «at» ← i5 - 1#usize
      let near3 ← steer.nearest_loop0_loop0 near2 size «at»
      ok (cont (iter1, near3))
    else
      if count > 0#usize
      then
        let i4 ← count - 1#usize
        let (i5, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.I32 ×
            Std.Usize)) near i4
        if size > i5
        then
          let i6 ← count - 1#usize
          let near1 ← alloc.vec.Vec.truncate Global near i6
          let near2 ← alloc.vec.Vec.push near1 (size, p)
          let i7 := alloc.vec.Vec.len near2
          let «at» ← i7 - 1#usize
          let near3 ← steer.nearest_loop0_loop1 near2 size «at»
          ok (cont (iter1, near3))
        else ok (cont (iter1, near))
      else ok (cont (iter1, near))

/-- [glaze_joined::steer::nearest]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.nearest_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lo : Slice (Array Std.I32 256#usize)) (count : Std.Usize)
  (near : alloc.vec.Vec (Std.I32 × Std.Usize)) :
  Result (alloc.vec.Vec (Std.I32 × Std.Usize))
  := do
  loop
    (fun (iter1, near1) => steer.nearest_loop0.body lo count iter1 near1)
    (iter, near)

/-- [glaze_joined::steer::nearest]: loop body 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.nearest_loop1.body
  (near : alloc.vec.Vec (Std.I32 × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.I32 ×
        Std.Usize)) near n
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [glaze_joined::steer::nearest]: loop 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.nearest_loop1
  (iter : core.ops.range.Range Std.Usize)
  (near : alloc.vec.Vec (Std.I32 × Std.Usize)) (out : alloc.vec.Vec Std.Usize)
  :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => steer.nearest_loop1.body near iter1 out1)
    (iter, out)

/-- [glaze_joined::steer::nearest]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.nearest
  (lo : Slice (Array Std.I32 256#usize)) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let near := alloc.vec.Vec.with_capacity (Std.I32 × Std.Usize) count
  let i := Slice.len lo
  let i1 ← 256#usize * i
  let near1 ←
    steer.nearest_loop0 { start := 0#usize, «end» := i1 } lo count near
  let out := alloc.vec.Vec.with_capacity Std.Usize count
  steer.nearest_loop1 { start := 0#usize, «end» := count } near1 out

/-- [glaze_joined::steer::choose]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.choose_loop0_loop0.body
  (v : Slice (Array Std.U32 256#usize)) (set : mldsa.params.Set)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I32 256#usize))
  (low : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I32 256#usize)) ×
    (alloc.vec.Vec (Array Std.I16 256#usize))) ((alloc.vec.Vec (Array Std.U32
    256#usize)) × (alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec
    (Array Std.I16 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w1, lo, low))
  | some i =>
    let a ← Slice.index_usize v r
    let i1 ← Array.index_usize a i
    let (i2, i3) ← mldsa.round.decompose set i1
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) w1 r
    let a2 ← Array.update a1 i i2
    let (a3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) lo r
    let a4 ← Array.update a3 i i3
    let lo1 := index_mut_back1 a4
    let a5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) lo1 r
    let i4 ← Array.index_usize a5 i
    let i5 ← i4 >>> steer.DROP
    let (a6, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I16 256#usize)) low r
    let i6 ← lift (IScalar.cast .I16 i5)
    let a7 ← Array.update a6 i i6
    let v1 := index_mut_back2 a7
    let v2 := index_mut_back a2
    ok (cont (iter1, v2, lo1, v1))

/-- [glaze_joined::steer::choose]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.choose_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  (set : mldsa.params.Set) (w1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I32 256#usize))
  (low : alloc.vec.Vec (Array Std.I16 256#usize)) (r : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.I32 256#usize)) × (alloc.vec.Vec (Array Std.I16 256#usize)))
  := do
  loop
    (fun (iter1, w11, lo1, low1) => steer.choose_loop0_loop0.body v set r iter1
      w11 lo1 low1)
    (iter, w1, lo, low)

/-- [glaze_joined::steer::choose]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.choose_loop0.body
  (v : Slice (Array Std.U32 256#usize)) (set : mldsa.params.Set)
  (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I32 256#usize))
  (low : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I32 256#usize)) ×
    (alloc.vec.Vec (Array Std.I16 256#usize))) ((alloc.vec.Vec (Array Std.U32
    256#usize)) × (alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec
    (Array Std.I16 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w1, lo, low))
  | some r =>
    let (w11, lo1, low1) ←
      steer.choose_loop0_loop0 { start := 0#usize, «end» := 256#usize } v set
        w1 lo low r
    ok (cont (iter1, w11, lo1, low1))

/-- [glaze_joined::steer::choose]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.choose_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.U32 256#usize))
  (set : mldsa.params.Set) (w1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I32 256#usize))
  (low : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.I32 256#usize)) × (alloc.vec.Vec (Array Std.I16 256#usize)))
  := do
  loop
    (fun (iter1, w11, lo1, low1) => steer.choose_loop0.body v set iter1 w11 lo1
      low1)
    (iter, w1, lo, low)

/-- [glaze_joined::steer::choose]: loop body 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.choose_loop1.body
  (w1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I32 256#usize))
  (near : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (flips : alloc.vec.Vec (Std.Usize × Std.U8))
  (moves : alloc.vec.Vec (Std.Usize × Std.I16)) («to» : alloc.vec.Vec Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.U8)) × (alloc.vec.Vec (Std.Usize × Std.I16)) ×
    (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec (Std.Usize × Std.U8)) ×
    (alloc.vec.Vec (Std.Usize × Std.I16)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (flips, moves, «to»))
  | some n =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        near n
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        near n
    let i1 ← i / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) lo i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        near n
    let i3 ← i2 % 256#usize
    let i4 ← Array.index_usize a i3
    let i5 ← p / 256#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) w1 i5
    let i6 ← p % 256#usize
    let high ← Array.index_usize a1 i6
    if i4 >= 0#i32
    then
      let i7 ← high + 1#u32
      let i8 ← i7 % 16#u32
      let to1 ← alloc.vec.Vec.push «to» i8
      let i9 ← p / 2#usize
      let i10 ← 64#usize + i9
      let i11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) to1
          n
      let i12 ← lift (high ^^^ i11)
      let i13 ← p % 2#usize
      let i14 ← 4#usize * i13
      let i15 ← i12 <<< i14
      let i16 ← lift (UScalar.cast .U8 i15)
      let flips1 ← alloc.vec.Vec.push flips (i10, i16)
      let i17 ← steer.EDGE
      let i18 ← (-2)#i16 * i17
      let moves1 ← alloc.vec.Vec.push moves (p, i18)
      ok (cont (iter1, flips1, moves1, to1))
    else
      let i7 ← high + 15#u32
      let i8 ← i7 % 16#u32
      let to1 ← alloc.vec.Vec.push «to» i8
      let i9 ← p / 2#usize
      let i10 ← 64#usize + i9
      let i11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) to1
          n
      let i12 ← lift (high ^^^ i11)
      let i13 ← p % 2#usize
      let i14 ← 4#usize * i13
      let i15 ← i12 <<< i14
      let i16 ← lift (UScalar.cast .U8 i15)
      let flips1 ← alloc.vec.Vec.push flips (i10, i16)
      let i17 ← steer.EDGE
      let i18 ← 2#i16 * i17
      let moves1 ← alloc.vec.Vec.push moves (p, i18)
      ok (cont (iter1, flips1, moves1, to1))

/-- [glaze_joined::steer::choose]: loop 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.choose_loop1
  (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I32 256#usize))
  (near : alloc.vec.Vec Std.Usize) (flips : alloc.vec.Vec (Std.Usize × Std.U8))
  (moves : alloc.vec.Vec (Std.Usize × Std.I16)) («to» : alloc.vec.Vec Std.U32)
  :
  Result ((alloc.vec.Vec (Std.Usize × Std.U8)) × (alloc.vec.Vec (Std.Usize ×
    Std.I16)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, flips1, moves1, to1) => steer.choose_loop1.body w1 lo near
      iter1 flips1 moves1 to1)
    (iter, flips, moves, «to»)

/-- [glaze_joined::steer::choose]: loop body 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.choose_loop2.body
  (f : glaze.params.Format) (i : Std.Usize) (i1 : Std.I64) (i2 : Std.Usize)
  (i3 : Std.Usize) (f1 : glaze.centred.File)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 512#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 768#usize))
  (v3 : alloc.vec.Vec (Array Std.U16 768#usize))
  (v4 : alloc.vec.Vec (Array Std.I16 768#usize)) (p : (Std.U16 × Std.I16))
  (low : alloc.vec.Vec (Array Std.I16 256#usize))
  (moves : alloc.vec.Vec (Std.Usize × Std.I16)) (bytes : Std.Usize)
  (tau : Std.Usize) (all : alloc.vec.Vec (Array Std.U8 64#usize))
  (first_only : Bool) (least : Std.U64) («at» : Std.Usize) (choice : Std.Usize)
  :
  Result (ControlFlow (Bool × Std.U64 × Std.Usize × Std.Usize) (Std.U64 ×
    Std.Usize))
  := do
  let i4 := alloc.vec.Vec.len all
  if choice < i4
  then
    if first_only
    then
      let i5 := alloc.vec.Vec.len all
      if «at» < i5
      then ok (done (least, «at»))
      else
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) all choice
        let s ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
            { «end» := bytes }
        let b ← steer.ball s tau
        let b1 ← steer.admissible f b
        let (least1, at1) ←
          if b1
          then
            do
            let s1 := alloc.vec.Vec.deref low
            let s2 := alloc.vec.Vec.deref moves
            let s3 ←
              steer.score
                {
                  format := f,
                  signers := i,
                  cell := i1,
                  centrings := i2,
                  moves := i3,
                  file := f1,
                  first := v,
                  second := v1,
                  moved := v2,
                  coarse := v3,
                  t0 := v4,
                  reach := p
                } s1 s2 choice b least
            if s3 < least
            then ok (s3, choice)
            else ok (least, «at»)
          else ok (least, «at»)
        let choice1 ← choice + 1#usize
        ok (cont (true, least1, at1, choice1))
    else
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) all choice
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
          { «end» := bytes }
      let b ← steer.ball s tau
      let b1 ← steer.admissible f b
      let (least1, at1) ←
        if b1
        then
          do
          let s1 := alloc.vec.Vec.deref low
          let s2 := alloc.vec.Vec.deref moves
          let s3 ←
            steer.score
              {
                format := f,
                signers := i,
                cell := i1,
                centrings := i2,
                moves := i3,
                file := f1,
                first := v,
                second := v1,
                moved := v2,
                coarse := v3,
                t0 := v4,
                reach := p
              } s1 s2 choice b least
          if s3 < least
          then ok (s3, choice)
          else ok (least, «at»)
        else ok (least, «at»)
      let choice1 ← choice + 1#usize
      ok (cont (false, least1, at1, choice1))
  else ok (done (least, «at»))

/-- [glaze_joined::steer::choose]: loop 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.choose_loop2
  (f : glaze.params.Format) (i : Std.Usize) (i1 : Std.I64) (i2 : Std.Usize)
  (i3 : Std.Usize) (f1 : glaze.centred.File)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 512#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 768#usize))
  (v3 : alloc.vec.Vec (Array Std.U16 768#usize))
  (v4 : alloc.vec.Vec (Array Std.I16 768#usize)) (p : (Std.U16 × Std.I16))
  (first_only : Bool) (low : alloc.vec.Vec (Array Std.I16 256#usize))
  (moves : alloc.vec.Vec (Std.Usize × Std.I16)) (bytes : Std.Usize)
  (tau : Std.Usize) (all : alloc.vec.Vec (Array Std.U8 64#usize))
  (least : Std.U64) («at» : Std.Usize) (choice : Std.Usize) :
  Result (Std.U64 × Std.Usize)
  := do
  loop
    (fun (first_only1, least1, at1, choice1) => steer.choose_loop2.body f i i1
      i2 i3 f1 v v1 v2 v3 v4 p low moves bytes tau all first_only1 least1 at1
      choice1)
    (first_only, least, «at», choice)

/-- [glaze_joined::steer::choose]: loop body 4:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.choose_loop3.body
  (near : alloc.vec.Vec Std.Usize) («to» : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some n =>
    let i ← «at» >>> n
    let i1 ← lift (i &&& 1#usize)
    if i1 = 1#usize
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          «to» n
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          near n
      let i4 ← i3 / 256#usize
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) w1 i4
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          near n
      let i6 ← i5 % 256#usize
      let a1 ← Array.update a i6 i2
      let v := index_mut_back a1
      ok (cont (iter1, v))
    else ok (cont (iter1, w1))

/-- [glaze_joined::steer::choose]: loop 4:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.choose_loop3
  (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (near : alloc.vec.Vec Std.Usize) («to» : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w11) => steer.choose_loop3.body near «to» «at» iter1 w11)
    (iter, w1)

/-- [glaze_joined::steer::choose]: loop body 5:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.choose_loop4.body
  (b : steer.Ball) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize b.c i
    let i2 ← lift (IScalar.cast .I64 i1)
    let a ← Array.update c i i2
    ok (cont (iter1, a))

/-- [glaze_joined::steer::choose]: loop 5:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.choose_loop4
  (iter : core.ops.range.Range Std.Usize) (b : steer.Ball)
  (c : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, c1) => steer.choose_loop4.body b iter1 c1)
    (iter, c)

/-- [glaze_joined::steer::choose]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.choose
  (table : steer.Table) (mu : Array Std.U8 64#usize)
  (v : Slice (Array Std.U32 256#usize)) (first_only : Bool)
  (offset : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (Option steer.Pick)
  := do
  let k := Slice.len v
  let set ← glaze.params.Format.set table.format
  let a := Array.repeat 256#usize 0#u32
  let w1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      k
  let a1 := Array.repeat 256#usize 0#i32
  let lo ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 k
  let a2 := Array.repeat 256#usize 0#i16
  let low ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI16)
      a2 k
  let (w11, lo1, low1) ←
    steer.choose_loop0 { start := 0#usize, «end» := k } v set w1 lo low
  let i ← 128#usize * k
  let i1 ← 64#usize + i
  let input ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) input { «end» := 64#usize }
  let s1 ← lift (Array.to_slice mu)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let s3 := alloc.vec.Vec.deref w11
  let input1 := index_mut_back s2
  let (s4, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) input1 { start := 64#usize }
  let s5 ← mldsa.encode.w1_encode set s3 s4
  let s6 := alloc.vec.Vec.deref lo1
  let near ← steer.nearest s6 table.moves
  let i2 := alloc.vec.Vec.len near
  let input2 := index_mut_back1 s5
  let (flips, moves, «to») ←
    steer.choose_loop1 { start := 0#usize, «end» := i2 } w11 lo1 near
      (alloc.vec.Vec.new (Std.Usize × Std.U8)) (alloc.vec.Vec.new (Std.Usize ×
      Std.I16)) (alloc.vec.Vec.new Std.U32)
  let p ← mldsa.params.Set.params set
  let tau ← glaze.params.Format.tau table.format
  let s7 := alloc.vec.Vec.deref input2
  let s8 := alloc.vec.Vec.deref flips
  let all ← steer.hashes s7 s8 p.hash
  let «at» := alloc.vec.Vec.len all
  let (least, at1) ←
    steer.choose_loop2 table.format table.signers table.cell table.centrings
      table.moves table.file table.first table.second table.moved table.coarse
      table.t0 table.reach first_only low1 moves p.hash tau all
      core.num.U64.MAX «at» 0#usize
  let i3 := alloc.vec.Vec.len all
  if at1 = i3
  then ok none
  else
    let i4 := alloc.vec.Vec.len near
    let w12 ←
      steer.choose_loop3 { start := 0#usize, «end» := i4 } w11 near «to» at1
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) all at1
    let s9 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a3
        { «end» := p.hash }
    let b ← steer.ball s9 tau
    let c := Array.repeat 256#usize 0#i64
    let c1 ← steer.choose_loop4 { start := 0#usize, «end» := 256#usize } b c
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) all at1
    ok (some { offset, w1 := w12, c_tilde := a4, c := c1, score := least })

/-- [glaze_joined::steer::summed]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.summed_loop0_loop0.body
  (i : Std.I64) (cells : Slice (Array Std.U16 256#usize)) (half : Std.I64)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let a ← Slice.index_usize cells r
    let i2 ← Array.index_usize a i1
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← i3 * i
    let i5 ← i4 + half
    let i6 ← i5 % glaze.params.Q
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out r
    let i7 ← lift (IScalar.hcast .U32 i6)
    let a2 ← Array.update a1 i1 i7
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [glaze_joined::steer::summed]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.summed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64)
  (cells : Slice (Array Std.U16 256#usize))
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (half : Std.I64)
  (r : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => steer.summed_loop0_loop0.body i cells half r iter1
      out1)
    (iter, out)

/-- [glaze_joined::steer::summed]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.summed_loop0.body
  (i : Std.I64) (cells : Slice (Array Std.U16 256#usize)) (half : Std.I64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let out1 ←
      steer.summed_loop0_loop0 { start := 0#usize, «end» := 256#usize } i cells
        out half r
    ok (cont (iter1, out1))

/-- [glaze_joined::steer::summed]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.summed_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64)
  (cells : Slice (Array Std.U16 256#usize))
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (half : Std.I64) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => steer.summed_loop0.body i cells half iter1 out1)
    (iter, out)

/-- [glaze_joined::steer::summed]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.summed
  (table : steer.Table) (cells : Slice (Array Std.U16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i := Slice.len cells
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let i1 ← lift (UScalar.hcast .I64 table.signers)
  let i2 ← table.cell / 2#i64
  let half ← i1 * i2
  let i3 := Slice.len cells
  steer.summed_loop0 { start := 0#usize, «end» := i3 } table.cell cells out
    half

/-- [glaze_joined::steer::near_edges]: loop body 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.near_edges_loop0_loop0_loop0.body
  (r : Std.U16) (c1 : Array Std.U16 256#usize) (c0 : Slice Std.U16)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lanes : Array Std.U16 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    16#usize)) (Array Std.U16 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some i =>
    let i1 ← 16#usize * «at»
    let i2 ← i1 + i
    let i3 ← Array.index_usize c1 i2
    let i4 ← 16#usize * «at»
    let i5 ← i4 + i
    let i6 ← Slice.index_usize c0 i5
    let i7 ← lift (core.num.U16.wrapping_add i3 i6)
    let u ← lift (UScalar.hcast .I16 i7)
    let i8 ← r <<< 8#i32
    let i9 ← core.num.I16.unsigned_abs u
    let i10 ← lift (core.num.U16.saturating_sub i8 i9)
    let x ← lift (UScalar.cast .U32 i10)
    let i11 ← Array.index_usize lanes i
    let i12 ← lift (core.num.U32.wrapping_mul x x)
    let i13 ← i12 >>> 16#i32
    let i14 ← lift (UScalar.cast .U16 i13)
    let i15 ← lift (core.num.U16.wrapping_add i11 i14)
    let a ← Array.update lanes i i15
    ok (cont (iter1, a))

/-- [glaze_joined::steer::near_edges]: loop 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.near_edges_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (r : Std.U16)
  (c1 : Array Std.U16 256#usize) (c0 : Slice Std.U16)
  (lanes : Array Std.U16 16#usize) («at» : Std.Usize) :
  Result (Array Std.U16 16#usize)
  := do
  loop
    (fun (iter1, lanes1) => steer.near_edges_loop0_loop0_loop0.body r c1 c0
      «at» iter1 lanes1)
    (iter, lanes)

/-- [glaze_joined::steer::near_edges]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.near_edges_loop0_loop0.body
  (r : Std.U16) (c1 : Array Std.U16 256#usize) (c0 : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (lanes : Array Std.U16 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    16#usize)) (Array Std.U16 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some «at» =>
    let lanes1 ←
      steer.near_edges_loop0_loop0_loop0
        { start := 0#usize, «end» := 16#usize } r c1 c0 lanes «at»
    ok (cont (iter1, lanes1))

/-- [glaze_joined::steer::near_edges]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.near_edges_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (r : Std.U16)
  (c1 : Array Std.U16 256#usize) (c0 : Slice Std.U16)
  (lanes : Array Std.U16 16#usize) :
  Result (Array Std.U16 16#usize)
  := do
  loop
    (fun (iter1, lanes1) => steer.near_edges_loop0_loop0.body r c1 c0 iter1
      lanes1)
    (iter, lanes)

/-- [glaze_joined::steer::near_edges]: loop body 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.near_edges_loop0_loop1.body
  (lanes : Array Std.U16 16#usize) (iter : core.ops.range.Range Std.Usize)
  (wide : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let i1 ← Array.index_usize wide i
    let i2 ← Array.index_usize lanes i
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (core.num.U32.wrapping_add i1 i3)
    let a ← Array.update wide i i4
    ok (cont (iter1, a))

/-- [glaze_joined::steer::near_edges]: loop 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.near_edges_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U32 16#usize)
  (lanes : Array Std.U16 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, wide1) => steer.near_edges_loop0_loop1.body lanes iter1 wide1)
    (iter, wide)

/-- [glaze_joined::steer::near_edges]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.near_edges_loop0.body
  (c1 : Slice (Array Std.U16 256#usize)) (c0 : Slice (Array Std.U16 768#usize))
  (o : Std.Usize) (r : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (wide : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done wide)
  | some row =>
    let c11 ← Slice.index_usize c1 row
    let a ← Slice.index_usize c0 row
    let i ← o + 256#usize
    let c01 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U16)) a
        { start := o, «end» := i }
    let lanes := Array.repeat 16#usize 0#u16
    let lanes1 ←
      steer.near_edges_loop0_loop0 { start := 0#usize, «end» := 16#usize } r
        c11 c01 lanes
    let wide1 ←
      steer.near_edges_loop0_loop1 { start := 0#usize, «end» := 16#usize } wide
        lanes1
    ok (cont (iter1, wide1))

/-- [glaze_joined::steer::near_edges]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.near_edges_loop0
  (iter : core.ops.range.Range Std.Usize)
  (c1 : Slice (Array Std.U16 256#usize)) (c0 : Slice (Array Std.U16 768#usize))
  (o : Std.Usize) (r : Std.U16) (wide : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, wide1) => steer.near_edges_loop0.body c1 c0 o r iter1 wide1)
    (iter, wide)

/-- [glaze_joined::steer::near_edges]: loop body 4:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.near_edges_loop1.body
  (wide : Array Std.U32 16#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize wide i
    let sum1 ← lift (core.num.U32.wrapping_add sum i1)
    ok (cont (iter1, sum1))

/-- [glaze_joined::steer::near_edges]: loop 4:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.near_edges_loop1
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U32 16#usize)
  (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => steer.near_edges_loop1.body wide iter1 sum1)
    (iter, sum)

/-- [glaze_joined::steer::near_edges]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.near_edges
  (c1 : Slice (Array Std.U16 256#usize)) (c0 : Slice (Array Std.U16 768#usize))
  (o : Std.Usize) (r : Std.U16) :
  Result Std.U32
  := do
  let wide := Array.repeat 16#usize 0#u32
  let i := Slice.len c1
  let wide1 ←
    steer.near_edges_loop0 { start := 0#usize, «end» := i } c1 c0 o r wide
  steer.near_edges_loop1 { start := 0#usize, «end» := 16#usize } wide1 0#u32

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::scan]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.scan_loop.body
  (self : steer.Table) (c1 : Slice (Array Std.U16 256#usize))
  (iter : core.ops.range.Range Std.Usize) (least : Std.U32) («at» : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.Usize)
    (Std.U32 × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (least, «at»))
  | some e =>
    let i := Slice.len c1
    let last ← i - 1#usize
    let o1 ← steer.start e
    let (r, _) := self.reach
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U16 256#usize)) c1 { start := 1#usize, «end» := last }
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U16 768#usize)) self.coarse { start := 1#usize, «end» := last }
    let score ← steer.near_edges s s1 o1 r
    let score1 ←
      if score < least
      then
        do
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.U16
            256#usize)) c1 { start := last }
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            (Array Std.U16 768#usize)) self.coarse { start := last }
        let i1 ← steer.near_edges s2 s3 o1 r
        let score2 ← score + i1
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U16
            256#usize)) c1 { «end» := 1#usize }
        let s5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            (Array Std.U16 768#usize)) self.coarse { «end» := 1#usize }
        let i2 ← steer.near_edges s4 s5 o1 r
        score2 + i2
      else ok score
    if score1 < least
    then ok (cont (iter1, score1, e))
    else ok (cont (iter1, least, «at»))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::scan]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.scan_loop
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (c1 : Slice (Array Std.U16 256#usize)) (least : Std.U32) («at» : Std.Usize) :
  Result (Std.U32 × Std.Usize)
  := do
  loop
    (fun (iter1, least1, at1) => steer.Table.scan_loop.body self c1 iter1
      least1 at1)
    (iter, least, «at»)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::scan]:
    Source: 'glaze/joined/src/steer.rs' -/
@[reducible]
def _root_.glaze_joined.steer.Table.scan
  (self : steer.Table) (c1 : Slice (Array Std.U16 256#usize))
  («from» : Std.U32) :
  Result (Std.U32 × Std.Usize)
  := do
  steer.Table.scan_loop { start := 0#usize, «end» := 512#usize } self c1 «from»
    0#usize

/-- [glaze_joined::steer::image]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.image_loop0.body
  (y : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (hat : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some i =>
    let i1 ← Array.index_usize y i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← mldsa.ring.reduce_signed i2
    let a ← Array.update hat i i3
    ok (cont (iter1, a))

/-- [glaze_joined::steer::image]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.image_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I32 256#usize)
  (hat : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, hat1) => steer.image_loop0.body y iter1 hat1)
    (iter, hat)

/-- [glaze_joined::steer::image]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.image_loop1.body
  (first : Slice (Array Std.U32 256#usize)) (hat : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let a ← Slice.index_usize first r
    let p ← mldsa.ring.product a hat
    let p1 ← mldsa.ring.intt p
    let out1 ← alloc.vec.Vec.push out p1
    ok (cont (iter1, out1))

/-- [glaze_joined::steer::image]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.image_loop1
  (iter : core.ops.range.Range Std.Usize)
  (first : Slice (Array Std.U32 256#usize)) (hat : Array Std.U32 256#usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => steer.image_loop1.body first hat iter1 out1)
    (iter, out)

/-- [glaze_joined::steer::image]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.image
  (first : Slice (Array Std.U32 256#usize)) (y : Array Std.I32 256#usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let hat := Array.repeat 256#usize 0#u32
  let hat1 ← steer.image_loop0 { start := 0#usize, «end» := 256#usize } y hat
  let hat2 ← mldsa.ring.ntt hat1
  let i := Slice.len first
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) i
  let i1 := Slice.len first
  steer.image_loop1 { start := 0#usize, «end» := i1 } first hat2 out

/-- [glaze_joined::steer::coarse]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.coarse (v : Std.U16) : Result Std.U16 := do
  let i ← lift (core.num.U16.wrapping_add v 8#u16)
  let i1 ← i >>> 4#i32
  i1 <<< 8#i32

/-- [glaze_joined::steer::phase]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.phase (x : Std.U32) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← i <<< 16#i32
  let i2 ← lift (IScalar.hcast .U64 glaze.params.Q)
  let i3 ← i2 / 2#u64
  let i4 ← lift (core.num.U64.wrapping_add i1 i3)
  let i5 ← lift (IScalar.hcast .U64 glaze.params.Q)
  let i6 ← i4 / i5
  ok (UScalar.cast .U16 i6)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop body 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.offset_loop0_loop0_loop0.body
  (w : Slice (Array Std.U32 256#usize)) (r : Std.Usize)
  (turned : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ← Slice.index_usize w r
    let i1 ← Array.index_usize a i
    let i2 ← Slice.index_usize turned i
    let i3 ← mldsa.ring.add i1 i2
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v r
    let a2 ← Array.update a1 i i3
    let v1 := index_mut_back a2
    ok (cont (iter1, v1))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.offset_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 256#usize))
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (r : Std.Usize)
  (turned : Slice Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v1) => steer.Table.offset_loop0_loop0_loop0.body w r turned
      iter1 v1)
    (iter, v)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.offset_loop0_loop0.body
  (v : alloc.vec.Vec (Array Std.U32 512#usize))
  (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some r =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        512#usize)) v r
    let i ← 256#usize - b
    let i1 ← 512#usize - b
    let turned ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)) a
        { start := i, «end» := i1 }
    let v2 ←
      steer.Table.offset_loop0_loop0_loop0
        { start := 0#usize, «end» := 256#usize } w v1 r turned
    ok (cont (iter1, v2))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.offset_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 512#usize))
  (w : Slice (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) (b : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v2) => steer.Table.offset_loop0_loop0.body v w b iter1 v2)
    (iter, v1)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop body 4:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.offset_loop0_loop1_loop0.body
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (c1 : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize))) (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c1)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) sum r
    let i1 ← Array.index_usize a i
    let i2 ← steer.phase i1
    let i3 ← lift (core.num.U16.wrapping_add i2 2048#u16)
    let i4 ← steer.coarse i3
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 256#usize)) c1 r
    let a2 ← Array.update a1 i i4
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop 4:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.offset_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (c1 : alloc.vec.Vec (Array Std.U16 256#usize))
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) (r : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, c11) => steer.Table.offset_loop0_loop1_loop0.body sum r iter1
      c11)
    (iter, c1)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop body 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.offset_loop0_loop1.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (c1 : alloc.vec.Vec (Array Std.U16 256#usize))
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 256#usize)) × (alloc.vec.Vec (Array Std.U32 256#usize)))
    ((alloc.vec.Vec (Array Std.U16 256#usize)) × (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c1, sum))
  | some r =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) sum r
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v r
    let a2 ← mldsa.ring.add_assign a a1
    let sum1 := index_mut_back a2
    let c11 ←
      steer.Table.offset_loop0_loop1_loop0
        { start := 0#usize, «end» := 256#usize } c1 sum1 r
    ok (cont (iter1, c11, sum1))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.offset_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (c1 : alloc.vec.Vec (Array Std.U16 256#usize))
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U16 256#usize)) × (alloc.vec.Vec (Array
    Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, c11, sum1) => steer.Table.offset_loop0_loop1.body v iter1 c11
      sum1)
    (iter, c1, sum)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.offset_loop0.body
  (f : glaze.params.Format) (i : Std.Usize) (i1 : Std.I64) (i2 : Std.Usize)
  (i3 : Std.Usize) (f1 : glaze.centred.File)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 512#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 768#usize))
  (v3 : alloc.vec.Vec (Array Std.U16 768#usize))
  (v4 : alloc.vec.Vec (Array Std.I16 768#usize)) (p : (Std.U16 × Std.I16))
  (w : Slice (Array Std.U32 256#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (least : Std.U32) (i4 : Std.Usize)
  (i5 : Std.Usize) (y : Array Std.I32 256#usize)
  (base : alloc.vec.Vec (Array Std.U32 256#usize))
  (v5 : alloc.vec.Vec (Array Std.U32 256#usize))
  (c1 : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.Usize ×
    Std.Usize × (Array Std.I32 256#usize) × (alloc.vec.Vec (Array Std.U32
    256#usize)) × (alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec
    (Array Std.U16 256#usize))) (Std.Usize × Std.Usize × (Array Std.I32
    256#usize) × (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i4, i5, y, base))
  | some b =>
    let v6 ←
      steer.Table.offset_loop0_loop0 { start := 0#usize, «end» := k } v1 w v5 b
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v6 0#usize
    let y_b ← glaze.centred.File.centre f1 a
    let s := alloc.vec.Vec.deref v
    let sum ← steer.image s y_b
    let (c11, sum1) ←
      steer.Table.offset_loop0_loop1 { start := 0#usize, «end» := k } v6 c1 sum
    let s1 := alloc.vec.Vec.deref c11
    let (score, e) ←
      steer.Table.scan
        {
          format := f,
          signers := i,
          cell := i1,
          centrings := i2,
          moves := i3,
          file := f1,
          first := v,
          second := v1,
          moved := v2,
          coarse := v3,
          t0 := v4,
          reach := p
        } s1 least
    if score < least
    then ok (cont (iter1, score, b, e, y_b, sum1, v6, c11))
    else ok (cont (iter1, least, i4, i5, y, base, v6, c11))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.offset_loop0
  (iter : core.ops.range.Range Std.Usize) (f : glaze.params.Format)
  (i : Std.Usize) (i1 : Std.I64) (i2 : Std.Usize) (i3 : Std.Usize)
  (f1 : glaze.centred.File) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 512#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 768#usize))
  (v3 : alloc.vec.Vec (Array Std.U16 768#usize))
  (v4 : alloc.vec.Vec (Array Std.I16 768#usize)) (p : (Std.U16 × Std.I16))
  (w : Slice (Array Std.U32 256#usize)) (k : Std.Usize) (least : Std.U32)
  (i4 : Std.Usize) (i5 : Std.Usize) (y : Array Std.I32 256#usize)
  (base : alloc.vec.Vec (Array Std.U32 256#usize))
  (v5 : alloc.vec.Vec (Array Std.U32 256#usize))
  (c1 : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (Std.Usize × Std.Usize × (Array Std.I32 256#usize) × (alloc.vec.Vec
    (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, least1, i6, i7, y1, base1, v6, c11) =>
      steer.Table.offset_loop0.body f i i1 i2 i3 f1 v v1 v2 v3 v4 p w k iter1
      least1 i6 i7 y1 base1 v6 c11)
    (iter, least, i4, i5, y, base, v5, c1)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop body 5:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.offset_loop1.body
  (e : Std.Usize) (y : Array Std.I32 256#usize) (v0 : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (u : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some i =>
    let i1 ← steer.start e
    let j ← i1 + i
    let i2 ← j / 256#usize
    let step ←
      if i2 = 1#usize
      then do
           let i3 ← j % 256#usize
           Array.index_usize v0 i3
      else do
           let i3 ← j % 256#usize
           let i4 ← Array.index_usize v0 i3
           -. i4
    let i3 ← Array.index_usize y i
    let i4 ← lift (IScalar.cast .I64 i3)
    let i5 ← lift (IScalar.cast .I64 step)
    let i6 ← i4 + i5
    let i7 ← mldsa.ring.reduce_signed i6
    let i8 ← mldsa.ring.centre i7
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) u 0#usize
    let i9 ← lift (IScalar.cast .I64 i8)
    let a1 ← Array.update a i i9
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop 5:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.offset_loop1
  (iter : core.ops.range.Range Std.Usize) (e : Std.Usize)
  (y : Array Std.I32 256#usize) (v0 : Array Std.I32 256#usize)
  (u : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, u1) => steer.Table.offset_loop1.body e y v0 iter1 u1)
    (iter, u)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop body 7:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.offset_loop2_loop0.body
  (v : alloc.vec.Vec (Array Std.U32 768#usize)) (e : Std.Usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (base : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done base)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) base r
    let i1 ← Array.index_usize a i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        768#usize)) v r
    let i2 ← steer.start e
    let i3 ← i2 + i
    let i4 ← Array.index_usize a1 i3
    let i5 ← mldsa.ring.add i1 i4
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) base r
    let a3 ← Array.update a2 i i5
    let v1 := index_mut_back a3
    ok (cont (iter1, v1))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop 7:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.offset_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 768#usize)) (e : Std.Usize)
  (base : alloc.vec.Vec (Array Std.U32 256#usize)) (r : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, base1) => steer.Table.offset_loop2_loop0.body v e r iter1
      base1)
    (iter, base)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop body 6:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.offset_loop2.body
  (v : alloc.vec.Vec (Array Std.U32 768#usize)) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (base : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done base)
  | some r =>
    let base1 ←
      steer.Table.offset_loop2_loop0 { start := 0#usize, «end» := 256#usize } v
        e base r
    ok (cont (iter1, base1))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]: loop 6:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.offset_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 768#usize)) (e : Std.Usize)
  (base : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, base1) => steer.Table.offset_loop2.body v e iter1 base1)
    (iter, base)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::offset]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.Table.offset
  (self : steer.Table) (w : Slice (Array Std.U32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.U32 256#usize)))
  := do
  let k := Slice.len w
  let y := Array.repeat 256#usize 0#i32
  let v ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneU32) w
  let a := Array.repeat 256#usize 0#u16
  let c1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU16) a
      k
  let (b, e, y1, base) ←
    steer.Table.offset_loop0 { start := 0#usize, «end» := self.centrings }
      self.format self.signers self.cell self.centrings self.moves self.file
      self.first self.second self.moved self.coarse self.t0 self.reach w k
      core.num.U32.MAX 0#usize 0#usize y (alloc.vec.Vec.new (Array Std.U32
      256#usize)) v c1
  let v0 ← glaze.centred.File.impl.v0 self.file
  let a1 := Array.repeat 256#usize 0#i64
  let i ← glaze.params.Format.l self.format
  let u ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 i
  let u1 ←
    steer.Table.offset_loop1 { start := 0#usize, «end» := 256#usize } e y1 v0 u
  let (a2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.I64 256#usize)) u1 1#usize
  let a3 ← Array.update a2 b 1#i64
  let base1 ←
    steer.Table.offset_loop2 { start := 0#usize, «end» := k } self.moved e base
  let u2 := index_mut_back a3
  ok (u2, base1)

/-- [glaze_joined::steer::steer_with_image]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.steer_with_image
  (table : steer.Table) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) :
  Result (Option (steer.Pick × (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let i := Slice.len cells
  let i1 ← glaze.params.Format.k table.format
  if i != i1
  then ok none
  else
    let v ← steer.summed table cells
    let s := alloc.vec.Vec.deref v
    let (offset, v1) ← steer.Table.offset table s
    let s1 := alloc.vec.Vec.deref v1
    let a ← Slice.index_usize cells 0#usize
    let i2 ← Array.index_usize a 0#usize
    let b ← core.num.U16.is_multiple_of i2 256#u16
    let o ← steer.choose table mu s1 b offset
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val => ok (some (val, v1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (steer.Pick × (alloc.vec.Vec (Array Std.U32 256#usize))) residual

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::set_t0]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.set_t0_loop0_loop0.body
  (t0 : Slice (Array Std.I64 256#usize)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I16 768#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I16 768#usize))) (alloc.vec.Vec (Array Std.I16 768#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← i % 256#usize
    let a ← Slice.index_usize t0 r
    let i2 ← Array.index_usize a i1
    let i3 ← steer.DROP - 1#u32
    let i4 ← 1#i64 <<< i3
    let i5 ← lift (core.num.I64.wrapping_add i2 i4)
    let i6 ← i5 >>> steer.DROP
    let t ← lift (IScalar.cast .I16 i6)
    let i7 ← i / 256#usize
    let t1 ←
      if i7 = 1#usize
      then ok t
      else ok (core.num.I16.wrapping_sub 0#i16 t)
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I16 768#usize)) v r
    let a2 ← Array.update a1 i t1
    let v1 := index_mut_back a2
    ok (cont (iter1, v1))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::set_t0]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.set_t0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I16 768#usize))
  (t0 : Slice (Array Std.I64 256#usize)) (r : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I16 768#usize))
  := do
  loop
    (fun (iter1, v1) => steer.Table.set_t0_loop0_loop0.body t0 r iter1 v1)
    (iter, v)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::set_t0]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.set_t0_loop0.body
  (t0 : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I16 768#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I16 768#usize))) (alloc.vec.Vec (Array Std.I16 768#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some r =>
    let v1 ←
      steer.Table.set_t0_loop0_loop0 { start := 0#usize, «end» := 768#usize } v
        t0 r
    ok (cont (iter1, v1))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::set_t0]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.set_t0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I16 768#usize))
  (t0 : Slice (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I16 768#usize))
  := do
  loop
    (fun (iter1, v1) => steer.Table.set_t0_loop0.body t0 iter1 v1)
    (iter, v)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::set_t0]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.Table.set_t0
  (self : steer.Table) (t0 : Slice (Array Std.I64 256#usize)) :
  Result steer.Table
  := do
  let a := Array.repeat 768#usize 0#i16
  let i := Slice.len t0
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 768#usize core.clone.CloneI16) a
      i
  let i1 := Slice.len t0
  let v1 ← steer.Table.set_t0_loop0 { start := 0#usize, «end» := i1 } v t0
  ok { self with t0 := v1 }

/-- [glaze_joined::steer::MOST]
    Source: 'glaze/joined/src/steer.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.steer.MOST : Std.Usize := 12#usize

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::new]: loop body 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.new_loop0_loop0.body
  (r : Std.Usize) (a : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (second : alloc.vec.Vec (Array Std.U32 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 512#usize))) (alloc.vec.Vec (Array Std.U32 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done second)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← mldsa.ring.sub 0#u32 i1
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 512#usize)) second r
    let a2 ← Array.update a1 i i2
    let i3 ← Array.index_usize a i
    let second1 := index_mut_back a2
    let (a3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 512#usize)) second1 r
    let i4 ← 256#usize + i
    let a4 ← Array.update a3 i4 i3
    let v := index_mut_back1 a4
    ok (cont (iter1, v))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::new]: loop 1:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (second : alloc.vec.Vec (Array Std.U32 512#usize)) (r : Std.Usize)
  (a : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec (Array Std.U32 512#usize))
  := do
  loop
    (fun (iter1, second1) => steer.Table.new_loop0_loop0.body r a iter1
      second1)
    (iter, second)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::new]: loop body 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.new_loop0.body
  (m : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec (Array Std.U32 256#usize))
  (second : alloc.vec.Vec (Array Std.U32 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.U32 512#usize)))
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.U32
    512#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, second))
  | some r =>
    let a ← Array.index_usize m.rows r
    let a1 ← Array.index_usize a 0#usize
    let first1 ← alloc.vec.Vec.push first a1
    let a2 ← Array.index_usize m.rows r
    let a3 ← Array.index_usize a2 1#usize
    let a4 ← mldsa.ring.intt a3
    let second1 ←
      steer.Table.new_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        second r a4
    ok (cont (iter1, first1, second1))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::new]: loop 0:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.new_loop0
  (iter : core.ops.range.Range Std.Usize) (m : mldsa.ring.Matrix)
  (first : alloc.vec.Vec (Array Std.U32 256#usize))
  (second : alloc.vec.Vec (Array Std.U32 512#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.U32 512#usize)))
  := do
  loop
    (fun (iter1, first1, second1) => steer.Table.new_loop0.body m iter1 first1
      second1)
    (iter, first, second)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::new]: loop body 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.new_loop1_loop0.body
  (image : alloc.vec.Vec (Array Std.U32 256#usize)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (moved : alloc.vec.Vec (Array Std.U32 768#usize))
  (phases : alloc.vec.Vec (Array Std.U16 768#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 768#usize)) × (alloc.vec.Vec (Array Std.U16 768#usize)))
    ((alloc.vec.Vec (Array Std.U32 768#usize)) × (alloc.vec.Vec (Array Std.U16
    768#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (moved, phases))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) image r
    let i1 ← i % 256#usize
    let a1 ← Array.index_usize a i1
    let i2 ← i / 256#usize
    let a2 ← if i2 = 1#usize
             then ok a1
             else mldsa.ring.sub 0#u32 a1
    let (a3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 768#usize)) moved r
    let a4 ← Array.update a3 i a2
    let i3 ← i / 256#usize
    let i4 ←
      if i3 = 1#usize
      then steer.phase a1
      else do
           let i5 ← steer.phase a1
           ok (core.num.U16.wrapping_sub 0#u16 i5)
    let i5 ← steer.coarse i4
    let (a5, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 768#usize)) phases r
    let a6 ← Array.update a5 i i5
    let v := index_mut_back1 a6
    let v1 := index_mut_back a4
    ok (cont (iter1, v1, v))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::new]: loop 3:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (image : alloc.vec.Vec (Array Std.U32 256#usize))
  (moved : alloc.vec.Vec (Array Std.U32 768#usize))
  (phases : alloc.vec.Vec (Array Std.U16 768#usize)) (r : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 768#usize)) × (alloc.vec.Vec (Array
    Std.U16 768#usize)))
  := do
  loop
    (fun (iter1, moved1, phases1) => steer.Table.new_loop1_loop0.body image r
      iter1 moved1 phases1)
    (iter, moved, phases)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::new]: loop body 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.steer.Table.new_loop1.body
  (image : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (moved : alloc.vec.Vec (Array Std.U32 768#usize))
  (phases : alloc.vec.Vec (Array Std.U16 768#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 768#usize)) × (alloc.vec.Vec (Array Std.U16 768#usize)))
    ((alloc.vec.Vec (Array Std.U32 768#usize)) × (alloc.vec.Vec (Array Std.U16
    768#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (moved, phases))
  | some r =>
    let (moved1, phases1) ←
      steer.Table.new_loop1_loop0 { start := 0#usize, «end» := 768#usize }
        image moved phases r
    ok (cont (iter1, moved1, phases1))

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::new]: loop 2:
    Source: 'glaze/joined/src/steer.rs' -/
@[rust_loop]
def _root_.glaze_joined.steer.Table.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (image : alloc.vec.Vec (Array Std.U32 256#usize))
  (moved : alloc.vec.Vec (Array Std.U32 768#usize))
  (phases : alloc.vec.Vec (Array Std.U16 768#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 768#usize)) × (alloc.vec.Vec (Array
    Std.U16 768#usize)))
  := do
  loop
    (fun (iter1, moved1, phases1) => steer.Table.new_loop1.body image iter1
      moved1 phases1)
    (iter, moved, phases)

/-- [glaze_joined::steer::{glaze_joined::steer::Table}::new]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.Table.new
  (p : glaze.fips.Public) (row : rows.Row) (file : glaze.centred.File) :
  Result steer.Table
  := do
  let k ← glaze.params.Format.k p.format
  let first := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) k
  let a := Array.repeat 512#usize 0#u32
  let second ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize core.clone.CloneU32) a
      k
  let (first1, second1) ←
    steer.Table.new_loop0 { start := 0#usize, «end» := k } p.a first second
  let s := alloc.vec.Vec.deref first1
  let a1 ← glaze.centred.File.impl.v0 file
  let image ← steer.image s a1
  let a2 := Array.repeat 768#usize 0#u32
  let moved ←
    alloc.vec.from_elem (core.clone.CloneArray 768#usize core.clone.CloneU32)
      a2 k
  let a3 := Array.repeat 768#usize 0#u16
  let phases ←
    alloc.vec.from_elem (core.clone.CloneArray 768#usize core.clone.CloneU16)
      a3 k
  let (moved1, phases1) ←
    steer.Table.new_loop1 { start := 0#usize, «end» := k } image moved phases
  let i ← row.core.dev2 * row.core.dev2
  let i1 ← glaze.params.Format.tau p.format
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← 1#i64 <<< 26#i32
  let i4 ← i2 * i3
  let i5 ← i4 / 12#i64
  let i6 ← i + i5
  let i7 ← lift (IScalar.hcast .U64 i6)
  let i8 ← core.num.U64.isqrt i7
  let wide ← lift (UScalar.hcast .I64 i8)
  let i9 ← wide * 24#i64
  let i10 ← i9 / 10#i64
  let i11 ← i10 <<< 16#i32
  let i12 ← i11 / glaze.params.Q
  let i13 ← i12 >>> 4#i32
  let i14 ← lift (IScalar.hcast .U16 i13)
  let i15 ← row.core.dev2 * 24#i64
  let i16 ← i15 / 10#i64
  let i17 ← i16 >>> steer.DROP
  let i18 ← lift (IScalar.cast .I16 i17)
  let i19 ← glaze.params.Q - 1#i64
  let i20 ← i19 >>> row.core.cell_bits
  let i21 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 row.centrings 8#u32
  let i22 ← 1#usize <<< i21
  let i23 ← lift (UScalar.cast .Usize row.moves)
  let i24 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i23 steer.MOST
  let s1 := alloc.vec.Vec.deref p.t0
  steer.Table.set_t0
    {
      format := p.format,
      signers := row.core.signers,
      cell := i20,
      centrings := i22,
      moves := i24,
      file,
      first := first1,
      second := second1,
      moved := moved1,
      coarse := phases1,
      t0 := (alloc.vec.Vec.new (Array Std.I16 768#usize)),
      reach := (i14, i18)
    } s1

/-- [glaze_joined::steer::steer]:
    Source: 'glaze/joined/src/steer.rs' -/
def _root_.glaze_joined.steer.steer
  (table : steer.Table) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) :
  Result (Option steer.Pick)
  := do
  let o ← steer.steer_with_image table mu cells
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (p, _) := val
    ok (some p)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      steer.Pick residual

end glaze_joined
