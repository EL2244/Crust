-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
import Rust.Mldsa.Funs.Encode
import Rust.Mldsa.Funs.Keccak
import Rust.Mldsa.Funs.Params
import Rust.Mldsa.Funs.Ring
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::sample::BOUNDED_BYTES]
    Source: 'common/mldsa/src/sample.rs' -/
@[global_simps, irreducible] def _root_.mldsa.sample.BOUNDED_BYTES : Std.Usize := 481#usize

/-- [mldsa::sample::BALL_BYTES]
    Source: 'common/mldsa/src/sample.rs' -/
@[global_simps, irreducible] def _root_.mldsa.sample.BALL_BYTES : Std.Usize := 256#usize

/-- [mldsa::sample::UNIFORM_BLOCKS]
    Source: 'common/mldsa/src/sample.rs' -/
@[global_simps, irreducible] def _root_.mldsa.sample.UNIFORM_BLOCKS : Std.Usize := 6#usize

/-- [mldsa::sample::try_sample_in_ball]: loop body 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.try_sample_in_ball_loop.body
  (tau : Std.Usize) (bytes : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × Std.Usize) ((Array Std.U32 256#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, n))
  | some t =>
    let i ← Array.index_usize bytes t
    let j ← lift (UScalar.cast .Usize i)
    if n < tau
    then
      let i1 ← 256#usize - tau
      let i2 ← i1 + n
      if j <= i2
      then
        let i3 ← Array.index_usize c j
        let i4 ← 256#usize - tau
        let i5 ← i4 + n
        let c1 ← Array.update c i5 i3
        let i6 ← n / 8#usize
        let i7 ← Array.index_usize bytes i6
        let i8 ← n % 8#usize
        let i9 ← i7 >>> i8
        let i10 ← i9 % 2#u8
        let i11 ← if i10 = 1#u8
                  then ring.Q - 1#u32
                  else ok 1#u32
        let a ← Array.update c1 j i11
        let n1 ← n + 1#usize
        ok (cont (iter1, a, n1))
      else ok (cont (iter1, c, n))
    else ok (cont (iter1, c, n))

/-- [mldsa::sample::try_sample_in_ball]: loop 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.try_sample_in_ball_loop
  (iter : core.ops.range.Range Std.Usize) (tau : Std.Usize)
  (bytes : Array Std.U8 256#usize) (c : Array Std.U32 256#usize)
  (n : Std.Usize) :
  Result ((Array Std.U32 256#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, c1, n1) => sample.try_sample_in_ball_loop.body tau bytes iter1
      c1 n1)
    (iter, c, n)

/-- [mldsa::sample::try_sample_in_ball]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.try_sample_in_ball
  (seed : Slice Std.U8) (tau : Std.Usize) :
  Result ((Array Std.U32 256#usize) × Bool)
  := do
  let bytes := Array.repeat 256#usize 0#u8
  let x ← keccak.Xof.shake256
  let x1 ← keccak.Xof.with x seed
  let stream ← keccak.Xof.finish x1
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let (_, s1) ← keccak.Stream.squeeze stream s
  let c := Array.repeat 256#usize 0#u32
  let bytes1 := to_slice_mut_back s1
  let (c1, n) ←
    sample.try_sample_in_ball_loop
      { start := 8#usize, «end» := sample.BALL_BYTES } tau bytes1 c 0#usize
  ok (c1, decide (n = tau))

/-- [mldsa::sample::sample_in_ball]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.sample_in_ball
  (seed : Slice Std.U8) (tau : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let (a, _) ← sample.try_sample_in_ball seed tau
  ok a

/-- [mldsa::sample::try_challenge]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.try_challenge
  (set : params.Set) (c_tilde : Slice Std.U8) :
  Result ((Array Std.U32 256#usize) × Bool)
  := do
  let p ← params.Set.params set
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) c_tilde { «end» := p.hash }
  sample.try_sample_in_ball s p.tau

/-- [mldsa::sample::challenge]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.challenge
  (set : params.Set) (c_tilde : Slice Std.U8) :
  Result (Array Std.U32 256#usize)
  := do
  let (a, _) ← sample.try_challenge set c_tilde
  ok a

/-- [mldsa::sample::keep_below_q]: loop body 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.keep_below_q_loop.body
  (block : Array Std.U8 168#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 256#usize) (j : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × Std.Usize) (Std.Usize × (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (j, a))
  | some t =>
    let i ← 3#usize * t
    let i1 ← Array.index_usize block i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← 3#usize * t
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize block i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← 256#u32 * i6
    let i8 ← i2 + i7
    let i9 ← 3#usize * t
    let i10 ← i9 + 2#usize
    let i11 ← Array.index_usize block i10
    let i12 ← i11 % 128#u8
    let i13 ← lift (UScalar.cast .U32 i12)
    let i14 ← 65536#u32 * i13
    let z ← i8 + i14
    if z < ring.Q
    then
      if j < 256#usize
      then
        let a1 ← Array.update a j z
        let j1 ← j + 1#usize
        ok (cont (iter1, a1, j1))
      else ok (cont (iter1, a, j))
    else ok (cont (iter1, a, j))

/-- [mldsa::sample::keep_below_q]: loop 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.keep_below_q_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (block : Array Std.U8 168#usize) (j : Std.Usize) :
  Result (Std.Usize × (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, a1, j1) => sample.keep_below_q_loop.body block iter1 a1 j1)
    (iter, a, j)

/-- [mldsa::sample::keep_below_q]:
    Source: 'common/mldsa/src/sample.rs' -/
@[reducible]
def _root_.mldsa.sample.keep_below_q
  (a : Array Std.U32 256#usize) (j : Std.Usize)
  (block : Array Std.U8 168#usize) :
  Result (Std.Usize × (Array Std.U32 256#usize))
  := do
  sample.keep_below_q_loop { start := 0#usize, «end» := 56#usize } a block j

/-- [mldsa::sample::try_uniform]: loop body 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.try_uniform_loop.body
  (stream : keccak.Stream) (a : Array Std.U32 256#usize)
  (block : Array Std.U8 168#usize) (j : Std.Usize) (blocks : Std.Usize) :
  Result (ControlFlow (keccak.Stream × (Array Std.U32 256#usize) × (Array
    Std.U8 168#usize) × Std.Usize × Std.Usize) (keccak.Stream × (Array Std.U32
    256#usize) × Std.Usize))
  := do
  if j < 256#usize
  then
    if blocks < sample.UNIFORM_BLOCKS
    then
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut block)
      let (stream1, s1) ← keccak.Stream.squeeze stream s
      let block1 := to_slice_mut_back s1
      let (j1, a1) ← sample.keep_below_q a j block1
      let blocks1 ← blocks + 1#usize
      ok (cont (stream1, a1, block1, j1, blocks1))
    else ok (done (stream, a, j))
  else ok (done (stream, a, j))

/-- [mldsa::sample::try_uniform]: loop 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.try_uniform_loop
  (stream : keccak.Stream) (a : Array Std.U32 256#usize)
  (block : Array Std.U8 168#usize) (j : Std.Usize) (blocks : Std.Usize) :
  Result (keccak.Stream × (Array Std.U32 256#usize) × Std.Usize)
  := do
  loop
    (fun (stream1, a1, block1, j1, blocks1) => sample.try_uniform_loop.body
      stream1 a1 block1 j1 blocks1)
    (stream, a, block, j, blocks)

/-- [mldsa::sample::try_uniform]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.try_uniform
  (stream : keccak.Stream) :
  Result (((Array Std.U32 256#usize) × Bool) × keccak.Stream)
  := do
  let a := Array.repeat 256#usize 0#u32
  let block := Array.repeat 168#usize 0#u8
  let (stream1, a1, j) ← sample.try_uniform_loop stream a block 0#usize 0#usize
  ok ((a1, j = 256#usize), stream1)

/-- [mldsa::sample::uniform]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.uniform
  (stream : keccak.Stream) :
  Result ((Array Std.U32 256#usize) × keccak.Stream)
  := do
  let ((a, _), stream1) ← sample.try_uniform stream
  ok (a, stream1)

/-- [mldsa::sample::try_entry]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.try_entry
  (rho : Array Std.U8 32#usize) (r : Std.Usize) (s : Std.Usize) :
  Result ((Array Std.U32 256#usize) × Bool)
  := do
  let x ← keccak.Xof.shake128
  let s1 ← lift (Array.to_slice rho)
  let x1 ← keccak.Xof.with x s1
  let i ← lift (UScalar.cast .U8 s)
  let i1 ← lift (UScalar.cast .U8 r)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let x2 ← keccak.Xof.with x1 s2
  let stream ← keccak.Xof.finish x2
  let (p, _) ← sample.try_uniform stream
  ok p

/-- [mldsa::sample::expand_a_entry]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.expand_a_entry
  (rho : Array Std.U8 32#usize) (r : Std.Usize) (s : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let (a, _) ← sample.try_entry rho r s
  ok a

/-- [mldsa::sample::try_row]: loop body 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.try_row_loop.body
  (rho : Array Std.U8 32#usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (row : Array (Array Std.U32 256#usize) 7#usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize) × Bool) ((Array (Array Std.U32 256#usize) 7#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, good))
  | some s =>
    let (a, ok1) ← sample.try_entry rho r s
    let a1 ← Array.update row s a
    ok (cont (iter1, a1, good && ok1))

/-- [mldsa::sample::try_row]: loop 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.try_row_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 32#usize)
  (r : Std.Usize) (row : Array (Array Std.U32 256#usize) 7#usize) (good : Bool)
  :
  Result ((Array (Array Std.U32 256#usize) 7#usize) × Bool)
  := do
  loop
    (fun (iter1, row1, good1) => sample.try_row_loop.body rho r iter1 row1
      good1)
    (iter, row, good)

/-- [mldsa::sample::try_row]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.try_row
  (rho : Array Std.U8 32#usize) (r : Std.Usize) (l : Std.Usize) :
  Result ((Array (Array Std.U32 256#usize) 7#usize) × Bool)
  := do
  let a := Array.repeat 256#usize 0#u32
  let row := Array.repeat 7#usize a
  sample.try_row_loop { start := 0#usize, «end» := l } rho r row true

/-- [mldsa::sample::try_expand_a]: loop body 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.try_expand_a_loop.body
  (rho : Array Std.U8 32#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U32 256#usize) 7#usize) 8#usize) × Bool) ((Array (Array (Array Std.U32
    256#usize) 7#usize) 8#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, good))
  | some r =>
    let (row, ok1) ← sample.try_row rho r i
    let a ← Array.update rows r row
    ok (cont (iter1, a, good && ok1))

/-- [mldsa::sample::try_expand_a]: loop 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.try_expand_a_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 32#usize)
  (i : Std.Usize)
  (rows : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize)
  (good : Bool) :
  Result ((Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize) × Bool)
  := do
  loop
    (fun (iter1, rows1, good1) => sample.try_expand_a_loop.body rho i iter1
      rows1 good1)
    (iter, rows, good)

/-- [mldsa::sample::try_expand_a]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.try_expand_a
  (set : params.Set) (rho : Array Std.U8 32#usize) :
  Result (ring.Matrix × Bool)
  := do
  let p ← params.Set.params set
  let a := Array.repeat 256#usize 0#u32
  let a1 := Array.repeat 7#usize a
  let rows := Array.repeat 8#usize a1
  let (rows1, good) ←
    sample.try_expand_a_loop { start := 0#usize, «end» := p.k } rho p.l rows
      true
  ok ({ k := p.k, l := p.l, rows := rows1 }, good)

/-- [mldsa::sample::expand_a]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.expand_a
  (set : params.Set) (rho : Array Std.U8 32#usize) : Result ring.Matrix := do
  let (m, _) ← sample.try_expand_a set rho
  ok m

/-- [mldsa::sample::keep_below]: loop body 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.keep_below_loop.body
  (value : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (kept : Array Std.U8 256#usize) (gap : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize) × Std.U8) (Array Std.U8 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some j =>
    let i ← lift (UScalar.cast_fromBool .U8 (gap = 0#u8))
    let i1 ← lift (core.num.U8.wrapping_sub 0#u8 i)
    let i2 ← lift (value &&& i1)
    let i3 ← Array.index_usize kept j
    let i4 ← lift (i3 ||| i2)
    let a ← Array.update kept j i4
    let gap1 ← lift (core.num.U8.wrapping_sub gap 1#u8)
    ok (cont (iter1, a, gap1))

/-- [mldsa::sample::keep_below]: loop 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.keep_below_loop
  (iter : core.ops.range.Range Std.Usize) (kept : Array Std.U8 256#usize)
  (value : Std.U8) (gap : Std.U8) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (iter1, kept1, gap1) => sample.keep_below_loop.body value iter1 kept1
      gap1)
    (iter, kept, gap)

/-- [mldsa::sample::keep_below]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.keep_below
  (kept : Array Std.U8 256#usize) (count : Std.U32) (b : Std.U8)
  (limit : Std.U32) :
  Result (Std.U32 × (Array Std.U8 256#usize))
  := do
  let i ← lift (UScalar.cast .U32 b)
  let i1 ← lift (core.num.U32.wrapping_sub i limit)
  let good ← i1 >>> 31#i32
  let i2 ← lift (core.num.U32.wrapping_sub count 256#u32)
  let room ← i2 >>> 31#i32
  let i3 ← lift (good &&& room)
  let i4 ← lift (UScalar.cast .U8 i3)
  let i5 ← lift (core.num.U8.wrapping_sub 0#u8 i4)
  let value ← lift (b &&& i5)
  let gap ← lift (UScalar.cast .U8 count)
  let kept1 ←
    sample.keep_below_loop { start := 0#usize, «end» := 256#usize } kept value
      gap
  let i6 ← lift (core.num.U32.wrapping_add count good)
  ok (i6, kept1)

/-- [mldsa::sample::coefficient]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.coefficient (eta : Std.U32) (b : Std.U32) : Result Std.U32 := do
  if eta = 2#u32
  then
    let i ← lift (core.num.U32.wrapping_mul b 205#u32)
    let i1 ← i >>> 10#i32
    let i2 ← lift (core.num.U32.wrapping_mul i1 5#u32)
    let i3 ← lift (core.num.U32.wrapping_sub b i2)
    ring.sub 2#u32 i3
  else ring.sub 4#u32 b

/-- [mldsa::sample::bounded]: loop body 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.bounded_loop0.body
  (bytes : Array Std.U8 481#usize) (limit : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (kept : Array Std.U8 256#usize)
  (count : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize) × Std.U32) ((Array Std.U8 256#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kept, count))
  | some i =>
    let i1 ← Array.index_usize bytes i
    let i2 ← lift (i1 &&& 15#u8)
    let (count1, kept1) ← sample.keep_below kept count i2 limit
    let i3 ← Array.index_usize bytes i
    let i4 ← i3 >>> 4#i32
    let (count2, kept2) ← sample.keep_below kept1 count1 i4 limit
    ok (cont (iter1, kept2, count2))

/-- [mldsa::sample::bounded]: loop 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.bounded_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 481#usize)
  (limit : Std.U32) (kept : Array Std.U8 256#usize) (count : Std.U32) :
  Result ((Array Std.U8 256#usize) × Std.U32)
  := do
  loop
    (fun (iter1, kept1, count1) => sample.bounded_loop0.body bytes limit iter1
      kept1 count1)
    (iter, kept, count)

/-- [mldsa::sample::bounded]: loop body 1:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.bounded_loop1.body
  (eta : Std.U32) (kept : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← Array.index_usize kept j
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← sample.coefficient eta i1
    let a1 ← Array.update a j i2
    ok (cont (iter1, a1))

/-- [mldsa::sample::bounded]: loop 1:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.bounded_loop1
  (iter : core.ops.range.Range Std.Usize) (eta : Std.U32)
  (kept : Array Std.U8 256#usize) (a : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, a1) => sample.bounded_loop1.body eta kept iter1 a1)
    (iter, a)

/-- [mldsa::sample::bounded]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.bounded
  (eta : Std.U32) (rho : Array Std.U8 64#usize) (number : Std.U32) :
  Result ((Array Std.U32 256#usize) × Bool)
  := do
  massert (number < 65536#u32)
  let bytes := Array.repeat 481#usize 0#u8
  let x ← keccak.Xof.shake256
  let s ← lift (Array.to_slice rho)
  let x1 ← keccak.Xof.with x s
  let i ← lift (UScalar.cast .U8 number)
  let i1 ← number >>> 8#i32
  let i2 ← lift (UScalar.cast .U8 i1)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i2 ]))
  let x2 ← keccak.Xof.with x1 s1
  let stream ← keccak.Xof.finish x2
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let (_, s3) ← keccak.Stream.squeeze stream s2
  let (bytes1, limit) ←
    if eta = 2#u32
    then let bytes2 := to_slice_mut_back s3
         ok (bytes2, 15#u32)
    else let bytes2 := to_slice_mut_back s3
         ok (bytes2, 9#u32)
  let kept := Array.repeat 256#usize 0#u8
  let (kept1, count) ←
    sample.bounded_loop0 { start := 0#usize, «end» := sample.BOUNDED_BYTES }
      bytes1 limit kept 0#u32
  let a := Array.repeat 256#usize 0#u32
  let a1 ←
    sample.bounded_loop1 { start := 0#usize, «end» := 256#usize } eta kept1 a
  ok (a1, decide (count >= 256#u32))

/-- [mldsa::sample::expand_s]: loop body 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.expand_s_loop0.body
  (rho : Array Std.U8 64#usize) (i : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (s1 : Slice (Array Std.U32 256#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × Bool) ((Slice (Array Std.U32 256#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s1, good))
  | some r =>
    let i1 ← lift (UScalar.cast .U32 r)
    let (a, ok1) ← sample.bounded i rho i1
    let s ← Slice.update s1 r a
    ok (cont (iter1, s, good && ok1))

/-- [mldsa::sample::expand_s]: loop 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.expand_s_loop0
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U32 256#usize)) (i : Std.U32) (good : Bool) :
  Result ((Slice (Array Std.U32 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, s11, good1) => sample.expand_s_loop0.body rho i iter1 s11
      good1)
    (iter, s1, good)

/-- [mldsa::sample::expand_s]: loop body 1:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.expand_s_loop1.body
  (rho : Array Std.U8 64#usize) (i : Std.Usize) (i1 : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (s2 : Slice (Array Std.U32 256#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × Bool) ((Slice (Array Std.U32 256#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s2, good))
  | some r =>
    let i2 ← r + i
    let i3 ← lift (UScalar.cast .U32 i2)
    let (a, ok1) ← sample.bounded i1 rho i3
    let s ← Slice.update s2 r a
    ok (cont (iter1, s, good && ok1))

/-- [mldsa::sample::expand_s]: loop 1:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.expand_s_loop1
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 64#usize)
  (s2 : Slice (Array Std.U32 256#usize)) (i : Std.Usize) (i1 : Std.U32)
  (good : Bool) :
  Result ((Slice (Array Std.U32 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, s21, good1) => sample.expand_s_loop1.body rho i i1 iter1 s21
      good1)
    (iter, s2, good)

/-- [mldsa::sample::expand_s]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.expand_s
  (set : params.Set) (rho : Array Std.U8 64#usize)
  (s1 : Slice (Array Std.U32 256#usize)) (s2 : Slice (Array Std.U32 256#usize))
  :
  Result (Bool × (Slice (Array Std.U32 256#usize)) × (Slice (Array Std.U32
    256#usize)))
  := do
  let p ← params.Set.params set
  let (s11, good) ←
    sample.expand_s_loop0 { start := 0#usize, «end» := p.l } rho s1 p.eta true
  let (s21, good1) ←
    sample.expand_s_loop1 { start := 0#usize, «end» := p.k } rho s2 p.l 
      p.eta good
  ok (good1, s11, s21)

/-- [mldsa::sample::expand_mask]: loop body 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop_body]
def _root_.mldsa.sample.expand_mask_loop.body
  (rho : Array Std.U8 64#usize) (kappa : Std.U32) (i : Std.U32) (i1 : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (y : Slice (Array Std.U32 256#usize))
  (bytes : Array Std.U8 640#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize)) × (Array Std.U8 640#usize)) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some r =>
    let i2 ← lift (UScalar.cast .U32 r)
    let number ← kappa + i2
    let x ← keccak.Xof.shake256
    let s ← lift (Array.to_slice rho)
    let x1 ← keccak.Xof.with x s
    let i3 ← lift (UScalar.cast .U8 number)
    let i4 ← number >>> 8#i32
    let i5 ← lift (UScalar.cast .U8 i4)
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ i3, i5 ]))
    let x2 ← keccak.Xof.with x1 s1
    let stream ← keccak.Xof.finish x2
    let i6 ← lift (UScalar.cast .Usize i1)
    let i7 ← 32#usize * i6
    let (s2, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
        { «end» := i7 }
    let (_, s3) ← keccak.Stream.squeeze stream s2
    let bytes1 := index_mut_back s3
    let s4 ← lift (Array.to_slice bytes1)
    let a ← encode.unpack_centred s4 0#usize i i1
    let s5 ← Slice.update y r a
    ok (cont (iter1, s5, bytes1))

/-- [mldsa::sample::expand_mask]: loop 0:
    Source: 'common/mldsa/src/sample.rs' -/
@[rust_loop]
def _root_.mldsa.sample.expand_mask_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 64#usize)
  (kappa : Std.U32) (y : Slice (Array Std.U32 256#usize)) (i : Std.U32)
  (i1 : Std.U32) (bytes : Array Std.U8 640#usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, y1, bytes1) => sample.expand_mask_loop.body rho kappa i i1
      iter1 y1 bytes1)
    (iter, y, bytes)

/-- [mldsa::sample::expand_mask]:
    Source: 'common/mldsa/src/sample.rs' -/
def _root_.mldsa.sample.expand_mask
  (set : params.Set) (rho : Array Std.U8 64#usize) (kappa : Std.U32)
  (y : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let p ← params.Set.params set
  let i ← lift (UScalar.cast .U32 p.l)
  let i1 ← 65536#u32 - i
  massert (kappa <= i1)
  let bytes := Array.repeat 640#usize 0#u8
  sample.expand_mask_loop { start := 0#usize, «end» := p.l } rho kappa y
    p.gamma1 p.z_bits bytes

end mldsa
