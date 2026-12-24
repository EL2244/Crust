-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::fips::Q]
    Source: 'rime/src/fips.rs' -/
@[global_simps, irreducible] def _root_.rime.fips.Q : Std.I32 := 8380417#i32

/-- [rime::fips::freeze]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.freeze (a : Std.I32) : Result Std.I32 := do
  let i ← a >>> 1#i32
  let i1 ← 1#i32 <<< 21#i32
  let i2 ← lift (core.num.I32.wrapping_add i i1)
  let t ← i2 >>> 22#i32
  let i3 ← lift (core.num.I32.wrapping_mul t fips.Q)
  let r ← lift (core.num.I32.wrapping_sub a i3)
  let i4 ← r >>> 31#i32
  let i5 ← lift (i4 &&& fips.Q)
  ok (core.num.I32.wrapping_add r i5)

/-- [rime::fips::signed]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.signed_loop.body
  (a : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (p : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I32 i1)
    let a1 ← Array.update p i i2
    ok (cont (iter1, a1))

/-- [rime::fips::signed]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.signed_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (p : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, p1) => fips.signed_loop.body a iter1 p1)
    (iter, p)

/-- [rime::fips::signed]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.signed
  (a : Array Std.U32 256#usize) : Result (Array Std.I32 256#usize) := do
  let p := Array.repeat 256#usize 0#i32
  fips.signed_loop { start := 0#usize, «end» := 256#usize } a p

/-- [rime::fips::all_signed]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.all_signed_loop.body
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let a ← Array.index_usize w r
    let a1 ← fips.signed a
    let s ← Slice.update out r a1
    ok (cont (iter1, s))

/-- [rime::fips::all_signed]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.all_signed_loop
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, out1) => fips.all_signed_loop.body w iter1 out1)
    (iter, out)

/-- [rime::fips::all_signed]:
    Source: 'rime/src/fips.rs' -/
@[reducible]
def _root_.rime.fips.all_signed
  (w : Array (Array Std.U32 256#usize) 8#usize) (count : Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  fips.all_signed_loop { start := 0#usize, «end» := count } w out

/-- [rime::fips::residues]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.residues_loop.body
  (p : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← fips.freeze i1
    let i3 ← lift (IScalar.hcast .U32 i2)
    let a1 ← Array.update a i i3
    ok (cont (iter1, a1))

/-- [rime::fips::residues]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.residues_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (a : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, a1) => fips.residues_loop.body p iter1 a1)
    (iter, a)

/-- [rime::fips::residues]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.residues
  (p : Array Std.I32 256#usize) : Result (Array Std.U32 256#usize) := do
  let a := Array.repeat 256#usize 0#u32
  fips.residues_loop { start := 0#usize, «end» := 256#usize } p a

/-- [rime::fips::all_residues]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.all_residues_loop.body
  (v : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let a ← Slice.index_usize v s
    let a1 ← fips.residues a
    let a2 ← Array.update out s a1
    ok (cont (iter1, a2))

/-- [rime::fips::all_residues]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.all_residues_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (out : Array (Array Std.U32 256#usize) 7#usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, out1) => fips.all_residues_loop.body v iter1 out1)
    (iter, out)

/-- [rime::fips::all_residues]:
    Source: 'rime/src/fips.rs' -/
@[reducible]
def _root_.rime.fips.all_residues
  (v : Slice (Array Std.I32 256#usize)) (count : Std.Usize)
  (out : Array (Array Std.U32 256#usize) 7#usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  fips.all_residues_loop { start := 0#usize, «end» := count } v out

/-- [rime::fips::mat_vec]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.mat_vec
  (a : mldsa.ring.Matrix) (v : Slice (Array Std.I32 256#usize))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let hat := Array.repeat 7#usize a1
  let a2 := Array.repeat 256#usize 0#u32
  let w := Array.repeat 8#usize a2
  let hat1 ← fips.all_residues v a.l hat
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut hat1)
  let s1 ← mldsa.ring.vector_ntt s a.l
  let hat2 := to_slice_mut_back s1
  let s2 ← lift (Array.to_slice hat2)
  let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut w)
  let s4 ← mldsa.ring.Matrix.times_ntt a s2 s3
  let w1 := to_slice_mut_back1 s4
  let (s5, to_slice_mut_back2) ← lift (Array.to_slice_mut w1)
  let s6 ← mldsa.ring.vector_intt s5 a.k
  let w2 := to_slice_mut_back2 s6
  let out1 ← fips.all_signed w2 a.k out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) hat2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w2
  ok out1

/-- [rime::fips::ball]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.ball_loop.body
  (bytes : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.I32 256#usize) (i : Std.Usize) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize) × Std.Usize × Std.Usize) (Array Std.I32 256#usize))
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
        let i2 ← Array.index_usize c j
        let c1 ← Array.update c i i2
        let i3 ← n / 8#usize
        let i4 ← Array.index_usize bytes i3
        let i5 ← n % 8#usize
        let i6 ← i4 >>> i5
        let i7 ← lift (i6 &&& 1#u8)
        let i8 ← lift (UScalar.hcast .I32 i7)
        let i9 ← 2#i32 * i8
        let i10 ← 1#i32 - i9
        let a ← Array.update c1 j i10
        let i11 ← i + 1#usize
        let n1 ← n + 1#usize
        ok (cont (iter1, a, i11, n1))
      else ok (cont (iter1, c, i, n))
    else ok (cont (iter1, c, i, n))

/-- [rime::fips::ball]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.ball_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 256#usize)
  (c : Array Std.I32 256#usize) (i : Std.Usize) (n : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, c1, i1, n1) => fips.ball_loop.body bytes iter1 c1 i1 n1)
    (iter, c, i, n)

/-- [rime::fips::ball]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.ball
  (bytes : Array Std.U8 256#usize) (tau : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  let c := Array.repeat 256#usize 0#i32
  let i ← 256#usize - tau
  fips.ball_loop { start := 8#usize, «end» := 256#usize } bytes c i 0#usize

/-- [rime::fips::sample_in_ball]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.sample_in_ball
  (seed : Slice Std.U8) (tau : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  let bytes := Array.repeat 256#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s1 ← hash.shake256 seed s
  let bytes1 := to_slice_mut_back s1
  fips.ball bytes1 tau

/-- [rime::fips::reduced]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.reduced_loop.body
  (sum : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Array.index_usize sum i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let i3 ← mldsa.ring.reduce i2
    let a1 ← Array.update a i i3
    ok (cont (iter1, a1))

/-- [rime::fips::reduced]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 256#usize)
  (a : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, a1) => fips.reduced_loop.body sum iter1 a1)
    (iter, a)

/-- [rime::fips::reduced]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.reduced
  (sum : Array Std.I64 256#usize) : Result (Array Std.U32 256#usize) := do
  let a := Array.repeat 256#usize 0#u32
  fips.reduced_loop { start := 0#usize, «end» := 256#usize } sum a

/-- [rime::fips::settle]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.settle
  (sum : Array Std.I64 256#usize) : Result (Array Std.I32 256#usize) := do
  let a ← fips.reduced sum
  let a1 ← mldsa.ring.intt a
  let out ← fips.signed a1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) a1
  ok out

/-- [rime::fips::ntt]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.ntt
  (p : Array Std.I32 256#usize) : Result (Array Std.I32 256#usize) := do
  let a ← fips.residues p
  let a1 ← mldsa.ring.ntt a
  let out ← fips.signed a1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) a1
  ok out

/-- [rime::fips::add_product]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.add_product_loop.body
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize sum i
    let i2 ← Array.index_usize a i
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← Array.index_usize b i
    let i5 ← lift (IScalar.cast .I64 i4)
    let i6 ← lift (core.num.I64.wrapping_mul i3 i5)
    let i7 ← lift (core.num.I64.wrapping_add i1 i6)
    let a1 ← Array.update sum i i7
    ok (cont (iter1, a1))

/-- [rime::fips::add_product]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 256#usize)
  (b : Array Std.I32 256#usize) (sum : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => fips.add_product_loop.body a b iter1 sum1)
    (iter, sum)

/-- [rime::fips::add_product]:
    Source: 'rime/src/fips.rs' -/
@[reducible]
def _root_.rime.fips.add_product
  (a : Array Std.I32 256#usize) (b : Array Std.I32 256#usize)
  (sum : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  fips.add_product_loop { start := 0#usize, «end» := 256#usize } a b sum

/-- [rime::fips::entry]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.entry
  (a : mldsa.ring.Matrix) (r : Std.Usize) (s : Std.Usize) :
  Result (Array Std.I32 256#usize)
  := do
  let a1 ← Array.index_usize a.rows r
  let x ← Array.index_usize a1 s
  let x1 ← mldsa.ring.intt x
  fips.signed x1

/-- [rime::fips::power2round]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.power2round (r : Std.I32) : Result (Std.I32 × Std.I32) := do
  let i ← lift (IScalar.hcast .U32 r)
  let (r1, r0) ← mldsa.round.power2round i
  let i1 ← lift (UScalar.hcast .I32 r1)
  ok (i1, r0)

/-- [rime::fips::triples]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.triples_loop.body
  (bytes : Array Std.U8 1344#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 256#usize) (j : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize) × Std.Usize) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some t =>
    let i ← 3#usize * t
    let i1 ← Array.index_usize bytes i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← 3#usize * t
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize bytes i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← 256#u32 * i6
    let i8 ← i2 + i7
    let i9 ← 3#usize * t
    let i10 ← i9 + 2#usize
    let i11 ← Array.index_usize bytes i10
    let i12 ← i11 % 128#u8
    let i13 ← lift (UScalar.cast .U32 i12)
    let i14 ← 65536#u32 * i13
    let v ← i8 + i14
    if v < mldsa.ring.Q
    then
      if j < 256#usize
      then
        let a1 ← Array.update a j v
        let j1 ← j + 1#usize
        ok (cont (iter1, a1, j1))
      else ok (cont (iter1, a, j))
    else ok (cont (iter1, a, j))

/-- [rime::fips::triples]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.triples_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 1344#usize)
  (a : Array Std.U32 256#usize) (j : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, a1, j1) => fips.triples_loop.body bytes iter1 a1 j1)
    (iter, a, j)

/-- [rime::fips::triples]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.triples
  (bytes : Array Std.U8 1344#usize) : Result (Array Std.U32 256#usize) := do
  let a := Array.repeat 256#usize 0#u32
  fips.triples_loop { start := 0#usize, «end» := 448#usize } bytes a 0#usize

/-- [rime::fips::uniform]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.uniform
  (rho : Array Std.U8 32#usize) (r : Std.Usize) (s : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let s1 ← lift (Array.to_slice rho)
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let i ← lift (UScalar.cast .U8 s)
  let input1 ← alloc.vec.Vec.push input i
  let i1 ← lift (UScalar.cast .U8 r)
  let input2 ← alloc.vec.Vec.push input1 i1
  let bytes := Array.repeat 1344#usize 0#u8
  let s2 := alloc.vec.Vec.deref input2
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
  let s4 ← hash.shake128 s2 s3
  let bytes1 := to_slice_mut_back s4
  fips.triples bytes1

/-- [rime::fips::expand_row]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.expand_row_loop.body
  (rho : Array Std.U8 32#usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (row : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some s =>
    let a ← fips.uniform rho r s
    let a1 ← Array.update row s a
    ok (cont (iter1, a1))

/-- [rime::fips::expand_row]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.expand_row_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 32#usize)
  (r : Std.Usize) (row : Array (Array Std.U32 256#usize) 7#usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, row1) => fips.expand_row_loop.body rho r iter1 row1)
    (iter, row)

/-- [rime::fips::expand_row]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.expand_row
  (rho : Array Std.U8 32#usize) (r : Std.Usize) (l : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let row := Array.repeat 7#usize a
  fips.expand_row_loop { start := 0#usize, «end» := l } rho r row

/-- [rime::fips::expand_rows]: loop body 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop_body]
def _root_.rime.fips.expand_rows_loop.body
  (rho : Array Std.U8 32#usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U32 256#usize) 7#usize) 8#usize)) (Array (Array (Array Std.U32
    256#usize) 7#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some r =>
    let a ← fips.expand_row rho r l
    let a1 ← Array.update rows r a
    ok (cont (iter1, a1))

/-- [rime::fips::expand_rows]: loop 0:
    Source: 'rime/src/fips.rs' -/
@[rust_loop]
def _root_.rime.fips.expand_rows_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 32#usize)
  (l : Std.Usize)
  (rows : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize) :
  Result (Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize)
  := do
  loop
    (fun (iter1, rows1) => fips.expand_rows_loop.body rho l iter1 rows1)
    (iter, rows)

/-- [rime::fips::expand_rows]:
    Source: 'rime/src/fips.rs' -/
@[reducible]
def _root_.rime.fips.expand_rows
  (rho : Array Std.U8 32#usize) (k : Std.Usize) (l : Std.Usize)
  (rows : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize) :
  Result (Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize)
  := do
  fips.expand_rows_loop { start := 0#usize, «end» := k } rho l rows

/-- [rime::fips::expand_a]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.expand_a
  (level : params.Level) (rho : Array Std.U8 32#usize) :
  Result mldsa.ring.Matrix
  := do
  let a := Array.repeat 256#usize 0#u32
  let a1 := Array.repeat 7#usize a
  let a2 := Array.repeat 8#usize a1
  let a3 ← fips.expand_rows rho level.k level.l a2
  ok { k := level.k, l := level.l, rows := a3 }

/-- [rime::fips::inverse]:
    Source: 'rime/src/fips.rs' -/
def _root_.rime.fips.inverse (d : Std.U64) : Result Std.I32 := do
  match d with
  | 1#uscalar => ok 1#i32
  | 2#uscalar => ok 4190209#i32
  | 6#uscalar => ok 6983681#i32
  | 12#uscalar => ok 7682049#i32
  | _ => ok 6564660#i32

end rime
