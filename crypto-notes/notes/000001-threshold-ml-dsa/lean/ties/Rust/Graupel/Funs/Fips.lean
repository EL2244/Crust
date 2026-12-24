-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::fips::h_first]:
    Source: 'graupel/core/src/fips.rs' -/
def _root_.graupel.fips.h_first
  (N : Std.Usize) (input : Slice Std.U8) : Result (Array Std.U8 N) := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let a ← hash.h input
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := N }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [graupel::fips::{graupel::fips::PublicKey}::decode]:
    Source: 'graupel/core/src/fips.rs' -/
def _root_.graupel.fips.PublicKey.decode
  (bytes : Array Std.U8 1952#usize) : Result fips.PublicKey := do
  let rho := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes
      { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let rho1 := to_slice_mut_back s2
  let m ← hash.matrix rho1
  let s3 ← lift (Array.to_slice bytes)
  let a ← fips.h_first 64#usize s3
  ok { bytes, a := m, tr := a }

/-- [graupel::fips::LEN_K]
    Source: 'graupel/core/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.graupel.fips.LEN_K : Result Std.Usize := 6#usize * 256#usize

/-- [graupel::fips::Q]
    Source: 'graupel/core/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.graupel.fips.Q : Result Std.U64 := ok (UScalar.cast .U64 mldsa.ring.Q)

/-- [graupel::fips::{graupel::fips::PublicKey}::entry]:
    Source: 'graupel/core/src/fips.rs' -/
def _root_.graupel.fips.PublicKey.entry
  (self : fips.PublicKey) (row : Std.Usize) (column : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let a ← Array.index_usize self.a.rows row
  let a1 ← Array.index_usize a column
  mldsa.ring.intt a1

/-- [graupel::fips::{graupel::fips::PublicKey}::mu]:
    Source: 'graupel/core/src/fips.rs' -/
def _root_.graupel.fips.PublicKey.mu
  (self : fips.PublicKey) (formatted : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice self.tr)
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let input1 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input formatted
  let s1 := alloc.vec.Vec.deref input1
  fips.h_first 64#usize s1

/-- [graupel::fips::challenge]: loop body 0:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.graupel.fips.challenge_loop.body
  (bytes : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.I64 256#usize) (i : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize) × Std.Usize) (Array Std.I64 256#usize))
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
        let n ← i - 207#usize
        let i2 ← Array.index_usize c j
        let c1 ← Array.update c i i2
        let i3 ← n / 8#usize
        let i4 ← Array.index_usize bytes i3
        let i5 ← n % 8#usize
        let i6 ← i4 >>> i5
        let i7 ← i6 % 2#u8
        let i8 ← if i7 = 1#u8
                 then ok (-1)#i64
                 else ok 1#i64
        let a ← Array.update c1 j i8
        let i9 ← i + 1#usize
        ok (cont (iter1, a, i9))
      else ok (cont (iter1, c, i))
    else ok (cont (iter1, c, i))

/-- [graupel::fips::challenge]: loop 0:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop]
def _root_.graupel.fips.challenge_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Array Std.U8 256#usize)
  (c : Array Std.I64 256#usize) (i : Std.Usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, c1, i1) => fips.challenge_loop.body bytes iter1 c1 i1)
    (iter, c, i)

/-- [graupel::fips::challenge]:
    Source: 'graupel/core/src/fips.rs' -/
def _root_.graupel.fips.challenge
  (c_tilde : Array Std.U8 48#usize) : Result (Array Std.I64 256#usize) := do
  let s ← lift (Array.to_slice c_tilde)
  let bytes ← hash.h s
  let c := Array.repeat 256#usize 0#i64
  fips.challenge_loop { start := 8#usize, «end» := 256#usize } bytes c
    207#usize

/-- [graupel::fips::commitment_hash]: loop body 0:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.graupel.fips.commitment_hash_loop.body
  (w1 : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (input : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some k =>
    let i ← 2#usize * k
    let i1 ← Slice.index_usize w1 i
    let i2 ← 2#usize * k
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize w1 i3
    let i5 ← 16#i64 * i4
    let i6 ← i1 + i5
    let i7 ← lift (IScalar.hcast .U8 i6)
    let input1 ← alloc.vec.Vec.push input i7
    ok (cont (iter1, input1))

/-- [graupel::fips::commitment_hash]: loop 0:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop]
def _root_.graupel.fips.commitment_hash_loop
  (iter : core.ops.range.Range Std.Usize) (w1 : Slice Std.I64)
  (input : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, input1) => fips.commitment_hash_loop.body w1 iter1 input1)
    (iter, input)

/-- [graupel::fips::commitment_hash]:
    Source: 'graupel/core/src/fips.rs' -/
def _root_.graupel.fips.commitment_hash
  (mu : Array Std.U8 64#usize) (w1 : Slice Std.I64) :
  Result (Array Std.U8 48#usize)
  := do
  let s ← lift (Array.to_slice mu)
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← fips.LEN_K
  let i1 ← i / 2#usize
  let input1 ←
    fips.commitment_hash_loop { start := 0#usize, «end» := i1 } w1 input
  let s1 := alloc.vec.Vec.deref input1
  fips.h_first 48#usize s1

/-- [graupel::fips::LEN_L]
    Source: 'graupel/core/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.graupel.fips.LEN_L : Result Std.Usize := 5#usize * 256#usize

/-- [graupel::fips::{graupel::fips::PublicKey}::bytes]:
    Source: 'graupel/core/src/fips.rs' -/
def _root_.graupel.fips.PublicKey.impl.bytes
  (self : fips.PublicKey) : Result (Array Std.U8 1952#usize) := do
  ok self.bytes

/-- [graupel::fips::PK_BYTES]
    Source: 'graupel/core/src/fips.rs' -/
@[global_simps, irreducible] def _root_.graupel.fips.PK_BYTES : Std.Usize := 1952#usize

/-- [graupel::fips::polys]: loop body 1:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.graupel.fips.polys_loop0_loop0.body
  {M : Std.Usize} (x : Slice Std.U64) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (Array (Array Std.U32 256#usize) M)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.U32 256#usize) M))) (zeroize.Zeroizing (Array (Array
    Std.U32 256#usize) M)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 256#usize * r
    let i1 ← i + j
    let i2 ← Slice.index_usize x i1
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize M (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) out
    let (a1, index_mut_back) ← Array.index_mut_usize a r
    let i3 ← lift (UScalar.cast .U32 i2)
    let a2 ← Array.update a1 j i3
    let a3 := index_mut_back a2
    let z := deref_mut_back a3
    ok (cont (iter1, z))

/-- [graupel::fips::polys]: loop 1:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop]
def _root_.graupel.fips.polys_loop0_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (out : zeroize.Zeroizing (Array (Array Std.U32 256#usize) M)) (r : Std.Usize)
  :
  Result (zeroize.Zeroizing (Array (Array Std.U32 256#usize) M))
  := do
  loop
    (fun (iter1, out1) => fips.polys_loop0_loop0.body x r iter1 out1)
    (iter, out)

/-- [graupel::fips::polys]: loop body 0:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.graupel.fips.polys_loop0.body
  {M : Std.Usize} (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (Array (Array Std.U32 256#usize) M)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.U32 256#usize) M))) (zeroize.Zeroizing (Array (Array
    Std.U32 256#usize) M)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let out1 ←
      fips.polys_loop0_loop0 { start := 0#usize, «end» := 256#usize } x out r
    ok (cont (iter1, out1))

/-- [graupel::fips::polys]: loop 0:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop]
def _root_.graupel.fips.polys_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (out : zeroize.Zeroizing (Array (Array Std.U32 256#usize) M)) :
  Result (zeroize.Zeroizing (Array (Array Std.U32 256#usize) M))
  := do
  loop
    (fun (iter1, out1) => fips.polys_loop0.body x iter1 out1)
    (iter, out)

/-- [graupel::fips::polys]:
    Source: 'graupel/core/src/fips.rs' -/
def _root_.graupel.fips.polys
  (M : Std.Usize) (x : Slice Std.U64) (count : Std.Usize) :
  Result (zeroize.Zeroizing (Array (Array Std.U32 256#usize) M))
  := do
  let a := Array.repeat 256#usize 0#u32
  let a1 := Array.repeat M a
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize M
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) a1
  fips.polys_loop0 { start := 0#usize, «end» := count } x out

/-- [graupel::fips::{graupel::fips::PublicKey}::times_a]: loop body 1:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.graupel.fips.PublicKey.times_a_loop0_loop0.body
  (w : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 8#usize))
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) out
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 8#usize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        w
    let a1 ← Array.index_usize a r
    let i ← Array.index_usize a1 j
    let i1 ← lift (UScalar.cast .U64 i)
    let v1 ← alloc.vec.Vec.push v i1
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel::fips::{graupel::fips::PublicKey}::times_a]: loop 1:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop]
def _root_.graupel.fips.PublicKey.times_a_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 8#usize))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (r : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => fips.PublicKey.times_a_loop0_loop0.body w r iter1
      out1)
    (iter, out)

/-- [graupel::fips::{graupel::fips::PublicKey}::times_a]: loop body 0:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop_body]
def _root_.graupel.fips.PublicKey.times_a_loop0.body
  (w : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let out1 ←
      fips.PublicKey.times_a_loop0_loop0
        { start := 0#usize, «end» := 256#usize } w out r
    ok (cont (iter1, out1))

/-- [graupel::fips::{graupel::fips::PublicKey}::times_a]: loop 0:
    Source: 'graupel/core/src/fips.rs' -/
@[rust_loop]
def _root_.graupel.fips.PublicKey.times_a_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 8#usize))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => fips.PublicKey.times_a_loop0.body w iter1 out1)
    (iter, out)

/-- [graupel::fips::{graupel::fips::PublicKey}::times_a]:
    Source: 'graupel/core/src/fips.rs' -/
def _root_.graupel.fips.PublicKey.times_a
  (self : fips.PublicKey) (y : Slice Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let y1 ← fips.polys 7#usize y 5#usize
  let a := Array.repeat 256#usize 0#u32
  let a1 := Array.repeat 8#usize a
  let w ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 8#usize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) a1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      7#usize (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) y1
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U32 256#usize))) a2
      ()
  let (a3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 8#usize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))) w
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice (Array Std.U32 256#usize))) a3
      ()
  let s2 ← mldsa.ring.Matrix.times self.a s s1
  let i ← fips.LEN_K
  let v := alloc.vec.Vec.with_capacity Std.U64 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let a4 := index_mut_back s2
  let w1 := deref_mut_back a4
  fips.PublicKey.times_a_loop0 { start := 0#usize, «end» := 6#usize } w1 out

end graupel
