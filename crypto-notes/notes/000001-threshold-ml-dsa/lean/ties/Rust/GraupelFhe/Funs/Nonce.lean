-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
import Rust.GraupelFhe.Funs.Generator
import Rust.GraupelFhe.Funs.Kernel
import Rust.GraupelFhe.Funs.Opening
import Rust.GraupelFhe.Funs.OpeningPublic
import Rust.GraupelFhe.Funs.Plaintext
import Rust.GraupelFhe.Funs.Weights
import Rust.GraupelFhe.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::nonce::COUNT]
    Source: 'graupel/fhe/src/nonce.rs' -/
@[global_simps, irreducible]
def _root_.graupel_fhe.nonce.COUNT : Result Std.Usize := generator.ATTEMPTS * generator.POLYS

/-- [graupel_fhe::nonce::phase_share]: loop body 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.nonce.phase_share_loop.body
  (limb : opening.public.PublicLimb) (i : Std.Usize) (halves : Slice Std.U32)
  (share : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (opening.public.PublicLimb × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (limb, out))
  | some part =>
    let i1 ← opening.LIMBS + i
    let i2 ← plaintext.DEGREE
    let i3 ← i1 * i2
    let i4 ← plaintext.PART
    let i5 ← part * i4
    let «at» ← i3 + i5
    let i6 ← plaintext.PART
    let i7 ← part * i6
    let i8 ← part + 1#usize
    let i9 ← plaintext.PART
    let i10 ← i8 * i9
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := i7, «end» := i10 }
    let i11 ← plaintext.PART
    let i12 ← «at» + i11
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) halves { start := «at», «end» := i12 }
    let s2 ← kernel.Kernel.mul limb.row s s1 share
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [graupel_fhe::nonce::phase_share]: loop 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop]
def _root_.graupel_fhe.nonce.phase_share_loop
  (iter : core.ops.range.Range Std.Usize) (limb : opening.public.PublicLimb)
  (i : Std.Usize) (halves : Slice Std.U32) (share : Slice Std.U32)
  (out : Slice Std.U32) :
  Result (opening.public.PublicLimb × (Slice Std.U32))
  := do
  loop
    (fun (iter1, out1) => nonce.phase_share_loop.body limb i halves share iter1
      out1)
    (iter, out)

/-- [graupel_fhe::nonce::phase_share]:
    Source: 'graupel/fhe/src/nonce.rs' -/
def _root_.graupel_fhe.nonce.phase_share
  (limb : opening.public.PublicLimb) (i : Std.Usize) (halves : Slice Std.U32)
  (share : Slice Std.U32) (first : Bool) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let (limb1, out1) ←
    nonce.phase_share_loop { start := 0#usize, «end» := 4#usize } limb i halves
      share out
  if first
  then
    let i1 ← plaintext.DEGREE
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← plaintext.DEGREE
    let i5 ← i3 * i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) halves { start := i2, «end» := i5 }
    kernel.Kernel.add limb1.row out1 s
  else ok out1

/-- [graupel_fhe::nonce::read_out]:
    Source: 'graupel/fhe/src/nonce.rs' -/
def _root_.graupel_fhe.nonce.read_out
  (limb : opening.public.PublicLimb) (phase : Slice Std.U32)
  (weights1 : Slice Std.U64) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let sum ← opening.zeros kernel.ROW
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) sum
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ← kernel.Kernel.lincomb_strided limb.row s phase kernel.ROW weights1
  let v1 := deref_mut_back1 s1
  let sum1 := deref_mut_back v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) sum1
  let s2 := alloc.vec.Vec.deref v2
  let out1 ← opening.scatter out s2 limb.row_order
  let i ← kernel.Kernel.r limb.row
  let i1 ← kernel.Kernel.p limb.row
  let i2 ← kernel.invm i i1
  kernel.Kernel.intt limb.row out1 i2

/-- [graupel_fhe::nonce::append_duals]: loop body 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.nonce.append_duals_loop.body
  (all : Slice (Array Std.I64 240#usize)) (p : Std.U64)
  (matrices : Array (alloc.vec.Vec Std.U64) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let a ← Slice.index_usize all «at»
    let v ← weights.dual_values matrices a p
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (cont (iter1, out1))

/-- [graupel_fhe::nonce::append_duals]: loop 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop]
def _root_.graupel_fhe.nonce.append_duals_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (all : Slice (Array Std.I64 240#usize)) (p : Std.U64)
  (matrices : Array (alloc.vec.Vec Std.U64) 3#usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => nonce.append_duals_loop.body all p matrices iter1
      out1)
    (iter, out)

/-- [graupel_fhe::nonce::append_duals]:
    Source: 'graupel/fhe/src/nonce.rs' -/
def _root_.graupel_fhe.nonce.append_duals
  (out : alloc.vec.Vec Std.U64) (all : Slice (Array Std.I64 240#usize))
  (p : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let matrices ← weights.inverse_matrices p
  let i := Slice.len all
  nonce.append_duals_loop { start := 0#usize, «end» := i } out all p matrices

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::new]: loop body 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.nonce.NonceReader.new_loop0.body
  (roots : alloc.vec.Vec (Array Std.U64 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.I64 240#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 240#usize))) (alloc.vec.Vec (Array Std.I64 240#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some «at» =>
    let s := alloc.vec.Vec.deref roots
    let i ← «at» / generator.POLYS
    let i1 ← «at» % generator.POLYS
    let a ← weights.nonce_weights s i i1
    let all1 ← alloc.vec.Vec.push all a
    ok (cont (iter1, all1))

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::new]: loop 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop]
def _root_.graupel_fhe.nonce.NonceReader.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (roots : alloc.vec.Vec (Array Std.U64 2#usize))
  (all : alloc.vec.Vec (Array Std.I64 240#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 240#usize))
  := do
  loop
    (fun (iter1, all1) => nonce.NonceReader.new_loop0.body roots iter1 all1)
    (iter, all)

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::new]: loop body 1:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.nonce.NonceReader.new_loop1.body
  (all : alloc.vec.Vec (Array Std.I64 240#usize))
  (iter : core.ops.range.Range Std.Usize) (weights1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights1)
  | some i =>
    let s := alloc.vec.Vec.deref all
    let i1 ← Array.index_usize opening.PRIMES i
    let weights2 ← nonce.append_duals weights1 s i1
    ok (cont (iter1, weights2))

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::new]: loop 1:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop]
def _root_.graupel_fhe.nonce.NonceReader.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.I64 240#usize))
  (weights1 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, weights2) => nonce.NonceReader.new_loop1.body all iter1
      weights2)
    (iter, weights1)

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::new]:
    Source: 'graupel/fhe/src/nonce.rs' -/
def _root_.graupel_fhe.nonce.NonceReader.new : Result nonce.NonceReader := do
  let roots ← weights.roots
  let i ← nonce.COUNT
  let all := alloc.vec.Vec.with_capacity (Array Std.I64 240#usize) i
  let i1 ← nonce.COUNT
  let all1 ←
    nonce.NonceReader.new_loop0 { start := 0#usize, «end» := i1 } roots all
  let weights1 ←
    nonce.NonceReader.new_loop1 { start := 0#usize, «end» := opening.LIMBS }
      all1 (alloc.vec.Vec.new Std.U64)
  let pr ← opening.public.PublicRing.on true
  ok { limbs := pr, weights := weights1 }

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::weights]:
    Source: 'graupel/fhe/src/nonce.rs' -/
def _root_.graupel_fhe.nonce.NonceReader.impl.weights
  (self : nonce.NonceReader) (i : Std.Usize) («at» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i1 ← nonce.COUNT
  let i2 ← i * i1
  let i3 ← i2 + «at»
  let i4 ← i3 * plaintext.ROWS
  let i5 ← nonce.COUNT
  let i6 ← i * i5
  let i7 ← i6 + «at»
  let i8 ← i7 + 1#usize
  let i9 ← i8 * plaintext.ROWS
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
    self.weights { start := i4, «end» := i9 }

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::limb]: loop body 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.nonce.NonceReader.limb_loop0.body
  (i : Std.Usize) (ciphertexts : Slice Std.U32) (share : Slice Std.U32)
  (first : Bool) (limb : opening.public.PublicLimb) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (phases : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phases)
  | some c =>
    let i1 ← c * size
    let i2 ← c + 1#usize
    let i3 ← i2 * size
    let halves ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) ciphertexts { start := i1, «end» := i3 }
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) phases
    let i4 ← plaintext.DEGREE
    let i5 ← c * i4
    let i6 ← c + 1#usize
    let i7 ← plaintext.DEGREE
    let i8 ← i6 * i7
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i5, «end» := i8 }
    let s1 ← nonce.phase_share limb i halves share first s
    let v1 := index_mut_back s1
    let phases1 := deref_mut_back v1
    ok (cont (iter1, phases1))

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::limb]: loop 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop]
def _root_.graupel_fhe.nonce.NonceReader.limb_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (ciphertexts : Slice Std.U32) (share : Slice Std.U32) (first : Bool)
  (limb : opening.public.PublicLimb)
  (phases : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (size : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, phases1) => nonce.NonceReader.limb_loop0.body i ciphertexts
      share first limb size iter1 phases1)
    (iter, phases)

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::limb]: loop body 1:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.nonce.NonceReader.limb_loop1.body
  (v : alloc.vec.Vec opening.public.PublicLimb) (v1 : alloc.vec.Vec Std.U64)
  (i : Std.Usize) (limb : opening.public.PublicLimb)
  (phases : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let i1 ← «at» / generator.POLYS
    let i2 ← «at» % generator.POLYS
    let np ← generator.nonce_place i1 i2
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) phases
    let i3 ← plaintext.DEGREE
    let i4 ← np.ciphertext * i3
    let i5 ← np.ciphertext + 1#usize
    let i6 ← plaintext.DEGREE
    let i7 ← i5 * i6
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v2 { start := i4, «end» := i7 }
    let s1 ←
      nonce.NonceReader.impl.weights { limbs := v, weights := v1 } i «at»
    let i8 ← «at» * kernel.ROW
    let i9 ← «at» + 1#usize
    let i10 ← i9 * kernel.ROW
    let (s2, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := i8, «end» := i10 }
    let s3 ← nonce.read_out limb s s1 s2
    let out1 := index_mut_back s3
    ok (cont (iter1, out1))

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::limb]: loop 1:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop]
def _root_.graupel_fhe.nonce.NonceReader.limb_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec opening.public.PublicLimb) (v1 : alloc.vec.Vec Std.U64)
  (i : Std.Usize) (out : Slice Std.U32) (limb : opening.public.PublicLimb)
  (phases : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => nonce.NonceReader.limb_loop1.body v v1 i limb phases
      iter1 out1)
    (iter, out)

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::limb]:
    Source: 'graupel/fhe/src/nonce.rs' -/
def _root_.graupel_fhe.nonce.NonceReader.limb
  (self : nonce.NonceReader) (i : Std.Usize) (ciphertexts : Slice Std.U32)
  (share : Slice Std.U32) (first : Bool) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let limb ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      opening.public.PublicLimb) self.limbs i
  let i1 ← plaintext.DEGREE
  let i2 ← 2#usize * i1
  let phases ← opening.zeros i2
  let i3 ← 2#usize * opening.LIMBS
  let i4 ← plaintext.DEGREE
  let size ← i3 * i4
  let phases1 ←
    nonce.NonceReader.limb_loop0 { start := 0#usize, «end» := 2#usize } i
      ciphertexts share first limb phases size
  let i5 ← nonce.COUNT
  nonce.NonceReader.limb_loop1 { start := 0#usize, «end» := i5 } self.limbs
    self.weights i out limb phases1

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::shares]: loop body 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop_body]
def _root_.graupel_fhe.nonce.NonceReader.shares_loop.body
  (self : nonce.NonceReader) (ciphertexts : Slice Std.U32)
  (share : Slice Std.U32) (first : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← plaintext.PART
    let i2 ← i * i1
    let i3 ← i + 1#usize
    let i4 ← plaintext.PART
    let i5 ← i3 * i4
    let own ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) share { start := i2, «end» := i5 }
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i6 ← nonce.COUNT
    let i7 ← i * i6
    let i8 ← i7 * kernel.ROW
    let i9 ← i + 1#usize
    let i10 ← nonce.COUNT
    let i11 ← i9 * i10
    let i12 ← i11 * kernel.ROW
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i8, «end» := i12 }
    let s1 ← nonce.NonceReader.limb self i ciphertexts own first s
    let v1 := index_mut_back s1
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::shares]: loop 0:
    Source: 'graupel/fhe/src/nonce.rs' -/
@[rust_loop]
def _root_.graupel_fhe.nonce.NonceReader.shares_loop
  (iter : core.ops.range.Range Std.Usize) (self : nonce.NonceReader)
  (ciphertexts : Slice Std.U32) (share : Slice Std.U32) (first : Bool)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => nonce.NonceReader.shares_loop.body self ciphertexts
      share first iter1 out1)
    (iter, out)

/-- [graupel_fhe::nonce::{graupel_fhe::nonce::NonceReader}::shares]:
    Source: 'graupel/fhe/src/nonce.rs' -/
def _root_.graupel_fhe.nonce.NonceReader.shares
  (self : nonce.NonceReader) (ciphertexts : Slice Std.U32)
  (share : Slice Std.U32) (first : Bool) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← nonce.COUNT
  let i1 ← opening.LIMBS * i
  let i2 ← i1 * kernel.ROW
  let out ← opening.zeros i2
  nonce.NonceReader.shares_loop { start := 0#usize, «end» := opening.LIMBS }
    self ciphertexts share first out

end graupel_fhe
