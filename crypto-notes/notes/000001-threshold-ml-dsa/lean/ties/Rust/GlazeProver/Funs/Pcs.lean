-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProver.Types
import Rust.GlazeProver.Funs.CoreSrcIterAdaptersMap
import Rust.GlazeProver.Funs.Hash
import Rust.GlazeProver.Funs.Poly
import Rust.GlazeProver.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

/-- [glaze_proof::pcs::{impl core::ops::drop::Drop for glaze_proof::pcs::Batch}::drop]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Batch.Insts.CoreOpsDropDrop.drop
  (self : pcs.Batch) : Result pcs.Batch := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes)) self.matrix
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes)) self.extra
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes)) self.polys
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.table
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.salts
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes) self.test
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.root
  ok
    {
      self
        with
        matrix := v,
        extra := v1,
        polys := v2,
        table := v3,
        salts := v4,
        root := a,
        test := v5
    }

/-- [glaze_proof::pcs::coefficient]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.coefficient
  (a : Slice field.Fp) (i : Std.Usize) : Result field.Fp := do
  let i1 := Slice.len a
  if i < i1
  then Slice.index_usize a i
  else ok field.Fp.ZERO

/-- [glaze_proof::pcs::poly_matrix]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.poly_matrix_loop0_loop0.body
  (sh : pcs.Shape) (a : Slice field.Fp) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some r =>
    let i ← c * sh.mu
    let i1 ← i + r
    let f ← pcs.coefficient a i1
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) m r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v c
    let v1 := index_mut_back1 f
    let m1 := index_mut_back v1
    ok (cont (iter1, m1))

/-- [glaze_proof::pcs::poly_matrix]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.poly_matrix_loop0_loop0
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fp)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, m1) => pcs.poly_matrix_loop0_loop0.body sh a c iter1 m1)
    (iter, m)

/-- [glaze_proof::pcs::poly_matrix]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.poly_matrix_loop0_loop1.body
  (sh : pcs.Shape) (a : Slice field.Fp) (delta : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some r =>
    let i ← c * sh.mu
    let i1 ← i + r
    let i2 ← i1 - delta
    let f ← pcs.coefficient a i2
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) m r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v c
    let v1 := index_mut_back1 f
    let m1 := index_mut_back v1
    ok (cont (iter1, m1))

/-- [glaze_proof::pcs::poly_matrix]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.poly_matrix_loop0_loop1
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fp)
  (delta : Std.Usize) (m : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, m1) => pcs.poly_matrix_loop0_loop1.body sh a delta c iter1 m1)
    (iter, m)

/-- [glaze_proof::pcs::poly_matrix]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.poly_matrix_loop0.body
  (sh : pcs.Shape) (a : Slice field.Fp) (nuj : Std.Usize) (delta : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some c =>
    let i ← c + 1#usize
    if i < nuj
    then
      let m1 ←
        pcs.poly_matrix_loop0_loop0 sh { start := 0#usize, «end» := sh.mu } a m
          c
      ok (cont (iter1, m1))
    else
      let i1 ← sh.mu + sh.lp
      let m1 ←
        pcs.poly_matrix_loop0_loop1 sh { start := delta, «end» := i1 } a delta
          m c
      ok (cont (iter1, m1))

/-- [glaze_proof::pcs::poly_matrix]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.poly_matrix_loop0
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fp)
  (nuj : Std.Usize) (delta : Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, m1) => pcs.poly_matrix_loop0.body sh a nuj delta iter1 m1)
    (iter, m)

/-- [glaze_proof::pcs::poly_matrix]: loop body 4:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.poly_matrix_loop1_loop0.body
  (sh : pcs.Shape) (nuj : Std.Usize) (delta : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) (mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, m))
  | some i =>
    let (x, coins1) ← hash.sample_fp coins
    let i1 ← sh.mu + i
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) m i1
    let i2 ← c - 1#usize
    let (f, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v i2
    let f1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f x
    let i3 ← c + 1#usize
    if i3 < nuj
    then
      let v1 := index_mut_back1 f1
      let m1 := index_mut_back v1
      let (v2, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec field.Fp)) m1 i
      let (f2, index_mut_back3) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          field.Fp) v2 c
      let f3 ← field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f2 x
      let v3 := index_mut_back3 f3
      let m2 := index_mut_back2 v3
      ok (cont (iter1, coins1, m2))
    else
      let v1 := index_mut_back1 f1
      let m1 := index_mut_back v1
      let i4 ← delta + i
      let (v2, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec field.Fp)) m1 i4
      let (f2, index_mut_back3) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          field.Fp) v2 c
      let f3 ← field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f2 x
      let v3 := index_mut_back3 f3
      let m2 := index_mut_back2 v3
      ok (cont (iter1, coins1, m2))

/-- [glaze_proof::pcs::poly_matrix]: loop 4:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.poly_matrix_loop1_loop0
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (nuj : Std.Usize) (delta : Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (c : Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, coins1, m1) => pcs.poly_matrix_loop1_loop0.body sh nuj delta c
      iter1 coins1 m1)
    (iter, coins, m)

/-- [glaze_proof::pcs::poly_matrix]: loop body 3:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.poly_matrix_loop1.body
  (sh : pcs.Shape) (nuj : Std.Usize) (delta : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) ((alloc.vec.Vec (alloc.vec.Vec
    field.Fp)) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, coins))
  | some c =>
    let (coins1, m1) ←
      pcs.poly_matrix_loop1_loop0 sh { start := 0#usize, «end» := sh.lp } coins
        nuj delta m c
    ok (cont (iter1, coins1, m1))

/-- [glaze_proof::pcs::poly_matrix]: loop 3:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.poly_matrix_loop1
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (nuj : Std.Usize) (delta : Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, m1) => pcs.poly_matrix_loop1.body sh nuj delta iter1
      coins1 m1)
    (iter, coins, m)

/-- [glaze_proof::pcs::poly_matrix]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.poly_matrix
  (sh : pcs.Shape) (j : Std.Usize) (a : Slice field.Fp)
  (coins : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × mldsa.keccak.Stream)
  := do
  let nuj ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      sh.cols j
  let delta ← pcs.Shape.shift sh j
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO nuj
  let i ← sh.mu + sh.lp
  let m ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v i
  let m1 ←
    pcs.poly_matrix_loop0 sh { start := 0#usize, «end» := nuj } a nuj delta m
  pcs.poly_matrix_loop1 sh { start := 1#usize, «end» := nuj } coins nuj delta
    m1

/-- [glaze_proof::pcs::stacked]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.stacked_loop0_loop0_loop0.body
  (layer : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (c : Std.Usize) (k : Std.Usize) (col : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done matrix)
  | some r =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) m
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) v r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 c
    let i ← k * layer
    let i1 ← i + r
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) matrix i1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v2 col
    let v3 := index_mut_back1 f
    let matrix1 := index_mut_back v3
    ok (cont (iter1, matrix1))

/-- [glaze_proof::pcs::stacked]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.stacked_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (layer : Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (c : Std.Usize) (k : Std.Usize) (col : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, matrix1) => pcs.stacked_loop0_loop0_loop0.body layer m c k col
      iter1 matrix1)
    (iter, matrix)

/-- [glaze_proof::pcs::stacked]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.stacked_loop0_loop0.body
  (sh : pcs.Shape) (v : alloc.vec.Vec Std.Usize) (layer : Std.Usize)
  (j : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (iter : core.ops.range.Range Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done matrix)
  | some c =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let g ← i + c
    let k ← g / sh.nc
    let col ← g % sh.nc
    let matrix1 ←
      pcs.stacked_loop0_loop0_loop0 { start := 0#usize, «end» := layer } layer
        matrix m c k col
    ok (cont (iter1, matrix1))

/-- [glaze_proof::pcs::stacked]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.stacked_loop0_loop0
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (layer : Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (j : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, matrix1) => pcs.stacked_loop0_loop0.body sh v layer j m iter1
      matrix1)
    (iter, matrix)

/-- [glaze_proof::pcs::stacked]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.stacked_loop0.body
  (sh : pcs.Shape) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (nc : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.U32)
  (i8 : poly.Interp) (polys : Slice (alloc.vec.Vec field.Fp))
  (layer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream)
  (matrix : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) ((alloc.vec.Vec (alloc.vec.Vec
    field.Fp)) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (matrix, coins))
  | some j =>
    let v3 ← Slice.index_usize polys j
    let i9 := alloc.vec.Vec.len v3
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v j
    let i11 ← i10 + 1#usize
    massert (i9 <= i11)
    let v4 ← Slice.index_usize polys j
    let s := alloc.vec.Vec.deref v4
    let (v5, coins1) ←
      pcs.poly_matrix
        {
          lp := i,
          mu := i1,
          beta := i2,
          degs := v,
          cols := v1,
          first := v2,
          nu := i3,
          nc,
          nr := i4,
          queries := i5,
          eta := i6,
          log_n := i7,
          lvcs := i8
        } j s coins
    let m ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes))) v5
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        j
    let matrix1 ←
      pcs.stacked_loop0_loop0 sh { start := 0#usize, «end» := i12 } v2 layer
        matrix j m
    ok (cont (iter1, coins1, matrix1))

/-- [glaze_proof::pcs::stacked]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.stacked_loop0
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (nc : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.U32) (i8 : poly.Interp)
  (polys : Slice (alloc.vec.Vec field.Fp)) (coins : mldsa.keccak.Stream)
  (layer : Std.Usize) (matrix : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, matrix1) => pcs.stacked_loop0.body sh i i1 i2 v v1 v2
      i3 nc i4 i5 i6 i7 i8 polys layer iter1 coins1 matrix1)
    (iter, coins, matrix)

/-- [glaze_proof::pcs::stacked]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.stacked
  (sh : pcs.Shape) (polys : Slice (alloc.vec.Vec field.Fp))
  (coins : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × mldsa.keccak.Stream)
  := do
  let layer ← sh.mu + sh.lp
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO sh.nc
  let matrix ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v sh.nr
  let i := Slice.len polys
  pcs.stacked_loop0 sh { start := 0#usize, «end» := i } sh.lp sh.mu sh.beta
    sh.degs sh.cols sh.first sh.nu sh.nc sh.nr sh.queries sh.eta sh.log_n
    sh.lvcs polys coins layer matrix

/-- [glaze_proof::pcs::drawn]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.drawn_loop0.body
  (sh : pcs.Shape) (i : poly.Interp)
  (matrix : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (extra : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (rows : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec
    field.Fp))) (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec field.Fp))
    × (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, extra, rows))
  | some i1 =>
    let (e, coins1) ← hash.sample_fps coins sh.queries
    let i2 ← sh.nc + sh.queries
    let v := alloc.vec.Vec.with_capacity field.Fp i2
    let values ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) values
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) matrix i1
    let s := alloc.vec.Vec.deref v2
    let v3 ← alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone v1 s
    let values1 := deref_mut_back v3
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) values1
    let s1 := alloc.vec.Vec.deref e
    let v5 ←
      alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone v4 s1
    let values2 := deref_mut_back1 v5
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) values2
    let s2 := alloc.vec.Vec.deref v6
    let v7 ← poly.Interp.coeffs i s2
    let rows1 ← alloc.vec.Vec.push rows v7
    let extra1 ← alloc.vec.Vec.push extra e
    ok (cont (iter1, coins1, extra1, rows1))

/-- [glaze_proof::pcs::drawn]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.drawn_loop0
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize) (i : poly.Interp)
  (coins : mldsa.keccak.Stream)
  (matrix : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (extra : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (rows : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec field.Fp)) ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, coins1, extra1, rows1) => pcs.drawn_loop0.body sh i matrix
      iter1 coins1 extra1 rows1)
    (iter, coins, extra, rows)

/-- [glaze_proof::pcs::drawn]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.drawn_loop1.body
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (rows : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))) (mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, rows))
  | some _ =>
    let i ← sh.nc + sh.queries
    let (v, coins1) ← hash.sample_fps coins i
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, coins1, rows1))

/-- [glaze_proof::pcs::drawn]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.drawn_loop1
  (sh : pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (rows : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, coins1, rows1) => pcs.drawn_loop1.body sh iter1 coins1 rows1)
    (iter, coins, rows)

/-- [glaze_proof::pcs::drawn]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.drawn
  (sh : pcs.Shape) (polys : Slice (alloc.vec.Vec field.Fp))
  (coins : mldsa.keccak.Stream) (h : pcs.Hashers) :
  Result (pcs.Batch × mldsa.keccak.Stream)
  := do
  let i := Slice.len polys
  let i1 := alloc.vec.Vec.len sh.degs
  massert (i = i1)
  let (matrix, coins1) ← pcs.stacked sh polys coins
  let extra := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) sh.nr
  let i2 ← sh.nr + sh.eta
  let rows := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i2
  let (coins2, extra1, rows1) ←
    pcs.drawn_loop0 sh { start := 0#usize, «end» := sh.nr } sh.lvcs coins1
      matrix extra rows
  let (coins3, rows2) ←
    pcs.drawn_loop1 sh { start := 0#usize, «end» := sh.eta } coins2 rows1
  let i3 ← 1#usize <<< sh.log_n
  let i4 ← i3 * h.salt
  let salts ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut salts)
  let (coins4, s1) ← mldsa.keccak.Stream.squeeze coins3 s
  let salts1 := deref_mut_back s1
  let a := Array.repeat 64#usize 0#u8
  ok
    ({
       matrix,
       extra := extra1,
       polys := rows2,
       table := (alloc.vec.Vec.new field.Fp),
       salts := salts1,
       tree := (pcs.Nodes.Cap (alloc.vec.Vec.new (Array Std.U8 64#usize))),
       root := a,
       test := (alloc.vec.Vec.new field.Fp)
     }, coins4)

/-- [glaze_proof::pcs::commit::{impl core::ops::function::FnMut<(usize,), usize> for glaze_proof::pcs::commit::{closure}<'_0>}::call_mut]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.commit.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut
  (c : pcs.commit.closure) (tupled_args : Std.Usize) :
  Result (Std.Usize × pcs.commit.closure)
  := do
  let i ← pcs.Shape.exponent c tupled_args
  ok (i, c)

/-- [glaze_proof::pcs::commit::{impl core::ops::function::FnOnce<(usize,), usize> for glaze_proof::pcs::commit::{closure}<'_0>}::call_once]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.commit.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
  (c : pcs.commit.closure) (i : Std.Usize) : Result Std.Usize := do
  let (i1, _) ←
    pcs.commit.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut c i
  ok i1

/-- Trait implementation: [glaze_proof::pcs::commit::{impl core::ops::function::FnOnce<(usize,), usize> for glaze_proof::pcs::commit::{closure}<'_0>}]
    Source: 'glaze/proof/src/pcs.rs' -/
@[reducible]
def _root_.glaze_proof.pcs.commit.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize :
  core.ops.function.FnOnce pcs.commit.closure Std.Usize Std.Usize := {
  call_once :=
    pcs.commit.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
}

/-- Trait implementation: [glaze_proof::pcs::commit::{impl core::ops::function::FnMut<(usize,), usize> for glaze_proof::pcs::commit::{closure}<'_0>}]
    Source: 'glaze/proof/src/pcs.rs' -/
@[reducible]
def _root_.glaze_proof.pcs.commit.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize :
  core.ops.function.FnMut pcs.commit.closure Std.Usize Std.Usize := {
  FnOnceInst := pcs.commit.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
  call_mut :=
    pcs.commit.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut
}

/-- [glaze_proof::pcs::commit]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.commit_loop0_loop0.body
  (width : Std.Usize) (order : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (ev : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) ev
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        order p
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1
        i1
    let i2 ← p * width
    let i3 ← i2 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v i3
    let v2 := index_mut_back f
    ok (cont (iter1, v2))

/-- [glaze_proof::pcs::commit]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.commit_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fp)
  (width : Std.Usize) (order : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (ev : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, v1) => pcs.commit_loop0_loop0.body width order i ev iter1 v1)
    (iter, v)

/-- [glaze_proof::pcs::commit]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.commit_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (n : Std.Usize)
  (width : Std.Usize) (shift : field.Fp) (order : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) v i
    let s := alloc.vec.Vec.deref v2
    let v3 ← poly.coset_evals s n shift
    let ev ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v3
    let v4 ←
      pcs.commit_loop0_loop0 { start := 0#usize, «end» := n } v1 width order i
        ev
    ok (cont (iter1, v4))

/-- [glaze_proof::pcs::commit]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.commit_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (v1 : alloc.vec.Vec field.Fp)
  (n : Std.Usize) (width : Std.Usize) (shift : field.Fp)
  (order : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, v2) => pcs.commit_loop0.body v n width shift order iter1 v2)
    (iter, v1)

/-- [glaze_proof::pcs::commit]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.commit_loop1.body
  (h : pcs.Hashers) (v : alloc.vec.Vec field.Fp) (v1 : alloc.vec.Vec Std.U8)
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (pcs.Hashers × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, leaves))
  | some p =>
    let i ← p * h.salt
    let i1 ← p + 1#usize
    let i2 ← i1 * h.salt
    let salt ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i, «end» := i2 }
    let i3 ← p * width
    let i4 ← p + 1#usize
    let i5 ← i4 * width
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp)
        v { start := i3, «end» := i5 }
    let a ← pcs.leaf h p s salt
    let leaves1 ← alloc.vec.Vec.push leaves a
    ok (cont (iter1, leaves1))

/-- [glaze_proof::pcs::commit]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.commit_loop1
  (iter : core.ops.range.Range Std.Usize) (h : pcs.Hashers)
  (v : alloc.vec.Vec field.Fp) (v1 : alloc.vec.Vec Std.U8) (width : Std.Usize)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (pcs.Hashers × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, leaves1) => pcs.commit_loop1.body h v v1 width iter1 leaves1)
    (iter, leaves)

/-- [glaze_proof::pcs::commit]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.commit
  (sh : pcs.Shape) (polys : Slice (alloc.vec.Vec field.Fp))
  (coins : mldsa.keccak.Stream) (h : pcs.Hashers) :
  Result (pcs.Batch × mldsa.keccak.Stream)
  := do
  let (batch, coins1) ← pcs.drawn sh polys coins h
  let n ← 1#usize <<< sh.log_n
  let width ← sh.nr + sh.eta
  let i ← n * width
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i
  let shift ← pcs.domain_shift
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      pcs.commit.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize
      { start := 0#usize, «end» := n } sh
  let order ←
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      pcs.commit.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize)
      (core.iter.traits.collect.FromIteratorVec Std.Usize) m
  let v1 ←
    pcs.commit_loop0 { start := 0#usize, «end» := width } batch.polys v n width
      shift order
  let leaves := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) n
  let (h1, leaves1) ←
    pcs.commit_loop1 { start := 0#usize, «end» := n } h v1 batch.salts width
      leaves
  let tree ← hash.Tree.build leaves1 h1.node
  let a ← hash.Tree.root tree
  ok ({ batch with table := v1, tree := (pcs.Nodes.Whole tree), root := a },
    coins1)

/-- [glaze_proof::pcs::commit_from_cap]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.commit_from_cap
  (sh : pcs.Shape) (polys : Slice (alloc.vec.Vec field.Fp))
  (coins : mldsa.keccak.Stream) (h : pcs.Hashers)
  (cap : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((Option pcs.Batch) × mldsa.keccak.Stream)
  := do
  let i := alloc.vec.Vec.len cap
  let i1 ← lift (core.num.U32.saturating_sub sh.log_n pcs.CAP)
  let i2 ← 1#usize <<< i1
  if i != i2
  then ok (none, coins)
  else
    if sh.log_n < pcs.CAP
    then ok (none, coins)
    else
      let (batch, coins1) ← pcs.drawn sh polys coins h
      let v ←
        alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize
          core.clone.CloneU8) cap
      let t ← hash.Tree.build v h.node
      let a ← hash.Tree.root t
      ok (some { batch with tree := (pcs.Nodes.Cap cap), root := a }, coins1)

/-- [glaze_proof::pcs::weighed]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.weighed_loop.body
  (rows : Slice (alloc.vec.Vec field.Fp)) (first : Std.Usize)
  (column : Std.Usize) (weights : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (acc : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some r =>
    let f ← Slice.index_usize weights r
    let i ← first + r
    let v ← Slice.index_usize rows i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v
        column
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let acc1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign acc f2
    ok (cont (iter1, acc1))

/-- [glaze_proof::pcs::weighed]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.weighed_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec field.Fp)) (first : Std.Usize)
  (column : Std.Usize) (weights : Slice field.Fp) (acc : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, acc1) => pcs.weighed_loop.body rows first column weights iter1
      acc1)
    (iter, acc)

/-- [glaze_proof::pcs::weighed]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.weighed
  (rows : Slice (alloc.vec.Vec field.Fp)) (first : Std.Usize)
  (column : Std.Usize) (weights : Slice field.Fp) :
  Result field.Fp
  := do
  let i := Slice.len weights
  pcs.weighed_loop { start := 0#usize, «end» := i } rows first column weights
    field.Fp.ZERO

/-- [glaze_proof::pcs::add_weighed]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.add_weighed_loop.body
  (rows : Slice (alloc.vec.Vec field.Fp)) (width : Std.Usize)
  (weights : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← g / width
    let i1 := Slice.len weights
    let i2 ← i * i1
    let i3 ← g % width
    let f ← pcs.weighed rows i2 i3 weights
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [glaze_proof::pcs::add_weighed]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.add_weighed_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp)
  (rows : Slice (alloc.vec.Vec field.Fp)) (width : Std.Usize)
  (weights : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => pcs.add_weighed_loop.body rows width weights iter1
      out1)
    (iter, out)

/-- [glaze_proof::pcs::add_weighed]:
    Source: 'glaze/proof/src/pcs.rs' -/
@[reducible]
def _root_.glaze_proof.pcs.add_weighed
  (out : alloc.vec.Vec field.Fp) (rows : Slice (alloc.vec.Vec field.Fp))
  (count : Std.Usize) (width : Std.Usize) (weights : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  pcs.add_weighed_loop { start := 0#usize, «end» := count } out rows width
    weights

/-- [glaze_proof::pcs::place_of]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.place_of_loop.body
  (list : Slice Std.Usize) (j : Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len list
  if «at» < i
  then
    let i1 ← Slice.index_usize list «at»
    if i1 != j
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else ok (done «at»)
  else ok (done «at»)

/-- [glaze_proof::pcs::place_of]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.place_of_loop
  (list : Slice Std.Usize) (j : Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => pcs.place_of_loop.body list j at1)
    «at»

/-- [glaze_proof::pcs::place_of]:
    Source: 'glaze/proof/src/pcs.rs' -/
@[reducible]
def _root_.glaze_proof.pcs.place_of
  (list : Slice Std.Usize) (j : Std.Usize) : Result Std.Usize := do
  pcs.place_of_loop list j 0#usize

/-- [glaze_proof::pcs::on_coset]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.on_coset_loop.body
  (poly1 : Slice field.Fp) (c : field.Fp) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (folded : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) (ck : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fp)) × field.Fp) (zeroize.Zeroizing (alloc.vec.Vec
    field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done folded)
  | some e =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) folded
    let i ← e % size
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v i
    let f1 ← Slice.index_usize poly1 e
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 ck
    let f3 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let ck1 ← field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign ck c
    let v1 := index_mut_back f3
    let folded1 := deref_mut_back v1
    ok (cont (iter1, folded1, ck1))

/-- [glaze_proof::pcs::on_coset]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.on_coset_loop
  (iter : core.ops.range.Range Std.Usize) (poly1 : Slice field.Fp)
  (c : field.Fp) (size : Std.Usize)
  (folded : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) (ck : field.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, folded1, ck1) => pcs.on_coset_loop.body poly1 c size iter1
      folded1 ck1)
    (iter, folded, ck)

/-- [glaze_proof::pcs::on_coset]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.on_coset
  (poly1 : Slice field.Fp) (c : field.Fp) (zeta : field.Fp) (size : Std.Usize)
  :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  := do
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO size
  let folded ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let i := Slice.len poly1
  let folded1 ←
    pcs.on_coset_loop { start := 0#usize, «end» := i } poly1 c size folded
      field.Fp.ONE
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes)) folded1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← poly.ntt s zeta
  let v2 := deref_mut_back1 s1
  ok (deref_mut_back v2)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.set_test_loop0_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (i : Std.Usize) (g : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (r : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some t =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        r t
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) v i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 t
    let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul g f1
    let f3 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let r1 := index_mut_back f3
    ok (cont (iter1, r1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.set_test_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (r : alloc.vec.Vec field.Fp)
  (i : Std.Usize) (g : field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, r1) => pcs.Batch.set_test_loop0_loop0_loop0.body v i g iter1
      r1)
    (iter, r)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.set_test_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (gamma : Slice (alloc.vec.Vec field.Fp)) (len : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some i =>
    let v1 ← Slice.index_usize gamma k
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 i
    let r1 ←
      pcs.Batch.set_test_loop0_loop0_loop0 { start := 0#usize, «end» := len } v
        r i g
    ok (cont (iter1, r1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.set_test_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (gamma : Slice (alloc.vec.Vec field.Fp)) (len : Std.Usize) (k : Std.Usize)
  (r : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, r1) => pcs.Batch.set_test_loop0_loop0.body v gamma len k iter1
      r1)
    (iter, r)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.set_test_loop0.body
  (self : pcs.Batch) (i : Std.Usize) (gamma : Slice (alloc.vec.Vec field.Fp))
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (test : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (pcs.Batch × (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, test))
  | some k =>
    let i1 ← i + k
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) self.polys i1
    let r ← alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v
    let r1 ←
      pcs.Batch.set_test_loop0_loop0 { start := 0#usize, «end» := i }
        self.polys gamma len k r
    let s := alloc.vec.Vec.deref r1
    let test1 ←
      alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone test s
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes) r1
    ok (cont (iter1, test1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.set_test_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pcs.Batch) (i : Std.Usize)
  (gamma : Slice (alloc.vec.Vec field.Fp)) (len : Std.Usize)
  (test : alloc.vec.Vec field.Fp) :
  Result (pcs.Batch × (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, test1) => pcs.Batch.set_test_loop0.body self i gamma len iter1
      test1)
    (iter, test)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Batch.set_test
  (self : pcs.Batch) (sh : pcs.Shape) (gamma : Slice (alloc.vec.Vec field.Fp))
  :
  Result pcs.Batch
  := do
  let len ← sh.nc + sh.queries
  let i ← sh.eta * len
  let test := alloc.vec.Vec.with_capacity field.Fp i
  let (self1, test1) ←
    pcs.Batch.set_test_loop0 { start := 0#usize, «end» := sh.eta } self 
      sh.nr gamma len test
  ok { self1 with test := test1 }

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::evals]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.evals_loop.body
  (self : pcs.Batch) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (points : Slice field.Fp) (layer : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fp)
  (vbar : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp) × (alloc.vec.Vec field.Fp)) ((alloc.vec.Vec field.Fp) ×
    (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, vbar))
  | some i4 =>
    let f ← Slice.index_usize points i4
    let pw ← pcs.powers f 0#usize layer
    let s := alloc.vec.Vec.deref self.matrix
    let s1 := alloc.vec.Vec.deref pw
    let v1 ← pcs.add_weighed v s i1 i2 s1
    let s2 := alloc.vec.Vec.deref self.extra
    let i5 ← i * i3
    let s3 := alloc.vec.Vec.deref pw
    let vbar1 ← pcs.add_weighed vbar s2 i5 i3 s3
    ok (cont (iter1, v1, vbar1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::evals]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.evals_loop
  (iter : core.ops.range.Range Std.Usize) (self : pcs.Batch) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (points : Slice field.Fp)
  (layer : Std.Usize) (v : alloc.vec.Vec field.Fp)
  (vbar : alloc.vec.Vec field.Fp) :
  Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, v1, vbar1) => pcs.Batch.evals_loop.body self i i1 i2 i3 points
      layer iter1 v1 vbar1)
    (iter, v, vbar)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::evals]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Batch.evals
  (self : pcs.Batch) (sh : pcs.Shape) (points : Slice field.Fp) :
  Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fp))
  := do
  let layer ← sh.mu + sh.lp
  let i := Slice.len points
  let i1 ← i * sh.nu
  let v := alloc.vec.Vec.with_capacity field.Fp i1
  let i2 := Slice.len points
  let i3 ← i2 * sh.beta
  let i4 ← i3 * sh.queries
  let vbar := alloc.vec.Vec.with_capacity field.Fp i4
  let i5 := Slice.len points
  pcs.Batch.evals_loop { start := 0#usize, «end» := i5 } self sh.beta 
    sh.nu sh.nc sh.queries points layer v vbar

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::values_at]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.values_at_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (x : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) v i
    let s := alloc.vec.Vec.deref v1
    let f ← poly.eval s x
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::values_at]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.values_at_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (x : field.Fp)
  (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => pcs.Batch.values_at_loop.body v x iter1 out1)
    (iter, out)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::values_at]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Batch.values_at
  (self : pcs.Batch) (sh : pcs.Shape) (p : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let width ← sh.nr + sh.eta
  let b ← alloc.vec.Vec.is_empty Global self.table
  if b
  then
    let x ← pcs.Shape.point sh p
    let i := alloc.vec.Vec.len self.polys
    let out := alloc.vec.Vec.with_capacity field.Fp i
    let i1 := alloc.vec.Vec.len self.polys
    pcs.Batch.values_at_loop { start := 0#usize, «end» := i1 } self.polys x out
  else
    let i ← p * width
    let i1 ← p + 1#usize
    let i2 ← i1 * width
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice field.Fp)
        self.table { start := i, «end» := i2 }
    alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.subtree_loop0_loop0.body
  (k : Std.Usize) (folded : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))) (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) folded
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)))
        values
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec field.Fp)) v1 i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v2 k
    let v3 := index_mut_back1 f
    let v4 := index_mut_back v3
    let values1 := deref_mut_back v4
    ok (cont (iter1, values1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.subtree_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (k : Std.Usize) (folded : zeroize.Zeroizing (alloc.vec.Vec field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, values1) => pcs.Batch.subtree_loop0_loop0.body k folded iter1
      values1)
    (iter, values)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.subtree_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (size : Std.Usize)
  (c : field.Fp) (zeta : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))) (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) v k
    let s := alloc.vec.Vec.deref v1
    let folded ← pcs.on_coset s c zeta size
    let values1 ←
      pcs.Batch.subtree_loop0_loop0 { start := 0#usize, «end» := size } values
        k folded
    ok (cont (iter1, values1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.subtree_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (size : Std.Usize)
  (c : field.Fp) (zeta : field.Fp)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, values1) => pcs.Batch.subtree_loop0.body v size c zeta iter1
      values1)
    (iter, values)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.subtree_loop1.body
  (v : alloc.vec.Vec Std.U8) (j : Std.Usize) (h : pcs.Hashers)
  (size : Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (pcs.Hashers × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, leaves))
  | some i =>
    let i1 ← j * size
    let q ← i1 + i
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)))
        values
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) v1 i
    let s := alloc.vec.Vec.deref v2
    let i2 ← q * h.salt
    let i3 ← q + 1#usize
    let i4 ← i3 * h.salt
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i2, «end» := i4 }
    let a ← pcs.leaf h q s s1
    let leaves1 ← alloc.vec.Vec.push leaves a
    ok (cont (iter1, leaves1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.subtree_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (j : Std.Usize) (h : pcs.Hashers) (size : Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (pcs.Hashers × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, leaves1) => pcs.Batch.subtree_loop1.body v j h size values
      iter1 leaves1)
    (iter, leaves)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Batch.subtree
  (self : pcs.Batch) (sh : pcs.Shape) (j : Std.Usize) (h : pcs.Hashers) :
  Result hash.Tree
  := do
  let size ← 1#usize <<< pcs.CAP
  let i ← j * size
  let c ← pcs.Shape.point sh i
  let zeta ← field.Fp.root_of_unity size
  let i1 := alloc.vec.Vec.len self.polys
  let v ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO i1
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v size
  let values ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes))) v1
  let i2 := alloc.vec.Vec.len self.polys
  let values1 ←
    pcs.Batch.subtree_loop0 { start := 0#usize, «end» := i2 } self.polys size c
      zeta values
  let leaves := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) size
  let (h1, leaves1) ←
    pcs.Batch.subtree_loop1 { start := 0#usize, «end» := size } self.salts j h
      size values1 leaves
  hash.Tree.build leaves1 h1.node

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.under_cap_loop0.body
  (self : pcs.Batch) (sh : pcs.Shape) (positions : Slice Std.Usize)
  (h : pcs.Hashers) (iter : core.ops.range.Range Std.Usize)
  (heads : alloc.vec.Vec Std.Usize) (subs : alloc.vec.Vec hash.Tree) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec hash.Tree)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec hash.Tree)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (heads, subs))
  | some n =>
    let i ← Slice.index_usize positions n
    let j ← i >>> pcs.CAP
    let s := alloc.vec.Vec.deref heads
    let i1 ← pcs.place_of s j
    let i2 := alloc.vec.Vec.len heads
    if i1 = i2
    then
      let heads1 ← alloc.vec.Vec.push heads j
      let t ← pcs.Batch.subtree self sh j h
      let subs1 ← alloc.vec.Vec.push subs t
      ok (cont (iter1, heads1, subs1))
    else ok (cont (iter1, heads, subs))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.under_cap_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pcs.Batch) (sh : pcs.Shape)
  (positions : Slice Std.Usize) (h : pcs.Hashers)
  (heads : alloc.vec.Vec Std.Usize) (subs : alloc.vec.Vec hash.Tree) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec hash.Tree))
  := do
  loop
    (fun (iter1, heads1, subs1) => pcs.Batch.under_cap_loop0.body self sh
      positions h iter1 heads1 subs1)
    (iter, heads, subs)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.under_cap_loop1.body
  (heads : alloc.vec.Vec Std.Usize) (subs : alloc.vec.Vec hash.Tree)
  (height : Std.Usize) (upper : hash.Tree)
  (wanted : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let (level, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) wanted n
    if level < height
    then
      let i1 ← height - level
      let j ← i >>> i1
      let s := alloc.vec.Vec.deref heads
      let i2 ← pcs.place_of s j
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice hash.Tree)
          subs i2
      let s1 ← hash.Tree.level t level
      let i3 ← height - level
      let i4 ← j <<< i3
      let i5 ← i - i4
      let a ← Slice.index_usize s1 i5
      let out1 ← alloc.vec.Vec.push out a
      ok (cont (iter1, out1))
    else
      let i1 ← level - height
      let s ← hash.Tree.level upper i1
      let a ← Slice.index_usize s i
      let out1 ← alloc.vec.Vec.push out a
      ok (cont (iter1, out1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.under_cap_loop1
  (iter : core.ops.range.Range Std.Usize) (heads : alloc.vec.Vec Std.Usize)
  (subs : alloc.vec.Vec hash.Tree) (height : Std.Usize) (upper : hash.Tree)
  (wanted : alloc.vec.Vec (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => pcs.Batch.under_cap_loop1.body heads subs height
      upper wanted iter1 out1)
    (iter, out)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Batch.under_cap
  (self : pcs.Batch) (sh : pcs.Shape) (cap : Slice (Array Std.U8 64#usize))
  (positions : Slice Std.Usize) (h : pcs.Hashers) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let height ← lift (UScalar.cast .Usize pcs.CAP)
  let i := Slice.len positions
  let (heads, subs) ←
    pcs.Batch.under_cap_loop0 { start := 0#usize, «end» := i } self sh
      positions h (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new hash.Tree)
  let v ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
      core.clone.CloneU8) cap
  let upper ← hash.Tree.build v h.node
  let wanted ← hash.wanted positions sh.log_n
  let i1 := alloc.vec.Vec.len wanted
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i1
  let i2 := alloc.vec.Vec.len wanted
  pcs.Batch.under_cap_loop1 { start := 0#usize, «end» := i2 } heads subs height
    upper wanted out

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.open_loop0_loop0_loop0.body
  (layer : Std.Usize) (v : alloc.vec.Vec field.Fp) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cols : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cols)
  | some r =>
    let i ← k * layer
    let i1 ← i + r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i1
    let cols1 ← alloc.vec.Vec.push cols f
    ok (cont (iter1, cols1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.open_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (layer : Std.Usize)
  (cols : alloc.vec.Vec field.Fp) (v : alloc.vec.Vec field.Fp) (k : Std.Usize)
  :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, cols1) => pcs.Batch.open_loop0_loop0_loop0.body layer v k
      iter1 cols1)
    (iter, cols)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.open_loop0_loop0.body
  (i : Std.Usize) (layer : Std.Usize) (v : alloc.vec.Vec field.Fp)
  (iter : core.ops.range.Range Std.Usize) (cols : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cols)
  | some k =>
    let cols1 ←
      pcs.Batch.open_loop0_loop0_loop0 { start := 0#usize, «end» := i } layer
        cols v k
    ok (cont (iter1, cols1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.open_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (layer : Std.Usize)
  (cols : alloc.vec.Vec field.Fp) (v : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, cols1) => pcs.Batch.open_loop0_loop0.body i layer v iter1
      cols1)
    (iter, cols)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Batch.open_loop0.body
  (self : pcs.Batch) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (positions : Slice Std.Usize) (i10 : Std.Usize)
  (layer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec field.Fp) (salts : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp) × (alloc.vec.Vec Std.U8)) (pcs.Batch × (alloc.vec.Vec field.Fp) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, cols, salts))
  | some n =>
    let p ← Slice.index_usize positions n
    let v3 ←
      pcs.Batch.values_at self
        {
          lp := i,
          mu := i1,
          beta := i2,
          degs := v,
          cols := v1,
          first := v2,
          nu := i3,
          nc := i4,
          nr := i5,
          queries := i6,
          eta := i7,
          log_n := i8,
          lvcs := i9
        } p
    let cols1 ←
      pcs.Batch.open_loop0_loop0 { start := 0#usize, «end» := i2 } i1 layer
        cols v3
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
    let i11 ← p * i10
    let i12 ← p + 1#usize
    let i13 ← i12 * i10
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.salts { start := i11, «end» := i13 }
    let salts1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 salts s
    ok (cont (iter1, cols1, salts1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Batch.open_loop0
  (iter : core.ops.range.Range Std.Usize) (self : pcs.Batch) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (i8 : Std.U32) (i9 : poly.Interp)
  (positions : Slice Std.Usize) (i10 : Std.Usize) (layer : Std.Usize)
  (cols : alloc.vec.Vec field.Fp) (salts : alloc.vec.Vec Std.U8) :
  Result (pcs.Batch × (alloc.vec.Vec field.Fp) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, cols1, salts1) => pcs.Batch.open_loop0.body self i i1 i2 v v1
      v2 i3 i4 i5 i6 i7 i8 i9 positions i10 layer iter1 cols1 salts1)
    (iter, cols, salts)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Batch.open
  (self : pcs.Batch) (sh : pcs.Shape) (positions : Slice Std.Usize)
  (h : pcs.Hashers) :
  Result ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (Array Std.U8 64#usize)))
  := do
  let layer ← sh.mu + sh.lp
  let i := Slice.len positions
  let i1 ← i * sh.beta
  let i2 ← i1 * sh.mu
  let cols := alloc.vec.Vec.with_capacity field.Fp i2
  let i3 := Slice.len positions
  let i4 ← i3 * h.salt
  let salts := alloc.vec.Vec.with_capacity Std.U8 i4
  let i5 := Slice.len positions
  let (self1, cols1, salts1) ←
    pcs.Batch.open_loop0 { start := 0#usize, «end» := i5 } self sh.lp 
      sh.mu sh.beta sh.degs sh.cols sh.first sh.nu sh.nc sh.nr sh.queries
      sh.eta sh.log_n sh.lvcs positions h.salt layer cols salts
  match self1.tree with
  | pcs.Nodes.Whole t =>
    let nodes ← hash.Tree.open t positions
    ok (cols1, salts1, nodes)
  | pcs.Nodes.Cap cap =>
    let s := alloc.vec.Vec.deref cap
    let nodes ← pcs.Batch.under_cap self1 sh s positions h
    ok (cols1, salts1, nodes)

end glaze_proof
