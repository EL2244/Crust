-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
import Rust.GlazeJoined.Funs.GlazeProofSrcHash
import Rust.GlazeJoined.Funs.GlazeProofSrcPoly
import Rust.GlazeJoined.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_proof::pcs::coefficient]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.coefficient
  (a : Slice glaze_proof.field.Fp) (i : Std.Usize) :
  Result glaze_proof.field.Fp
  := do
  let i1 := Slice.len a
  if i < i1
  then Slice.index_usize a i
  else ok glaze_proof.field.Fp.ZERO

/-- [glaze_proof::pcs::poly_matrix]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0_loop0_loop0.body
  (sh : glaze_proof.pcs.Shape) (nuj : Std.Usize) (delta : Std.Usize)
  (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))) (mldsa.keccak.Stream
    × (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, m))
  | some i =>
    let (x, coins1) ← glaze_proof.hash.sample_fp coins
    let i1 ← sh.mu + i
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_proof.field.Fp)) m i1
    let i2 ← c - 1#usize
    let (f, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i2
    let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f x
    let i3 ← c + 1#usize
    if i3 < nuj
    then
      let v1 := index_mut_back1 f1
      let m1 := index_mut_back v1
      let (v2, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec glaze_proof.field.Fp)) m1 i
      let (f2, index_mut_back3) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) v2 c
      let f3 ←
        glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f2 x
      let v3 := index_mut_back3 f3
      let m2 := index_mut_back2 v3
      ok (cont (iter1, coins1, m2))
    else
      let v1 := index_mut_back1 f1
      let m1 := index_mut_back v1
      let i4 ← delta + i
      let (v2, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec glaze_proof.field.Fp)) m1 i4
      let (f2, index_mut_back3) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.field.Fp) v2 c
      let f3 ←
        glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f2 x
      let v3 := index_mut_back3 f3
      let m2 := index_mut_back2 v3
      ok (cont (iter1, coins1, m2))

/-- [glaze_proof::pcs::poly_matrix]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0_loop0_loop0
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (nuj : Std.Usize) (delta : Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) (c : Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, coins1, m1) =>
      glaze_proof.pcs.poly_matrix_loop0_loop0_loop0.body sh nuj delta c iter1
      coins1 m1)
    (iter, coins, m)

/-- [glaze_proof::pcs::poly_matrix]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0_loop0.body
  (sh : glaze_proof.pcs.Shape) (nuj : Std.Usize) (delta : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))) ((alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp)) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, coins))
  | some c =>
    let (coins1, m1) ←
      glaze_proof.pcs.poly_matrix_loop0_loop0_loop0 sh
        { start := 0#usize, «end» := sh.lp } coins nuj delta m c
    ok (cont (iter1, coins1, m1))

/-- [glaze_proof::pcs::poly_matrix]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0_loop0
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (nuj : Std.Usize) (delta : Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, m1) => glaze_proof.pcs.poly_matrix_loop0_loop0.body sh
      nuj delta iter1 coins1 m1)
    (iter, coins, m)

/-- [glaze_proof::pcs::poly_matrix]: loop body 3:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0_loop1.body
  (sh : glaze_proof.pcs.Shape) (a : Slice glaze_proof.field.Fp) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some r =>
    let i ← c * sh.mu
    let i1 ← i + r
    let f ← glaze_proof.pcs.coefficient a i1
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_proof.field.Fp)) m r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v c
    let v1 := index_mut_back1 f
    let m1 := index_mut_back v1
    ok (cont (iter1, m1))

/-- [glaze_proof::pcs::poly_matrix]: loop 3:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0_loop1
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (a : Slice glaze_proof.field.Fp)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, m1) => glaze_proof.pcs.poly_matrix_loop0_loop1.body sh a c
      iter1 m1)
    (iter, m)

/-- [glaze_proof::pcs::poly_matrix]: loop body 4:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0_loop2.body
  (sh : glaze_proof.pcs.Shape) (a : Slice glaze_proof.field.Fp)
  (delta : Std.Usize) (c : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some r =>
    let i ← c * sh.mu
    let i1 ← i + r
    let i2 ← i1 - delta
    let f ← glaze_proof.pcs.coefficient a i2
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_proof.field.Fp)) m r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v c
    let v1 := index_mut_back1 f
    let m1 := index_mut_back v1
    ok (cont (iter1, m1))

/-- [glaze_proof::pcs::poly_matrix]: loop 4:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0_loop2
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (a : Slice glaze_proof.field.Fp) (delta : Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, m1) => glaze_proof.pcs.poly_matrix_loop0_loop2.body sh a delta
      c iter1 m1)
    (iter, m)

/-- [glaze_proof::pcs::poly_matrix]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0.body
  (sh : glaze_proof.pcs.Shape) (a : Slice glaze_proof.field.Fp)
  (coins : mldsa.keccak.Stream) (nuj : Std.Usize) (delta : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))) ((alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let (m1, coins1) ←
      glaze_proof.pcs.poly_matrix_loop0_loop0 sh
        { start := 1#usize, «end» := nuj } coins nuj delta m
    ok (done (m1, coins1))
  | some c =>
    let i ← c + 1#usize
    if i < nuj
    then
      let m1 ←
        glaze_proof.pcs.poly_matrix_loop0_loop1 sh
          { start := 0#usize, «end» := sh.mu } a m c
      ok (cont (iter1, m1))
    else
      let i1 ← sh.mu + sh.lp
      let m1 ←
        glaze_proof.pcs.poly_matrix_loop0_loop2 sh
          { start := delta, «end» := i1 } a delta m c
      ok (cont (iter1, m1))

/-- [glaze_proof::pcs::poly_matrix]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix_loop0
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (a : Slice glaze_proof.field.Fp) (coins : mldsa.keccak.Stream)
  (nuj : Std.Usize) (delta : Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, m1) => glaze_proof.pcs.poly_matrix_loop0.body sh a coins nuj
      delta iter1 m1)
    (iter, m)

/-- [glaze_proof::pcs::poly_matrix]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.poly_matrix
  (sh : glaze_proof.pcs.Shape) (j : Std.Usize) (a : Slice glaze_proof.field.Fp)
  (coins : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  let nuj ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      sh.cols j
  let delta ← glaze_proof.pcs.Shape.shift sh j
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO nuj
  let i ← sh.mu + sh.lp
  let m ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      glaze_proof.field.Fp.Insts.CoreCloneClone) v i
  glaze_proof.pcs.poly_matrix_loop0 sh { start := 0#usize, «end» := nuj } a
    coins nuj delta m

/-- [glaze_proof::pcs::stacked]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.stacked_loop0_loop0_loop0.body
  (layer : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)))
  (c : Std.Usize) (k : Std.Usize) (col : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done matrix)
  | some r =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) m
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 c
    let i ← k * layer
    let i1 ← i + r
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_proof.field.Fp)) matrix i1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v2 col
    let v3 := index_mut_back1 f
    let matrix1 := index_mut_back v3
    ok (cont (iter1, matrix1))

/-- [glaze_proof::pcs::stacked]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.stacked_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (layer : Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)))
  (c : Std.Usize) (k : Std.Usize) (col : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, matrix1) => glaze_proof.pcs.stacked_loop0_loop0_loop0.body
      layer m c k col iter1 matrix1)
    (iter, matrix)

/-- [glaze_proof::pcs::stacked]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.stacked_loop0_loop0.body
  (sh : glaze_proof.pcs.Shape) (v : alloc.vec.Vec Std.Usize)
  (layer : Std.Usize) (j : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)))
  (iter : core.ops.range.Range Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))) (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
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
      glaze_proof.pcs.stacked_loop0_loop0_loop0
        { start := 0#usize, «end» := layer } layer matrix m c k col
    ok (cont (iter1, matrix1))

/-- [glaze_proof::pcs::stacked]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.stacked_loop0_loop0
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (layer : Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) (j : Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)))
  :
  Result (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, matrix1) => glaze_proof.pcs.stacked_loop0_loop0.body sh v
      layer j m iter1 matrix1)
    (iter, matrix)

/-- [glaze_proof::pcs::stacked]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.stacked_loop0.body
  (sh : glaze_proof.pcs.Shape) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (nc : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.U32)
  (i8 : glaze_proof.poly.Interp)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (layer : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (matrix : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))) ((alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp)) × mldsa.keccak.Stream))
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
      glaze_proof.pcs.poly_matrix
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
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) v5
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        j
    let matrix1 ←
      glaze_proof.pcs.stacked_loop0_loop0 sh { start := 0#usize, «end» := i12 }
        v2 layer matrix j m
    ok (cont (iter1, coins1, matrix1))

/-- [glaze_proof::pcs::stacked]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.stacked_loop0
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (nc : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.U32)
  (i8 : glaze_proof.poly.Interp)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (coins : mldsa.keccak.Stream) (layer : Std.Usize)
  (matrix : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, matrix1) => glaze_proof.pcs.stacked_loop0.body sh i i1
      i2 v v1 v2 i3 nc i4 i5 i6 i7 i8 polys layer iter1 coins1 matrix1)
    (iter, coins, matrix)

/-- [glaze_proof::pcs::stacked]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.stacked
  (sh : glaze_proof.pcs.Shape)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (coins : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) ×
    mldsa.keccak.Stream)
  := do
  let layer ← sh.mu + sh.lp
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO sh.nc
  let matrix ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      glaze_proof.field.Fp.Insts.CoreCloneClone) v sh.nr
  let i := Slice.len polys
  glaze_proof.pcs.stacked_loop0 sh { start := 0#usize, «end» := i } sh.lp 
    sh.mu sh.beta sh.degs sh.cols sh.first sh.nu sh.nc sh.nr sh.queries 
    sh.eta sh.log_n sh.lvcs polys coins layer matrix

/-- [glaze_proof::pcs::drawn]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.drawn_loop0_loop0.body
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream)
  (rows1 : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))) (mldsa.keccak.Stream
    × (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, rows1))
  | some _ =>
    let i ← sh.nc + sh.queries
    let (v, coins1) ← glaze_proof.hash.sample_fps coins i
    let rows2 ← alloc.vec.Vec.push rows1 v
    ok (cont (iter1, coins1, rows2))

/-- [glaze_proof::pcs::drawn]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.drawn_loop0_loop0
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream)
  (rows1 : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, coins1, rows2) => glaze_proof.pcs.drawn_loop0_loop0.body sh
      iter1 coins1 rows2)
    (iter, coins, rows1)

/-- [glaze_proof::pcs::drawn]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.drawn_loop0.body
  (sh : glaze_proof.pcs.Shape) (i : Std.Usize) (i1 : Std.U32)
  (i2 : glaze_proof.poly.Interp) (h : glaze_proof.pcs.Hashers)
  (matrix : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (extra : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (rows1 : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp))) ((alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)) × (alloc.vec.Vec Std.U8) × (Array Std.U8 64#usize) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let (coins1, rows2) ←
      glaze_proof.pcs.drawn_loop0_loop0 sh { start := 0#usize, «end» := i }
        coins rows1
    let i3 ← 1#usize <<< i1
    let i4 ← i3 * h.salt
    let salts ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut salts)
    let (coins2, s1) ← mldsa.keccak.Stream.squeeze coins1 s
    let salts1 := deref_mut_back s1
    let a := Array.repeat 64#usize 0#u8
    ok (done (extra, rows2, salts1, a, coins2))
  | some i3 =>
    let (e, coins1) ← glaze_proof.hash.sample_fps coins sh.queries
    let i4 ← sh.nc + sh.queries
    let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i4
    let values ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) values
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) matrix i3
    let s := alloc.vec.Vec.deref v2
    let v3 ←
      alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
        v1 s
    let values1 := deref_mut_back v3
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) values1
    let s1 := alloc.vec.Vec.deref e
    let v5 ←
      alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
        v4 s1
    let values2 := deref_mut_back1 v5
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) values2
    let s2 := alloc.vec.Vec.deref v6
    let v7 ← glaze_proof.poly.Interp.coeffs i2 s2
    let rows2 ← alloc.vec.Vec.push rows1 v7
    let extra1 ← alloc.vec.Vec.push extra e
    ok (cont (iter1, coins1, extra1, rows2))

/-- [glaze_proof::pcs::drawn]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.drawn_loop0
  (sh : glaze_proof.pcs.Shape) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.U32) (i2 : glaze_proof.poly.Interp)
  (coins : mldsa.keccak.Stream) (h : glaze_proof.pcs.Hashers)
  (matrix : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (extra : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (rows1 : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec glaze_proof.field.Fp)) × (alloc.vec.Vec Std.U8) × (Array
    Std.U8 64#usize) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, coins1, extra1, rows2) => glaze_proof.pcs.drawn_loop0.body sh
      i i1 i2 h matrix iter1 coins1 extra1 rows2)
    (iter, coins, extra, rows1)

/-- [glaze_proof::pcs::drawn]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.drawn
  (sh : glaze_proof.pcs.Shape)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (coins : mldsa.keccak.Stream) (h : glaze_proof.pcs.Hashers) :
  Result (glaze_proof.pcs.Batch × mldsa.keccak.Stream)
  := do
  let i := Slice.len polys
  let i1 := alloc.vec.Vec.len sh.degs
  massert (i = i1)
  let (matrix, coins1) ← glaze_proof.pcs.stacked sh polys coins
  let extra :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_proof.field.Fp) sh.nr
  let i2 ← sh.nr + sh.eta
  let rows1 :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec glaze_proof.field.Fp) i2
  let (v, v1, v2, a, coins2) ←
    glaze_proof.pcs.drawn_loop0 sh { start := 0#usize, «end» := sh.nr } 
      sh.eta sh.log_n sh.lvcs coins1 h matrix extra rows1
  ok
    ({
       matrix,
       extra := v,
       polys := v1,
       table := (alloc.vec.Vec.new glaze_proof.field.Fp),
       salts := v2,
       tree :=
         (glaze_proof.pcs.Nodes.Cap
           (alloc.vec.Vec.new
           (Array
           Std.U8
           64#usize))),
       root := a,
       test := (alloc.vec.Vec.new glaze_proof.field.Fp)
     }, coins2)

/-- [glaze_proof::pcs::commit_from_cap]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.commit_from_cap
  (sh : glaze_proof.pcs.Shape)
  (polys : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (coins : mldsa.keccak.Stream) (h : glaze_proof.pcs.Hashers)
  (cap : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((Option glaze_proof.pcs.Batch) × mldsa.keccak.Stream)
  := do
  let i := alloc.vec.Vec.len cap
  let i1 ← lift (core.num.U32.saturating_sub sh.log_n glaze_proof.pcs.CAP)
  let i2 ← 1#usize <<< i1
  if i != i2
  then ok (none, coins)
  else
    if sh.log_n < glaze_proof.pcs.CAP
    then ok (none, coins)
    else
      let (batch, coins1) ← glaze_proof.pcs.drawn sh polys coins h
      let v ←
        alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize
          core.clone.CloneU8) cap
      let t ← glaze_proof.hash.Tree.build v h.node
      let a ← glaze_proof.hash.Tree.root t
      ok (some
        { batch with tree := (glaze_proof.pcs.Nodes.Cap cap), root := a },
        coins1)

/-- [glaze_proof::pcs::weighed]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.weighed_loop.body
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (first : Std.Usize)
  (column : Std.Usize) (weights : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (acc : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze_proof.field.Fp)
    glaze_proof.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some r =>
    let f ← Slice.index_usize weights r
    let i ← first + r
    let v ← Slice.index_usize rows1 i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v column
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let acc1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign acc f2
    ok (cont (iter1, acc1))

/-- [glaze_proof::pcs::weighed]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.weighed_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (first : Std.Usize)
  (column : Std.Usize) (weights : Slice glaze_proof.field.Fp)
  (acc : glaze_proof.field.Fp) :
  Result glaze_proof.field.Fp
  := do
  loop
    (fun (iter1, acc1) => glaze_proof.pcs.weighed_loop.body rows1 first column
      weights iter1 acc1)
    (iter, acc)

/-- [glaze_proof::pcs::weighed]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.weighed
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (first : Std.Usize)
  (column : Std.Usize) (weights : Slice glaze_proof.field.Fp) :
  Result glaze_proof.field.Fp
  := do
  let i := Slice.len weights
  glaze_proof.pcs.weighed_loop { start := 0#usize, «end» := i } rows1 first
    column weights glaze_proof.field.Fp.ZERO

/-- [glaze_proof::pcs::add_weighed]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.add_weighed_loop.body
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (width : Std.Usize)
  (weights : Slice glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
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
    let f ← glaze_proof.pcs.weighed rows1 i2 i3 weights
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [glaze_proof::pcs::add_weighed]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.add_weighed_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_proof.field.Fp)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (width : Std.Usize)
  (weights : Slice glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, out1) => glaze_proof.pcs.add_weighed_loop.body rows1 width
      weights iter1 out1)
    (iter, out)

/-- [glaze_proof::pcs::add_weighed]:
    Source: 'glaze/proof/src/pcs.rs' -/
@[reducible]
def _root_.glaze_joined.glaze_proof.pcs.add_weighed
  (out : alloc.vec.Vec glaze_proof.field.Fp)
  (rows1 : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (count : Std.Usize)
  (width : Std.Usize) (weights : Slice glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  glaze_proof.pcs.add_weighed_loop { start := 0#usize, «end» := count } out
    rows1 width weights

/-- [glaze_proof::pcs::place_of]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.place_of_loop.body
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
def _root_.glaze_joined.glaze_proof.pcs.place_of_loop
  (list : Slice Std.Usize) (j : Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun at1 => glaze_proof.pcs.place_of_loop.body list j at1)
    «at»

/-- [glaze_proof::pcs::place_of]:
    Source: 'glaze/proof/src/pcs.rs' -/
@[reducible]
def _root_.glaze_joined.glaze_proof.pcs.place_of
  (list : Slice Std.Usize) (j : Std.Usize) : Result Std.Usize := do
  glaze_proof.pcs.place_of_loop list j 0#usize

/-- [glaze_proof::pcs::on_coset]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.on_coset_loop.body
  (poly : Slice glaze_proof.field.Fp) (c : glaze_proof.field.Fp)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (folded : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (ck : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec glaze_proof.field.Fp)) × glaze_proof.field.Fp)
    (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done folded)
  | some e =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) folded
    let i ← e % size
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i
    let f1 ← Slice.index_usize poly e
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 ck
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let ck1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign ck c
    let v1 := index_mut_back f3
    let folded1 := deref_mut_back v1
    ok (cont (iter1, folded1, ck1))

/-- [glaze_proof::pcs::on_coset]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.on_coset_loop
  (iter : core.ops.range.Range Std.Usize) (poly : Slice glaze_proof.field.Fp)
  (c : glaze_proof.field.Fp) (size : Std.Usize)
  (folded : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (ck : glaze_proof.field.Fp) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, folded1, ck1) => glaze_proof.pcs.on_coset_loop.body poly c
      size iter1 folded1 ck1)
    (iter, folded, ck)

/-- [glaze_proof::pcs::on_coset]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.on_coset
  (poly : Slice glaze_proof.field.Fp) (c : glaze_proof.field.Fp)
  (zeta : glaze_proof.field.Fp) (size : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO size
  let folded ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let i := Slice.len poly
  let folded1 ←
    glaze_proof.pcs.on_coset_loop { start := 0#usize, «end» := i } poly c size
      folded glaze_proof.field.Fp.ONE
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) folded1
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← glaze_proof.poly.ntt s zeta
  let v2 := deref_mut_back1 s1
  ok (deref_mut_back v2)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.set_test_loop0_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)) (i : Std.Usize)
  (g : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some t =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) r t
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 t
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul g f1
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign f f2
    let r1 := index_mut_back f3
    ok (cont (iter1, r1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.set_test_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (r : alloc.vec.Vec glaze_proof.field.Fp) (i : Std.Usize)
  (g : glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, r1) => glaze_proof.pcs.Batch.set_test_loop0_loop0_loop0.body v
      i g iter1 r1)
    (iter, r)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.set_test_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some i =>
    let v1 ← Slice.index_usize gamma k
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v1 i
    let r1 ←
      glaze_proof.pcs.Batch.set_test_loop0_loop0_loop0
        { start := 0#usize, «end» := len } v r i g
    ok (cont (iter1, r1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.set_test_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (k : Std.Usize) (r : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, r1) => glaze_proof.pcs.Batch.set_test_loop0_loop0.body v gamma
      len k iter1 r1)
    (iter, r)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.set_test_loop0.body
  (self : glaze_proof.pcs.Batch) (i : Std.Usize)
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (test : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (glaze_proof.pcs.Batch × (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, test))
  | some k =>
    let i1 ← i + k
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) self.polys i1
    let r ←
      alloc.vec.CloneVec.clone glaze_proof.field.Fp.Insts.CoreCloneClone v
    let r1 ←
      glaze_proof.pcs.Batch.set_test_loop0_loop0
        { start := 0#usize, «end» := i } self.polys gamma len k r
    let s := alloc.vec.Vec.deref r1
    let test1 ←
      alloc.vec.Vec.extend_from_slice glaze_proof.field.Fp.Insts.CoreCloneClone
        test s
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) r1
    ok (cont (iter1, test1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.set_test_loop0
  (iter : core.ops.range.Range Std.Usize) (self : glaze_proof.pcs.Batch)
  (i : Std.Usize) (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp))
  (len : Std.Usize) (test : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (glaze_proof.pcs.Batch × (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, test1) => glaze_proof.pcs.Batch.set_test_loop0.body self i
      gamma len iter1 test1)
    (iter, test)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::set_test]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.Batch.set_test
  (self : glaze_proof.pcs.Batch) (sh : glaze_proof.pcs.Shape)
  (gamma : Slice (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result glaze_proof.pcs.Batch
  := do
  let len ← sh.nc + sh.queries
  let i ← sh.eta * len
  let test := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i
  let (self1, test1) ←
    glaze_proof.pcs.Batch.set_test_loop0 { start := 0#usize, «end» := sh.eta }
      self sh.nr gamma len test
  ok { self1 with test := test1 }

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::evals]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.evals_loop.body
  (self : glaze_proof.pcs.Batch) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (points : Slice glaze_proof.field.Fp)
  (layer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (vbar : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × (alloc.vec.Vec glaze_proof.field.Fp))
    ((alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, vbar))
  | some i4 =>
    let f ← Slice.index_usize points i4
    let pw ← glaze_proof.pcs.powers f 0#usize layer
    let s := alloc.vec.Vec.deref self.matrix
    let s1 := alloc.vec.Vec.deref pw
    let v1 ← glaze_proof.pcs.add_weighed v s i1 i2 s1
    let s2 := alloc.vec.Vec.deref self.extra
    let i5 ← i * i3
    let s3 := alloc.vec.Vec.deref pw
    let vbar1 ← glaze_proof.pcs.add_weighed vbar s2 i5 i3 s3
    ok (cont (iter1, v1, vbar1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::evals]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.evals_loop
  (iter : core.ops.range.Range Std.Usize) (self : glaze_proof.pcs.Batch)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (points : Slice glaze_proof.field.Fp) (layer : Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (vbar : alloc.vec.Vec glaze_proof.field.Fp) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec
    glaze_proof.field.Fp))
  := do
  loop
    (fun (iter1, v1, vbar1) => glaze_proof.pcs.Batch.evals_loop.body self i i1
      i2 i3 points layer iter1 v1 vbar1)
    (iter, v, vbar)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::evals]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.Batch.evals
  (self : glaze_proof.pcs.Batch) (sh : glaze_proof.pcs.Shape)
  (points : Slice glaze_proof.field.Fp) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec
    glaze_proof.field.Fp))
  := do
  let layer ← sh.mu + sh.lp
  let i := Slice.len points
  let i1 ← i * sh.nu
  let v := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i1
  let i2 := Slice.len points
  let i3 ← i2 * sh.beta
  let i4 ← i3 * sh.queries
  let vbar := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i4
  let i5 := Slice.len points
  glaze_proof.pcs.Batch.evals_loop { start := 0#usize, «end» := i5 } self
    sh.beta sh.nu sh.nc sh.queries points layer v vbar

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::values_at]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.values_at_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (x : glaze_proof.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v i
    let s := alloc.vec.Vec.deref v1
    let f ← glaze_proof.poly.eval s x
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::values_at]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.values_at_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (x : glaze_proof.field.Fp) (out : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, out1) => glaze_proof.pcs.Batch.values_at_loop.body v x iter1
      out1)
    (iter, out)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::values_at]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.Batch.values_at
  (self : glaze_proof.pcs.Batch) (sh : glaze_proof.pcs.Shape) (p : Std.Usize) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  let width ← sh.nr + sh.eta
  let b ← alloc.vec.Vec.is_empty Global self.table
  if b
  then
    let x ← glaze_proof.pcs.Shape.point sh p
    let i := alloc.vec.Vec.len self.polys
    let out := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i
    let i1 := alloc.vec.Vec.len self.polys
    glaze_proof.pcs.Batch.values_at_loop { start := 0#usize, «end» := i1 }
      self.polys x out
  else
    let i ← p * width
    let i1 ← p + 1#usize
    let i2 ← i1 * width
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        glaze_proof.field.Fp) self.table { start := i, «end» := i2 }
    alloc.slice.Slice.to_vec glaze_proof.field.Fp.Insts.CoreCloneClone s

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.subtree_loop0_loop0.body
  (v : alloc.vec.Vec Std.U8) (j : Std.Usize) (h : glaze_proof.pcs.Hashers)
  (size : Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) (iter : core.ops.range.Range Std.Usize)
  (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (glaze_proof.pcs.Hashers × (alloc.vec.Vec (Array Std.U8
    64#usize))))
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
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) values
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v1 i
    let s := alloc.vec.Vec.deref v2
    let i2 ← q * h.salt
    let i3 ← q + 1#usize
    let i4 ← i3 * h.salt
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i2, «end» := i4 }
    let a ← glaze_proof.pcs.leaf h q s s1
    let leaves1 ← alloc.vec.Vec.push leaves a
    ok (cont (iter1, leaves1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.subtree_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (j : Std.Usize) (h : glaze_proof.pcs.Hashers) (size : Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) (leaves : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (glaze_proof.pcs.Hashers × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, leaves1) => glaze_proof.pcs.Batch.subtree_loop0_loop0.body v j
      h size values iter1 leaves1)
    (iter, leaves)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.subtree_loop0_loop1.body
  (k : Std.Usize)
  (folded : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)))) (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) folded
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) values
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec glaze_proof.field.Fp)) v1 i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v2 k
    let v3 := index_mut_back1 f
    let v4 := index_mut_back v3
    let values1 := deref_mut_back v4
    ok (cont (iter1, values1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.subtree_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) (k : Std.Usize)
  (folded : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp)))
  := do
  loop
    (fun (iter1, values1) => glaze_proof.pcs.Batch.subtree_loop0_loop1.body k
      folded iter1 values1)
    (iter, values)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.subtree_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (v1 : alloc.vec.Vec Std.U8) (j : Std.Usize) (h : glaze_proof.pcs.Hashers)
  (size : Std.Usize) (c : glaze_proof.field.Fp) (zeta : glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))))
    glaze_proof.hash.Tree)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let leaves := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) size
    let (h1, leaves1) ←
      glaze_proof.pcs.Batch.subtree_loop0_loop0
        { start := 0#usize, «end» := size } v1 j h size values leaves
    let t ← glaze_proof.hash.Tree.build leaves1 h1.node
    ok (done t)
  | some k =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        glaze_proof.field.Fp)) v k
    let s := alloc.vec.Vec.deref v2
    let folded ← glaze_proof.pcs.on_coset s c zeta size
    let values1 ←
      glaze_proof.pcs.Batch.subtree_loop0_loop1
        { start := 0#usize, «end» := size } values k folded
    ok (cont (iter1, values1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.subtree_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp))
  (v1 : alloc.vec.Vec Std.U8) (j : Std.Usize) (h : glaze_proof.pcs.Hashers)
  (size : Std.Usize) (c : glaze_proof.field.Fp) (zeta : glaze_proof.field.Fp)
  (values : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  glaze_proof.field.Fp))) :
  Result glaze_proof.hash.Tree
  := do
  loop
    (fun (iter1, values1) => glaze_proof.pcs.Batch.subtree_loop0.body v v1 j h
      size c zeta iter1 values1)
    (iter, values)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::subtree]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.Batch.subtree
  (self : glaze_proof.pcs.Batch) (sh : glaze_proof.pcs.Shape) (j : Std.Usize)
  (h : glaze_proof.pcs.Hashers) :
  Result glaze_proof.hash.Tree
  := do
  let size ← 1#usize <<< glaze_proof.pcs.CAP
  let i ← j * size
  let c ← glaze_proof.pcs.Shape.point sh i
  let zeta ← glaze_proof.field.Fp.root_of_unity size
  let i1 := alloc.vec.Vec.len self.polys
  let v ←
    alloc.vec.from_elem glaze_proof.field.Fp.Insts.CoreCloneClone
      glaze_proof.field.Fp.ZERO i1
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      glaze_proof.field.Fp.Insts.CoreCloneClone) v size
  let values ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes))) v1
  let i2 := alloc.vec.Vec.len self.polys
  glaze_proof.pcs.Batch.subtree_loop0 { start := 0#usize, «end» := i2 }
    self.polys self.salts j h size c zeta values

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.under_cap_loop0_loop0.body
  (heads : alloc.vec.Vec Std.Usize)
  (subs : alloc.vec.Vec glaze_proof.hash.Tree) (height : Std.Usize)
  (upper : glaze_proof.hash.Tree)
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
      let i2 ← glaze_proof.pcs.place_of s j
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_proof.hash.Tree) subs i2
      let s1 ← glaze_proof.hash.Tree.level t level
      let i3 ← height - level
      let i4 ← j <<< i3
      let i5 ← i - i4
      let a ← Slice.index_usize s1 i5
      let out1 ← alloc.vec.Vec.push out a
      ok (cont (iter1, out1))
    else
      let i1 ← level - height
      let s ← glaze_proof.hash.Tree.level upper i1
      let a ← Slice.index_usize s i
      let out1 ← alloc.vec.Vec.push out a
      ok (cont (iter1, out1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.under_cap_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (heads : alloc.vec.Vec Std.Usize)
  (subs : alloc.vec.Vec glaze_proof.hash.Tree) (height : Std.Usize)
  (upper : glaze_proof.hash.Tree)
  (wanted : alloc.vec.Vec (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => glaze_proof.pcs.Batch.under_cap_loop0_loop0.body
      heads subs height upper wanted iter1 out1)
    (iter, out)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.under_cap_loop0.body
  (self : glaze_proof.pcs.Batch) (sh : glaze_proof.pcs.Shape)
  (cap : Slice (Array Std.U8 64#usize)) (positions : Slice Std.Usize)
  (h : glaze_proof.pcs.Hashers) (height : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (heads : alloc.vec.Vec Std.Usize)
  (subs : alloc.vec.Vec glaze_proof.hash.Tree) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec glaze_proof.hash.Tree)) (alloc.vec.Vec (Array
    Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let v ←
      alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
        core.clone.CloneU8) cap
    let upper ← glaze_proof.hash.Tree.build v h.node
    let wanted ← glaze_proof.hash.wanted positions sh.log_n
    let i := alloc.vec.Vec.len wanted
    let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
    let i1 := alloc.vec.Vec.len wanted
    let out1 ←
      glaze_proof.pcs.Batch.under_cap_loop0_loop0
        { start := 0#usize, «end» := i1 } heads subs height upper wanted out
    ok (done out1)
  | some n =>
    let i ← Slice.index_usize positions n
    let j ← i >>> glaze_proof.pcs.CAP
    let s := alloc.vec.Vec.deref heads
    let i1 ← glaze_proof.pcs.place_of s j
    let i2 := alloc.vec.Vec.len heads
    if i1 = i2
    then
      let heads1 ← alloc.vec.Vec.push heads j
      let t ← glaze_proof.pcs.Batch.subtree self sh j h
      let subs1 ← alloc.vec.Vec.push subs t
      ok (cont (iter1, heads1, subs1))
    else ok (cont (iter1, heads, subs))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.under_cap_loop0
  (iter : core.ops.range.Range Std.Usize) (self : glaze_proof.pcs.Batch)
  (sh : glaze_proof.pcs.Shape) (cap : Slice (Array Std.U8 64#usize))
  (positions : Slice Std.Usize) (h : glaze_proof.pcs.Hashers)
  (heads : alloc.vec.Vec Std.Usize)
  (subs : alloc.vec.Vec glaze_proof.hash.Tree) (height : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, heads1, subs1) => glaze_proof.pcs.Batch.under_cap_loop0.body
      self sh cap positions h height iter1 heads1 subs1)
    (iter, heads, subs)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::under_cap]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.Batch.under_cap
  (self : glaze_proof.pcs.Batch) (sh : glaze_proof.pcs.Shape)
  (cap : Slice (Array Std.U8 64#usize)) (positions : Slice Std.Usize)
  (h : glaze_proof.pcs.Hashers) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let height ← lift (UScalar.cast .Usize glaze_proof.pcs.CAP)
  let i := Slice.len positions
  glaze_proof.pcs.Batch.under_cap_loop0 { start := 0#usize, «end» := i } self
    sh cap positions h (alloc.vec.Vec.new Std.Usize) (alloc.vec.Vec.new
    glaze_proof.hash.Tree) height

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop body 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.open_loop0_loop0_loop0.body
  (layer : Std.Usize) (v : alloc.vec.Vec glaze_proof.field.Fp) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cols)
  | some r =>
    let i ← k * layer
    let i1 ← i + r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) v i1
    let cols1 ← alloc.vec.Vec.push cols f
    ok (cont (iter1, cols1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop 2:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.open_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (layer : Std.Usize)
  (cols : alloc.vec.Vec glaze_proof.field.Fp)
  (v : alloc.vec.Vec glaze_proof.field.Fp) (k : Std.Usize) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, cols1) => glaze_proof.pcs.Batch.open_loop0_loop0_loop0.body
      layer v k iter1 cols1)
    (iter, cols)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.open_loop0_loop0.body
  (i : Std.Usize) (layer : Std.Usize) (v : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cols)
  | some k =>
    let cols1 ←
      glaze_proof.pcs.Batch.open_loop0_loop0_loop0
        { start := 0#usize, «end» := i } layer cols v k
    ok (cont (iter1, cols1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_joined.glaze_proof.pcs.Batch.open_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (layer : Std.Usize)
  (cols : alloc.vec.Vec glaze_proof.field.Fp)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, cols1) => glaze_proof.pcs.Batch.open_loop0_loop0.body i layer
      v iter1 cols1)
    (iter, cols)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.glaze_proof.pcs.Batch.open_loop0.body
  (self : glaze_proof.pcs.Batch) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : glaze_proof.poly.Interp) (positions : Slice Std.Usize)
  (i10 : Std.Usize) (layer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cols : alloc.vec.Vec glaze_proof.field.Fp) (salts : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp) × (alloc.vec.Vec Std.U8)) (glaze_proof.pcs.Batch ×
    (alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, cols, salts))
  | some n =>
    let p ← Slice.index_usize positions n
    let v3 ←
      glaze_proof.pcs.Batch.values_at self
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
      glaze_proof.pcs.Batch.open_loop0_loop0 { start := 0#usize, «end» := i2 }
        i1 layer cols v3
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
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
def _root_.glaze_joined.glaze_proof.pcs.Batch.open_loop0
  (iter : core.ops.range.Range Std.Usize) (self : glaze_proof.pcs.Batch)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : glaze_proof.poly.Interp) (positions : Slice Std.Usize)
  (i10 : Std.Usize) (layer : Std.Usize)
  (cols : alloc.vec.Vec glaze_proof.field.Fp) (salts : alloc.vec.Vec Std.U8) :
  Result (glaze_proof.pcs.Batch × (alloc.vec.Vec glaze_proof.field.Fp) ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, cols1, salts1) => glaze_proof.pcs.Batch.open_loop0.body self i
      i1 i2 v v1 v2 i3 i4 i5 i6 i7 i8 i9 positions i10 layer iter1 cols1
      salts1)
    (iter, cols, salts)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Batch}::open]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_joined.glaze_proof.pcs.Batch.open
  (self : glaze_proof.pcs.Batch) (sh : glaze_proof.pcs.Shape)
  (positions : Slice Std.Usize) (h : glaze_proof.pcs.Hashers) :
  Result ((alloc.vec.Vec glaze_proof.field.Fp) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let layer ← sh.mu + sh.lp
  let i := Slice.len positions
  let i1 ← i * sh.beta
  let i2 ← i1 * sh.mu
  let cols := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i2
  let i3 := Slice.len positions
  let i4 ← i3 * h.salt
  let salts := alloc.vec.Vec.with_capacity Std.U8 i4
  let i5 := Slice.len positions
  let (self1, cols1, salts1) ←
    glaze_proof.pcs.Batch.open_loop0 { start := 0#usize, «end» := i5 } self
      sh.lp sh.mu sh.beta sh.degs sh.cols sh.first sh.nu sh.nc sh.nr 
      sh.queries sh.eta sh.log_n sh.lvcs positions h.salt layer cols salts
  match self1.tree with
  | glaze_proof.pcs.Nodes.Whole t =>
    let nodes ← glaze_proof.hash.Tree.open t positions
    ok (cols1, salts1, nodes)
  | glaze_proof.pcs.Nodes.Cap cap =>
    let s := alloc.vec.Vec.deref cap
    let nodes ← glaze_proof.pcs.Batch.under_cap self1 sh s positions h
    ok (cols1, salts1, nodes)

end glaze_joined
