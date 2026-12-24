-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
import Rust.GlazeProof.Ext
import Rust.GlazeProof.Funs.CoreSrcSliceCmp
import Rust.GlazeProof.Funs.Field
import Rust.GlazeProof.Funs.Hash
import Rust.GlazeProof.Funs.Poly
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

variable [X : Ext]

/-- [glaze_proof::pcs::{glaze_proof::pcs::Shape}::new]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.Shape.new_loop.body
  (degs : Slice Std.Usize) (mu : Std.Usize) (lp : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (cols : alloc.vec.Vec Std.Usize)
  (first : alloc.vec.Vec Std.Usize) (nu : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize) ((alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cols, first, nu))
  | some j =>
    let d ← Slice.index_usize degs j
    let i ← d + 1#usize
    let i1 ← lift (core.num.Usize.saturating_sub i lp)
    let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i1 1#usize
    let c ← core.num.Usize.div_ceil i2 mu
    let iter2 ←
      if c > 1#usize
      then ok iter1
      else do
           let i3 ← d + 1#usize
           let i4 ← mu + lp
           massert (i3 = i4)
           ok iter1
    let first1 ← alloc.vec.Vec.push first nu
    let cols1 ← alloc.vec.Vec.push cols c
    let nu1 ← nu + c
    ok (cont (iter2, cols1, first1, nu1))

/-- [glaze_proof::pcs::{glaze_proof::pcs::Shape}::new]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.Shape.new_loop
  (iter : core.ops.range.Range Std.Usize) (degs : Slice Std.Usize)
  (mu : Std.Usize) (lp : Std.Usize) (cols : alloc.vec.Vec Std.Usize)
  (first : alloc.vec.Vec Std.Usize) (nu : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, cols1, first1, nu1) => pcs.Shape.new_loop.body degs mu lp
      iter1 cols1 first1 nu1)
    (iter, cols, first, nu)

/-- [glaze_proof::pcs::{glaze_proof::pcs::Shape}::new]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Shape.new
  (degs : Slice Std.Usize) (mu : Std.Usize) (beta : Std.Usize) (lp : Std.Usize)
  (queries : Std.Usize) (eta : Std.Usize) (log_n : Std.U32) :
  Result pcs.Shape
  := do
  massert (lp <= mu)
  massert (beta >= 1#usize)
  let i := Slice.len degs
  let cols := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len degs
  let first := alloc.vec.Vec.with_capacity Std.Usize i1
  let i2 := Slice.len degs
  let (cols1, first1, nu) ←
    pcs.Shape.new_loop { start := 0#usize, «end» := i2 } degs mu lp cols first
      0#usize
  let nc ← core.num.Usize.div_ceil nu beta
  let i3 ← mu + lp
  let nr ← beta * i3
  let i4 ← nc + queries
  let v ← poly.small_points 0#u64 i4
  let lvcs ← poly.Interp.new v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneUsize degs
  ok
    {
      lp,
      mu,
      beta,
      degs := v1,
      cols := cols1,
      first := first1,
      nu,
      nc,
      nr,
      queries,
      eta,
      log_n,
      lvcs
    }

/-- [glaze_proof::pcs::{glaze_proof::pcs::Shape}::shift]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Shape.shift (self : pcs.Shape) (j : Std.Usize) : Result Std.Usize := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.cols j
  let i1 ← self.mu * i
  let i2 ← i1 + self.lp
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.degs j
  let i4 ← i3 + 1#usize
  i2 - i4

/-- [glaze_proof::pcs::CAP]
    Source: 'glaze/proof/src/pcs.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.pcs.CAP : Std.U32 := 5#u32

/-- [glaze_proof::pcs::{glaze_proof::pcs::Shape}::exponent]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Shape.exponent
  (self : pcs.Shape) (p : Std.Usize) : Result Std.Usize := do
  let i ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 pcs.CAP self.log_n
  let size ← 1#usize <<< i
  let n ← 1#usize <<< self.log_n
  let i1 ← p % size
  let i2 ← n / size
  let i3 ← i1 * i2
  let i4 ← p / size
  i3 + i4

/-- [glaze_proof::pcs::domain_shift]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.domain_shift : Result field.Fp := do
  let f ← field.Fp.new field.GENERATOR
  field.Fp.pow f 1000003#u64

/-- [glaze_proof::pcs::{glaze_proof::pcs::Shape}::point]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Shape.point (self : pcs.Shape) (p : Std.Usize) : Result field.Fp := do
  let f ← pcs.domain_shift
  let i ← 1#usize <<< self.log_n
  let f1 ← field.Fp.root_of_unity i
  let i1 ← pcs.Shape.exponent self p
  let i2 ← lift (UScalar.cast .U64 i1)
  let f2 ← field.Fp.pow f1 i2
  field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2

/-- [glaze_proof::pcs::{glaze_proof::pcs::Shape}::test_len]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Shape.test_len (self : pcs.Shape) : Result Std.Usize := do
  let i ← self.nc + self.queries
  self.eta * i

/-- [glaze_proof::pcs::{glaze_proof::pcs::Shape}::column_len]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.Shape.column_len (self : pcs.Shape) : Result Std.Usize := do
  self.beta * self.mu

/-- [glaze_proof::pcs::leaf]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.leaf
  (h : pcs.Hashers) (p : Std.Usize) (values : Slice field.Fp)
  (salt : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← hash.Hasher.start h.leaf
  let i ← lift (UScalar.cast .U32 p)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.absorb x s
  let x2 ← hash.absorb_elements x1 values
  let x3 ← mldsa.keccak.Xof.absorb x2 salt
  hash.Hasher.end h.leaf x3

/-- [glaze_proof::pcs::test_challenge]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.test_challenge
  (sh : pcs.Shape) (s : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × mldsa.keccak.Stream)
  := do
  hash.sample_rows s sh.eta sh.nr

/-- [glaze_proof::pcs::identity]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.identity_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let row ← alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO n
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        row i
    let row1 := index_mut_back field.Fp.ONE
    let m1 ← alloc.vec.Vec.push m row1
    ok (cont (iter1, m1))

/-- [glaze_proof::pcs::identity]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.identity_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, m1) => pcs.identity_loop.body n iter1 m1)
    (iter, m)

/-- [glaze_proof::pcs::identity]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.identity
  (n : Std.Usize) : Result (alloc.vec.Vec (alloc.vec.Vec field.Fp)) := do
  let m := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) n
  pcs.identity_loop { start := 0#usize, «end» := n } n m

/-- [glaze_proof::pcs::pivot]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.pivot_loop.body
  (a : Slice (alloc.vec.Vec field.Fp)) (c : Std.Usize) (r : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len a
  if r < i
  then
    let v ← Slice.index_usize a r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v c
    let b ← field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ZERO
    if b
    then let r1 ← r + 1#usize
         ok (cont r1)
    else ok (done r)
  else ok (done r)

/-- [glaze_proof::pcs::pivot]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.pivot_loop
  (a : Slice (alloc.vec.Vec field.Fp)) (c : Std.Usize) (r : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun r1 => pcs.pivot_loop.body a c r1)
    r

/-- [glaze_proof::pcs::pivot]:
    Source: 'glaze/proof/src/pcs.rs' -/
@[reducible]
def _root_.glaze_proof.pcs.pivot
  (a : Slice (alloc.vec.Vec field.Fp)) (c : Std.Usize) : Result Std.Usize := do
  pcs.pivot_loop a c c

/-- [glaze_proof::pcs::less]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.less_loop.body
  (a : Slice field.Fp) (f : field.Fp) (b : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let f1 ← Slice.index_usize a t
    let f2 ← Slice.index_usize b t
    let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2
    let f4 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f3
    let out1 ← alloc.vec.Vec.push out f4
    ok (cont (iter1, out1))

/-- [glaze_proof::pcs::less]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.less_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fp) (f : field.Fp)
  (b : Slice field.Fp) (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => pcs.less_loop.body a f b iter1 out1)
    (iter, out)

/-- [glaze_proof::pcs::less]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.less
  (a : Slice field.Fp) (f : field.Fp) (b : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let i := Slice.len a
  let out := alloc.vec.Vec.with_capacity field.Fp i
  let i1 := Slice.len a
  pcs.less_loop { start := 0#usize, «end» := i1 } a f b out

/-- [glaze_proof::pcs::cleared]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.cleared_loop.body
  (m : Slice (alloc.vec.Vec field.Fp)) (a : Slice (alloc.vec.Vec field.Fp))
  (c : Std.Usize) (top : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if i = c
    then
      let v ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone top
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, out1))
    else
      let v ← Slice.index_usize m i
      let s := alloc.vec.Vec.deref v
      let v1 ← Slice.index_usize a i
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1
          c
      let v2 ← pcs.less s f top
      let out1 ← alloc.vec.Vec.push out v2
      ok (cont (iter1, out1))

/-- [glaze_proof::pcs::cleared]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.cleared_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice (alloc.vec.Vec field.Fp))
  (a : Slice (alloc.vec.Vec field.Fp)) (c : Std.Usize) (top : Slice field.Fp)
  (out : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, out1) => pcs.cleared_loop.body m a c top iter1 out1)
    (iter, out)

/-- [glaze_proof::pcs::cleared]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.cleared
  (m : Slice (alloc.vec.Vec field.Fp)) (a : Slice (alloc.vec.Vec field.Fp))
  (c : Std.Usize) (top : Slice field.Fp) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len m
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i
  let i1 := Slice.len m
  pcs.cleared_loop { start := 0#usize, «end» := i1 } m a c top out

/-- [glaze_proof::pcs::eliminate]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.eliminate
  (a : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (inv : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (c : Std.Usize)
  (r : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)))
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
  let s1 ← core.slice.Slice.swap s c r
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut inv)
  let s3 ← core.slice.Slice.swap s2 c r
  let a1 := deref_mut_back s1
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      field.Fp)) a1 c
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v c
  let s4 ← field.Fp.inverse f
  let s5 := alloc.vec.Vec.deref a1
  let s6 := alloc.vec.Vec.deref a1
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      field.Fp)) a1 c
  let s7 := alloc.vec.Vec.deref v1
  let v2 ← poly.scaled s7 s4
  let s8 := alloc.vec.Vec.deref v2
  let v3 ← pcs.cleared s5 s6 c s8
  let inv1 := deref_mut_back1 s3
  let s9 := alloc.vec.Vec.deref inv1
  let s10 := alloc.vec.Vec.deref a1
  let v4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      field.Fp)) inv1 c
  let s11 := alloc.vec.Vec.deref v4
  let v5 ← poly.scaled s11 s4
  let s12 := alloc.vec.Vec.deref v5
  let v6 ← pcs.cleared s9 s10 c s12
  ok (v3, v6)

/-- [glaze_proof::pcs::invert]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.invert_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (inv : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (regular : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)) × (alloc.vec.Vec (alloc.vec.Vec field.Fp)) ×
    Bool) ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inv, regular))
  | some c =>
    let s := alloc.vec.Vec.deref a
    let r ← pcs.pivot s c
    if r < n
    then
      let (a1, inv1) ← pcs.eliminate a inv c r
      ok (cont (iter1, a1, inv1, regular))
    else ok (cont (iter1, a, inv, false))

/-- [glaze_proof::pcs::invert]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.invert_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (a : alloc.vec.Vec (alloc.vec.Vec field.Fp))
  (inv : alloc.vec.Vec (alloc.vec.Vec field.Fp)) (regular : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec field.Fp)) × Bool)
  := do
  loop
    (fun (iter1, a1, inv1, regular1) => pcs.invert_loop.body n iter1 a1 inv1
      regular1)
    (iter, a, inv, regular)

/-- [glaze_proof::pcs::invert]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.invert
  (m : Slice (alloc.vec.Vec field.Fp)) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let n := Slice.len m
  let a ←
    alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) m
  let inv ← pcs.identity n
  let (inv1, regular) ←
    pcs.invert_loop { start := 0#usize, «end» := n } n a inv true
  if regular
  then ok (some inv1)
  else ok none

/-- [glaze_proof::pcs::powers]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.powers_loop.body
  (e : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec field.Fp) (t : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp) × field.Fp) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some _ =>
    let row1 ← alloc.vec.Vec.push row t
    let t1 ← field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign t e
    ok (cont (iter1, row1, t1))

/-- [glaze_proof::pcs::powers]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.powers_loop
  (iter : core.ops.range.Range Std.Usize) (e : field.Fp)
  (row : alloc.vec.Vec field.Fp) (t : field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, row1, t1) => pcs.powers_loop.body e iter1 row1 t1)
    (iter, row, t)

/-- [glaze_proof::pcs::powers]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.powers
  (e : field.Fp) («from» : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let row := alloc.vec.Vec.with_capacity field.Fp n
  let i ← lift (UScalar.cast .U64 «from»)
  let t ← field.Fp.pow e i
  pcs.powers_loop { start := 0#usize, «end» := n } e row t

/-- [glaze_proof::pcs::power_rows]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.power_rows_loop.body
  (points : Slice field.Fp) («from» : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))) (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let f ← Slice.index_usize points i
    let v ← pcs.powers f «from» n
    let m1 ← alloc.vec.Vec.push m v
    ok (cont (iter1, m1))

/-- [glaze_proof::pcs::power_rows]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.power_rows_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice field.Fp)
  («from» : Std.Usize) (n : Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  loop
    (fun (iter1, m1) => pcs.power_rows_loop.body points «from» n iter1 m1)
    (iter, m)

/-- [glaze_proof::pcs::power_rows]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.power_rows
  (points : Slice field.Fp) («from» : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec field.Fp))
  := do
  let i := Slice.len points
  let m := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i
  let i1 := Slice.len points
  pcs.power_rows_loop { start := 0#usize, «end» := i1 } points «from» n m

/-- [glaze_proof::pcs::combined]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.combined_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (v : Slice field.Fp) (w : Slice field.Fp)
  (i2 : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (qx : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done qx)
  | some c =>
    let i3 ← k * i1
    let g ← i3 + c
    if g < i
    then
      let f ← Slice.index_usize w c
      let i4 ← i2 * i
      let i5 ← i4 + g
      let f1 ← Slice.index_usize v i5
      let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
      let qx1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign qx f2
      ok (cont (iter1, qx1))
    else ok (cont (iter1, qx))

/-- [glaze_proof::pcs::combined]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.combined_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : Slice field.Fp) (w : Slice field.Fp) (i2 : Std.Usize) (k : Std.Usize)
  (qx : field.Fp) :
  Result field.Fp
  := do
  loop
    (fun (iter1, qx1) => pcs.combined_loop.body i i1 v w i2 k iter1 qx1)
    (iter, qx)

/-- [glaze_proof::pcs::combined]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.combined
  (sh : pcs.Shape) (v : Slice field.Fp) (vbar : Slice field.Fp)
  (w : Slice field.Fp) (i : Std.Usize) (k : Std.Usize) :
  Result field.Fp
  := do
  let qx ←
    pcs.combined_loop { start := 0#usize, «end» := sh.nc } sh.nu sh.nc v w i k
      field.Fp.ZERO
  let i1 ← i * sh.beta
  let i2 ← i1 + k
  let «at» ← i2 * sh.queries
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) w
      { start := sh.nc }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice field.Fp) vbar
      { start := «at» }
  let f ← poly.dot s s1 sh.queries
  field.Fp.Insts.CoreOpsArithAddFpFp.add qx f

/-- [glaze_proof::pcs::hidden]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.hidden_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (v3 : Slice field.Fp) (vbar : Slice field.Fp)
  (points : Slice field.Fp) (w : Slice field.Fp) (top : Slice field.Fp)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rhs : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rhs)
  | some i10 =>
    let f ←
      pcs.combined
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
        } v3 vbar w i10 k
    let f1 ← Slice.index_usize points i10
    let f2 ← poly.eval top f1
    let f3 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f2
    let rhs1 ← alloc.vec.Vec.push rhs f3
    ok (cont (iter1, rhs1))

/-- [glaze_proof::pcs::hidden]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.hidden_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (v3 : Slice field.Fp) (vbar : Slice field.Fp)
  (points : Slice field.Fp) (w : Slice field.Fp) (top : Slice field.Fp)
  (k : Std.Usize) (rhs : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, rhs1) => pcs.hidden_loop0.body i i1 i2 v v1 v2 i3 i4 i5 i6 i7
      i8 i9 v3 vbar points w top k iter1 rhs1)
    (iter, rhs)

/-- [glaze_proof::pcs::hidden]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.hidden_loop1.body
  (i : Std.Usize) (vinv : Slice (alloc.vec.Vec field.Fp))
  (rhs : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let v ← Slice.index_usize vinv j
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref rhs
    let f ← poly.dot s s1 i
    let rows1 ← alloc.vec.Vec.push rows f
    ok (cont (iter1, rows1))

/-- [glaze_proof::pcs::hidden]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.hidden_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (vinv : Slice (alloc.vec.Vec field.Fp)) (rhs : alloc.vec.Vec field.Fp)
  (rows : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, rows1) => pcs.hidden_loop1.body i vinv rhs iter1 rows1)
    (iter, rows)

/-- [glaze_proof::pcs::hidden]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.hidden
  (sh : pcs.Shape) (v : Slice field.Fp) (vbar : Slice field.Fp)
  (points : Slice field.Fp) (vinv : Slice (alloc.vec.Vec field.Fp))
  (w : Slice field.Fp) (top : Slice field.Fp) (k : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let rhs := alloc.vec.Vec.with_capacity field.Fp sh.lp
  let rhs1 ←
    pcs.hidden_loop0 { start := 0#usize, «end» := sh.lp } sh.lp sh.mu 
      sh.beta sh.degs sh.cols sh.first sh.nu sh.nc sh.nr sh.queries sh.eta
      sh.log_n sh.lvcs v vbar points w top k rhs
  let rows := alloc.vec.Vec.with_capacity field.Fp sh.lp
  pcs.hidden_loop1 { start := 0#usize, «end» := sh.lp } sh.lp vinv rhs1 rows

/-- [glaze_proof::pcs::rows_at]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.rows_at_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (v3 : Slice field.Fp) (vbar : Slice field.Fp)
  (points : Slice field.Fp) (vinv : Slice (alloc.vec.Vec field.Fp))
  (cols : Slice field.Fp) (w : alloc.vec.Vec field.Fp)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let i10 ← k * i1
    let i11 ← k + 1#usize
    let i12 ← i11 * i1
    let top ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) cols { start := i10, «end» := i12 }
    let rows1 ←
      alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone rows top
    let s := alloc.vec.Vec.deref w
    let v4 ←
      pcs.hidden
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
        } v3 vbar points vinv s top k
    let s1 := alloc.vec.Vec.deref v4
    let rows2 ←
      alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone rows1 s1
    ok (cont (iter1, rows2))

/-- [glaze_proof::pcs::rows_at]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.rows_at_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (v3 : Slice field.Fp) (vbar : Slice field.Fp)
  (points : Slice field.Fp) (vinv : Slice (alloc.vec.Vec field.Fp))
  (cols : Slice field.Fp) (w : alloc.vec.Vec field.Fp)
  (rows : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, rows1) => pcs.rows_at_loop.body i i1 i2 v v1 v2 i3 i4 i5 i6 i7
      i8 i9 v3 vbar points vinv cols w iter1 rows1)
    (iter, rows)

/-- [glaze_proof::pcs::rows_at]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.rows_at
  (sh : pcs.Shape) (v : Slice field.Fp) (vbar : Slice field.Fp)
  (points : Slice field.Fp) (vinv : Slice (alloc.vec.Vec field.Fp))
  (cols : Slice field.Fp) (x : field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let w ← poly.Interp.weights sh.lvcs x
  let i ← sh.nr + sh.eta
  let rows := alloc.vec.Vec.with_capacity field.Fp i
  pcs.rows_at_loop { start := 0#usize, «end» := sh.beta } sh.lp sh.mu 
    sh.beta sh.degs sh.cols sh.first sh.nu sh.nc sh.nr sh.queries sh.eta
    sh.log_n sh.lvcs v vbar points vinv cols w rows

/-- [glaze_proof::pcs::add_masks]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.add_masks_loop.body
  (i : Std.Usize) (test : Slice field.Fp)
  (gamma : Slice (alloc.vec.Vec field.Fp)) (x : field.Fp) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let i1 ← k * len
    let i2 ← k + 1#usize
    let i3 ← i2 * len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) test { start := i1, «end» := i3 }
    let f ← poly.eval s x
    let v ← Slice.index_usize gamma k
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref values
    let f1 ← poly.dot s1 s2 i
    let m ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let values1 ← alloc.vec.Vec.push values m
    ok (cont (iter1, values1))

/-- [glaze_proof::pcs::add_masks]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.add_masks_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (test : Slice field.Fp) (gamma : Slice (alloc.vec.Vec field.Fp))
  (x : field.Fp) (values : alloc.vec.Vec field.Fp) (len : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, values1) => pcs.add_masks_loop.body i test gamma x len iter1
      values1)
    (iter, values)

/-- [glaze_proof::pcs::add_masks]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.add_masks
  (sh : pcs.Shape) (test : Slice field.Fp)
  (gamma : Slice (alloc.vec.Vec field.Fp)) (x : field.Fp)
  (values : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let len ← sh.nc + sh.queries
  pcs.add_masks_loop { start := 0#usize, «end» := sh.eta } sh.nr test gamma x
    values len

/-- [glaze_proof::pcs::leaves]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.leaves_loop.body
  (sh : pcs.Shape) (test : Slice field.Fp) (v : Slice field.Fp)
  (vbar : Slice field.Fp) (cols : Slice field.Fp) (salts : Slice Std.U8)
  (gamma : Slice (alloc.vec.Vec field.Fp)) (points : Slice field.Fp)
  (vinv : Slice (alloc.vec.Vec field.Fp)) (positions : Slice Std.Usize)
  (h : pcs.Hashers) (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← Slice.index_usize positions n
    let x ← pcs.Shape.point sh i
    let i1 ← n * width
    let i2 ← n + 1#usize
    let i3 ← i2 * width
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) cols { start := i1, «end» := i3 }
    let all ← pcs.rows_at sh v vbar points vinv s x
    let all1 ← pcs.add_masks sh test gamma x all
    let i4 ← Slice.index_usize positions n
    let s1 := alloc.vec.Vec.deref all1
    let i5 ← n * h.salt
    let i6 ← n + 1#usize
    let i7 ← i6 * h.salt
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) salts { start := i5, «end» := i7 }
    let a ← pcs.leaf h i4 s1 s2
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [glaze_proof::pcs::leaves]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (sh : pcs.Shape)
  (test : Slice field.Fp) (v : Slice field.Fp) (vbar : Slice field.Fp)
  (cols : Slice field.Fp) (salts : Slice Std.U8)
  (gamma : Slice (alloc.vec.Vec field.Fp)) (points : Slice field.Fp)
  (vinv : Slice (alloc.vec.Vec field.Fp)) (positions : Slice Std.Usize)
  (h : pcs.Hashers) (width : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => pcs.leaves_loop.body sh test v vbar cols salts gamma
      points vinv positions h width iter1 out1)
    (iter, out)

/-- [glaze_proof::pcs::leaves]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.leaves
  (sh : pcs.Shape) (test : Slice field.Fp) (v : Slice field.Fp)
  (vbar : Slice field.Fp) (cols : Slice field.Fp) (salts : Slice Std.U8)
  (gamma : Slice (alloc.vec.Vec field.Fp)) (points : Slice field.Fp)
  (vinv : Slice (alloc.vec.Vec field.Fp)) (positions : Slice Std.Usize)
  (h : pcs.Hashers) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let width ← pcs.Shape.column_len sh
  let i := Slice.len positions
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := Slice.len positions
  pcs.leaves_loop { start := 0#usize, «end» := i1 } sh test v vbar cols salts
    gamma points vinv positions h width out

/-- [glaze_proof::pcs::value]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.value
  (sh : pcs.Shape) (v : Slice field.Fp) (i : Std.Usize) (j : Std.Usize)
  (em : field.Fp) (inv : field.Fp) :
  Result field.Fp
  := do
  let i1 ← i * sh.nu
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      sh.first j
  let «at» ← i1 + i2
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      sh.cols j
  let last ← i3 - 1#usize
  let i4 ← pcs.Shape.shift sh j
  let i5 ← lift (UScalar.cast .U64 i4)
  let down ← field.Fp.pow inv i5
  let i6 ← «at» + last
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.Fp) v { start := «at», «end» := i6 }
  let f ← poly.eval s em
  let i7 ← «at» + last
  let f1 ← Slice.index_usize v i7
  let i8 ← lift (UScalar.cast .U64 last)
  let f2 ← field.Fp.pow em i8
  let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
  let f4 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 down
  field.Fp.Insts.CoreOpsArithAddFpFp.add f f4

/-- [glaze_proof::pcs::values]: loop body 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.values_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (v3 : Slice field.Fp) (inv : alloc.vec.Vec field.Fp)
  (i10 : Std.Usize) (em : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) inv
        i10
    let f1 ←
      pcs.value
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
        } v3 i10 j em f
    let out1 ← alloc.vec.Vec.push out f1
    ok (cont (iter1, out1))

/-- [glaze_proof::pcs::values]: loop 1:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (v3 : Slice field.Fp) (out : alloc.vec.Vec field.Fp)
  (inv : alloc.vec.Vec field.Fp) (i10 : Std.Usize) (em : field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => pcs.values_loop0_loop0.body i i1 i2 v v1 v2 i3 i4 i5
      i6 i7 i8 i9 v3 inv i10 em iter1 out1)
    (iter, out)

/-- [glaze_proof::pcs::values]: loop body 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.pcs.values_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (v3 : Slice field.Fp) (points : Slice field.Fp)
  (inv : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i10 =>
    let f ← Slice.index_usize points i10
    let i11 ← lift (UScalar.cast .U64 i1)
    let em ← field.Fp.pow f i11
    let i12 := alloc.vec.Vec.len v
    let out1 ←
      pcs.values_loop0_loop0 { start := 0#usize, «end» := i12 } i i1 i2 v v1 v2
        i3 i4 i5 i6 i7 i8 i9 v3 out inv i10 em
    ok (cont (iter1, out1))

/-- [glaze_proof::pcs::values]: loop 0:
    Source: 'glaze/proof/src/pcs.rs' -/
@[rust_loop]
def _root_.glaze_proof.pcs.values_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.U32)
  (i9 : poly.Interp) (v3 : Slice field.Fp) (points : Slice field.Fp)
  (out : alloc.vec.Vec field.Fp) (inv : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => pcs.values_loop0.body i i1 i2 v v1 v2 i3 i4 i5 i6 i7
      i8 i9 v3 points inv iter1 out1)
    (iter, out)

/-- [glaze_proof::pcs::values]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.values
  (sh : pcs.Shape) (v : Slice field.Fp) (points : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let i := Slice.len points
  let i1 := alloc.vec.Vec.len sh.degs
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity field.Fp i2
  let inv ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone points
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut inv)
  let s1 ← field.batch_inverse s
  let i3 := Slice.len points
  let inv1 := deref_mut_back s1
  pcs.values_loop0 { start := 0#usize, «end» := i3 } sh.lp sh.mu sh.beta
    sh.degs sh.cols sh.first sh.nu sh.nc sh.nr sh.queries sh.eta sh.log_n
    sh.lvcs v points out inv1

/-- [glaze_proof::pcs::check]:
    Source: 'glaze/proof/src/pcs.rs' -/
def _root_.glaze_proof.pcs.check
  (sh : pcs.Shape) (view : pcs.View) (gamma : Slice (alloc.vec.Vec field.Fp))
  (points : Slice field.Fp) (positions : Slice Std.Usize) (h : pcs.Hashers) :
  Result (Option (alloc.vec.Vec field.Fp))
  := do
  let v ← pcs.power_rows points sh.mu sh.lp
  let s := alloc.vec.Vec.deref v
  let o ← pcs.invert s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let leaves ←
      pcs.leaves sh view.test view.v view.vbar view.cols view.salts gamma
        points s1 positions h
    let s2 := alloc.vec.Vec.deref leaves
    let o1 ← hash.root_from positions s2 view.nodes sh.log_n h.node
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) val1
          { «end» := h.node.out }
      let s4 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) view.root
          { «end» := h.node.out }
      let b ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s3 s4
      if b
      then ok none
      else let v1 ← pcs.values sh view.v points
           ok (some v1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec field.Fp) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec field.Fp) residual

end glaze_proof
