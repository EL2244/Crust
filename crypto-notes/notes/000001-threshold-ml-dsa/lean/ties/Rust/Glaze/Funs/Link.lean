-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Draw
import Rust.Glaze.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::link::mul]:
    Source: 'glaze/core/src/link.rs' -/
def _root_.glaze.link.mul
  (a : Array glaze_proof.field.Fp 3#usize)
  (b : Array glaze_proof.field.Fp 3#usize) :
  Result (Array glaze_proof.field.Fp 3#usize)
  := do
  let seven ← glaze_proof.field.Fp.new 7#u64
  let f ← Array.index_usize a 0#usize
  let f1 ← Array.index_usize b 0#usize
  let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
  let f3 ← Array.index_usize a 1#usize
  let f4 ← Array.index_usize b 2#usize
  let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
  let f6 ← Array.index_usize a 2#usize
  let f7 ← Array.index_usize b 1#usize
  let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f6 f7
  let f9 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f5 f8
  let f10 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul seven f9
  let f11 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f10
  let f12 ← Array.index_usize a 0#usize
  let f13 ← Array.index_usize b 1#usize
  let f14 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f12 f13
  let f15 ← Array.index_usize a 1#usize
  let f16 ← Array.index_usize b 0#usize
  let f17 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f15 f16
  let f18 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f14 f17
  let f19 ← Array.index_usize a 2#usize
  let f20 ← Array.index_usize b 2#usize
  let f21 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f19 f20
  let f22 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul seven f21
  let f23 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f18 f22
  let f24 ← Array.index_usize a 0#usize
  let f25 ← Array.index_usize b 2#usize
  let f26 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f24 f25
  let f27 ← Array.index_usize a 1#usize
  let f28 ← Array.index_usize b 1#usize
  let f29 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f27 f28
  let f30 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f26 f29
  let f31 ← Array.index_usize a 2#usize
  let f32 ← Array.index_usize b 0#usize
  let f33 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f31 f32
  let f34 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f30 f33
  ok (Array.make 3#usize [ f11, f23, f34 ])

/-- [glaze::link::scale]:
    Source: 'glaze/core/src/link.rs' -/
def _root_.glaze.link.scale
  (a : Array glaze_proof.field.Fp 3#usize) (x : glaze_proof.field.Fp) :
  Result (Array glaze_proof.field.Fp 3#usize)
  := do
  let f ← Array.index_usize a 0#usize
  let f1 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f x
  let f2 ← Array.index_usize a 1#usize
  let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 x
  let f4 ← Array.index_usize a 2#usize
  let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 x
  ok (Array.make 3#usize [ f1, f3, f5 ])

/-- [glaze::link::add]:
    Source: 'glaze/core/src/link.rs' -/
def _root_.glaze.link.add
  (a : Array glaze_proof.field.Fp 3#usize)
  (b : Array glaze_proof.field.Fp 3#usize) :
  Result (Array glaze_proof.field.Fp 3#usize)
  := do
  let f ← Array.index_usize a 0#usize
  let f1 ← Array.index_usize b 0#usize
  let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let f3 ← Array.index_usize a 1#usize
  let f4 ← Array.index_usize b 1#usize
  let f5 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f3 f4
  let f6 ← Array.index_usize a 2#usize
  let f7 ← Array.index_usize b 2#usize
  let f8 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f6 f7
  ok (Array.make 3#usize [ f2, f5, f8 ])

/-- [glaze::link::share]: loop body 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop_body]
def _root_.glaze.link.share_loop.body
  (coin : session.Coin) (lambda : Array glaze_proof.field.Fp 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (l : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done l)
  | some j =>
    let f ← Array.index_usize coin.mu j
    let f1 ← Array.index_usize lambda j
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 coin.e
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f f2
    let a ← Array.update l j f3
    ok (cont (iter1, a))

/-- [glaze::link::share]: loop 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop]
def _root_.glaze.link.share_loop
  (iter : core.ops.range.Range Std.Usize) (coin : session.Coin)
  (lambda : Array glaze_proof.field.Fp 4#usize)
  (l : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, l1) => link.share_loop.body coin lambda iter1 l1)
    (iter, l)

/-- [glaze::link::share]:
    Source: 'glaze/core/src/link.rs' -/
def _root_.glaze.link.share
  (coin : session.Coin) (lambda : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  let f ← glaze_proof.field.Fp.new 0#u64
  let l := Array.repeat 4#usize f
  link.share_loop { start := 0#usize, «end» := 4#usize } coin lambda l

/-- [glaze::link::shares]: loop body 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop_body]
def _root_.glaze.link.shares_loop.body
  (coins : Slice session.Coin) (lambda : Array glaze_proof.field.Fp 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))) (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let c ← Slice.index_usize coins k
    let a ← link.share c lambda
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [glaze::link::shares]: loop 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop]
def _root_.glaze.link.shares_loop
  (iter : core.ops.range.Range Std.Usize) (coins : Slice session.Coin)
  (lambda : Array glaze_proof.field.Fp 4#usize)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  := do
  loop
    (fun (iter1, out1) => link.shares_loop.body coins lambda iter1 out1)
    (iter, out)

/-- [glaze::link::shares]:
    Source: 'glaze/core/src/link.rs' -/
def _root_.glaze.link.shares
  (coins : Slice session.Coin) (lambda : Array glaze_proof.field.Fp 4#usize) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  := do
  let i := Slice.len coins
  let out := alloc.vec.Vec.with_capacity (Array glaze_proof.field.Fp 4#usize) i
  let i1 := Slice.len coins
  link.shares_loop { start := 0#usize, «end» := i1 } coins lambda out

/-- [glaze::link::coefficients]: loop body 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop_body]
def _root_.glaze.link.coefficients_loop.body
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec (Array glaze_proof.field.Fp 3#usize))) (alloc.vec.Vec (Array
    glaze_proof.field.Fp 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let i ← params.P
    let (i1, d1) ← draw.Draw.below d i
    let f ← glaze_proof.field.Fp.new i1
    let i2 ← params.P
    let (i3, d2) ← draw.Draw.below d1 i2
    let f1 ← glaze_proof.field.Fp.new i3
    let i4 ← params.P
    let (i5, d3) ← draw.Draw.below d2 i4
    let f2 ← glaze_proof.field.Fp.new i5
    let out1 ←
      alloc.vec.Vec.push out (Array.make 3#usize [ f, f1, f2 ] : Array
        glaze_proof.field.Fp 3#usize)
    ok (cont (iter1, d3, out1))

/-- [glaze::link::coefficients]: loop 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop]
def _root_.glaze.link.coefficients_loop
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec (Array glaze_proof.field.Fp 3#usize)) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 3#usize))
  := do
  loop
    (fun (iter1, d1, out1) => link.coefficients_loop.body iter1 d1 out1)
    (iter, d, out)

/-- [glaze::link::coefficients]:
    Source: 'glaze/core/src/link.rs' -/
def _root_.glaze.link.coefficients
  (seed : Array Std.U8 64#usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 3#usize))
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← draw.Draw.new (Rust.toStr "glaze/check-coefficients") s1
  let i ← 4#usize * count
  let out := alloc.vec.Vec.with_capacity (Array glaze_proof.field.Fp 3#usize) i
  let i1 ← 4#usize * count
  link.coefficients_loop { start := 0#usize, «end» := i1 } d out

/-- [glaze::link::check_share]: loop body 1:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop_body]
def _root_.glaze.link.check_share_loop0_loop0.body
  (coins : Slice session.Coin) (lambda : Array glaze_proof.field.Fp 4#usize)
  (links : Slice (Array glaze_proof.field.Fp 4#usize))
  (rho : Slice (Array glaze_proof.field.Fp 3#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array glaze_proof.field.Fp 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 3#usize)) (Array glaze_proof.field.Fp 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← j + 1#usize
    let c ← Slice.index_usize coins k
    let a ← Array.index_usize c.macs i
    let c1 ← Slice.index_usize coins k
    let a1 ← Array.index_usize c1.macs 0#usize
    let f ← Array.index_usize lambda j
    let a2 ← link.scale a1 f
    let mac ← link.add a a2
    let c2 ← Slice.index_usize coins k
    let a3 ← Slice.index_usize links k
    let f1 ← Array.index_usize a3 j
    let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg f1
    let a4 ← link.scale c2.key f2
    let term ← link.add mac a4
    let i1 ← 4#usize * k
    let i2 ← i1 + j
    let a5 ← Slice.index_usize rho i2
    let a6 ← link.mul a5 term
    let sum1 ← link.add sum a6
    ok (cont (iter1, sum1))

/-- [glaze::link::check_share]: loop 1:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop]
def _root_.glaze.link.check_share_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : Slice session.Coin)
  (lambda : Array glaze_proof.field.Fp 4#usize)
  (links : Slice (Array glaze_proof.field.Fp 4#usize))
  (rho : Slice (Array glaze_proof.field.Fp 3#usize))
  (sum : Array glaze_proof.field.Fp 3#usize) (k : Std.Usize) :
  Result (Array glaze_proof.field.Fp 3#usize)
  := do
  loop
    (fun (iter1, sum1) => link.check_share_loop0_loop0.body coins lambda links
      rho k iter1 sum1)
    (iter, sum)

/-- [glaze::link::check_share]: loop body 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop_body]
def _root_.glaze.link.check_share_loop0.body
  (coins : Slice session.Coin) (lambda : Array glaze_proof.field.Fp 4#usize)
  (links : Slice (Array glaze_proof.field.Fp 4#usize))
  (rho : Slice (Array glaze_proof.field.Fp 3#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array glaze_proof.field.Fp 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 3#usize)) (Array glaze_proof.field.Fp 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let sum1 ←
      link.check_share_loop0_loop0 { start := 0#usize, «end» := 4#usize } coins
        lambda links rho sum k
    ok (cont (iter1, sum1))

/-- [glaze::link::check_share]: loop 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop]
def _root_.glaze.link.check_share_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : Slice session.Coin)
  (lambda : Array glaze_proof.field.Fp 4#usize)
  (links : Slice (Array glaze_proof.field.Fp 4#usize))
  (rho : Slice (Array glaze_proof.field.Fp 3#usize))
  (sum : Array glaze_proof.field.Fp 3#usize) :
  Result (Array glaze_proof.field.Fp 3#usize)
  := do
  loop
    (fun (iter1, sum1) => link.check_share_loop0.body coins lambda links rho
      iter1 sum1)
    (iter, sum)

/-- [glaze::link::check_share]:
    Source: 'glaze/core/src/link.rs' -/
def _root_.glaze.link.check_share
  (coins : Slice session.Coin) (lambda : Array glaze_proof.field.Fp 4#usize)
  (links : Slice (Array glaze_proof.field.Fp 4#usize))
  (rho : Slice (Array glaze_proof.field.Fp 3#usize)) :
  Result (Array glaze_proof.field.Fp 3#usize)
  := do
  let f ← glaze_proof.field.Fp.new 0#u64
  let sum := Array.repeat 3#usize f
  let i := Slice.len coins
  link.check_share_loop0 { start := 0#usize, «end» := i } coins lambda links
    rho sum

/-- [glaze::link::view]: loop body 1:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop_body]
def _root_.glaze.link.view_loop0_loop0.body
  (iter : core.slice.iter.Iter glaze_proof.field.Fp) (b : alloc.vec.Vec Std.U8)
  :
  Result (ControlFlow ((core.slice.iter.Iter glaze_proof.field.Fp) ×
    (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done b)
  | some v =>
    let i ← glaze_proof.field.Fp.to_u64 v
    let a ← lift (core.num.U64.to_le_bytes i)
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 6#usize }
    let b1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b s
    ok (cont (iter1, b1))

/-- [glaze::link::view]: loop 1:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop]
def _root_.glaze.link.view_loop0_loop0
  (iter : core.slice.iter.Iter glaze_proof.field.Fp) (b : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, b1) => link.view_loop0_loop0.body iter1 b1)
    (iter, b)

/-- [glaze::link::view]: loop body 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop_body]
def _root_.glaze.link.view_loop0.body
  (iter : core.slice.iter.Iter (Array glaze_proof.field.Fp 4#usize))
  (b : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.slice.iter.Iter (Array glaze_proof.field.Fp
    4#usize)) × (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done b)
  | some l =>
    let iter2 ←
      SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter l
    let b1 ← link.view_loop0_loop0 iter2 b
    ok (cont (iter1, b1))

/-- [glaze::link::view]: loop 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop]
def _root_.glaze.link.view_loop0
  (iter : core.slice.iter.Iter (Array glaze_proof.field.Fp 4#usize))
  (b : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, b1) => link.view_loop0.body iter1 b1)
    (iter, b)

/-- [glaze::link::view]:
    Source: 'glaze/core/src/link.rs' -/
def _root_.glaze.link.view
  (toss : Array Std.U8 64#usize) (check1 : Array Std.U8 64#usize)
  (links : Slice (Array glaze_proof.field.Fp 4#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 99#u8, 104#u8, 101#u8,
        99#u8, 107#u8, 45#u8, 118#u8, 105#u8, 101#u8, 119#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice toss)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let s2 ← lift (Array.to_slice check1)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let i := Slice.len links
  let i1 ← i * 4#usize
  let i2 ← i1 * 6#usize
  let b := alloc.vec.Vec.with_capacity Std.U8 i2
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      links
  let b1 ← link.view_loop0 iter b
  let s3 := alloc.vec.Vec.deref b1
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  mldsa.keccak.Xof.digest64 x3

/-- [glaze::link::check_pad]: loop body 1:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop_body]
def _root_.glaze.link.check_pad_loop0_loop0.body
  (me : Std.Usize) (other : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pad : Array glaze_proof.field.Fp 3#usize) (d : draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 3#usize) × draw.Draw) (Array glaze_proof.field.Fp
    3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pad)
  | some c =>
    let i ← params.P
    let (i1, d1) ← draw.Draw.below d i
    let x ← glaze_proof.field.Fp.new i1
    let f ←
      if me < other
      then
        do
        let f1 ← Array.index_usize pad c
        glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f1 x
      else
        do
        let f1 ← Array.index_usize pad c
        glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 x
    let a ← Array.update pad c f
    ok (cont (iter1, a, d1))

/-- [glaze::link::check_pad]: loop 1:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop]
def _root_.glaze.link.check_pad_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (pad : Array glaze_proof.field.Fp 3#usize) (other : Std.Usize)
  (d : draw.Draw) :
  Result (Array glaze_proof.field.Fp 3#usize)
  := do
  loop
    (fun (iter1, pad1, d1) => link.check_pad_loop0_loop0.body me other iter1
      pad1 d1)
    (iter, pad, d)

/-- [glaze::link::check_pad]: loop body 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop_body]
def _root_.glaze.link.check_pad_loop0.body
  (pairs : Slice (Array Std.U8 32#usize)) (me : Std.Usize)
  (pool : Array Std.U8 32#usize) (view : Array Std.U8 64#usize)
  (iter : core.slice.iter.Iter Std.Usize)
  (pad : Array glaze_proof.field.Fp 3#usize) :
  Result (ControlFlow ((core.slice.iter.Iter Std.Usize) × (Array
    glaze_proof.field.Fp 3#usize)) (Array glaze_proof.field.Fp 3#usize))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done pad)
  | some other =>
    if other = me
    then ok (cont (iter1, pad))
    else
      let (low, high) ← if me < other
                        then ok (me, other)
                        else ok (other, me)
      let a ← Slice.index_usize pairs other
      let s ← lift (Array.to_slice a)
      let s1 ← lift (Array.to_slice pool)
      let s2 ← lift (Array.to_slice view)
      let i ← lift (UScalar.cast .U16 low)
      let a1 ← lift (core.num.U16.to_le_bytes i)
      let s3 ← lift (Array.to_slice a1)
      let i1 ← lift (UScalar.cast .U16 high)
      let a2 ← lift (core.num.U16.to_le_bytes i1)
      let s4 ← lift (Array.to_slice a2)
      let s5 ← lift (Array.to_slice (Array.make 5#usize [ s, s1, s2, s3, s4 ]))
      let d ← draw.Draw.new (Rust.toStr "glaze/check-pad") s5
      let pad1 ←
        link.check_pad_loop0_loop0 { start := 0#usize, «end» := 3#usize } me
          pad other d
      ok (cont (iter1, pad1))

/-- [glaze::link::check_pad]: loop 0:
    Source: 'glaze/core/src/link.rs' -/
@[rust_loop]
def _root_.glaze.link.check_pad_loop0
  (iter : core.slice.iter.Iter Std.Usize)
  (pairs : Slice (Array Std.U8 32#usize)) (me : Std.Usize)
  (pool : Array Std.U8 32#usize) (view : Array Std.U8 64#usize)
  (pad : Array glaze_proof.field.Fp 3#usize) :
  Result (Array glaze_proof.field.Fp 3#usize)
  := do
  loop
    (fun (iter1, pad1) => link.check_pad_loop0.body pairs me pool view iter1
      pad1)
    (iter, pad)

/-- [glaze::link::check_pad]:
    Source: 'glaze/core/src/link.rs' -/
def _root_.glaze.link.check_pad
  (pairs : Slice (Array Std.U8 32#usize)) (me : Std.Usize)
  (set : Slice Std.Usize) (pool : Array Std.U8 32#usize)
  (view : Array Std.U8 64#usize) :
  Result (Array glaze_proof.field.Fp 3#usize)
  := do
  let f ← glaze_proof.field.Fp.new 0#u64
  let pad := Array.repeat 3#usize f
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter set
  link.check_pad_loop0 iter pairs me pool view pad

end glaze
