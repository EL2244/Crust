-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProver.Types
import Rust.GlazeProver.Funs.AllocSrcVecMod
import Rust.GlazeProver.Funs.Lppc
import Rust.GlazeProver.Funs.Pack
import Rust.GlazeProver.Funs.Pcs
import Rust.GlazeProver.Funs.Relation
import Rust.GlazeProver.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

/-- [glaze_proof::proof::Fail::Unfit]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.Fail.Unfit.constructor (u : relation.Unfit) : Result proof.Fail := do
  ok (proof.Fail.Unfit u)

/-- [glaze_proof::proof::Fail::{impl core::ops::function::FnOnce<(glaze_proof::relation::Unfit,), glaze_proof::proof::Fail> for glaze_proof::proof::Fail::Unfit}::call_once]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail.call_once
  (state : relation.Unfit → Result proof.Fail) (args : relation.Unfit) :
  Result proof.Fail
  := do
  proof.Fail.Unfit.constructor args

/-- Trait implementation: [glaze_proof::proof::Fail::{impl core::ops::function::FnOnce<(glaze_proof::relation::Unfit,), glaze_proof::proof::Fail> for glaze_proof::proof::Fail::Unfit}]
    Source: 'glaze/proof/src/proof.rs' -/
@[reducible]
def _root_.glaze_proof.P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail : core.ops.function.FnOnce
  (relation.Unfit → Result proof.Fail) relation.Unfit proof.Fail := {
  call_once := P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail.call_once
}

/-- [glaze_proof::proof::setup]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.setup
  (p : params.Params) :
  Result (core.result.Result proof.Setup proof.Fail)
  := do
  let b ← params.Params.known p
  if b
  then let s ← proof.Setup.new p
       ok (core.result.Result.Ok s)
  else ok (core.result.Result.Err proof.Fail.Malformed)

/-- [glaze_proof::proof::coins]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.coins
  (label : Slice Std.U8) (context : Slice Std.U8)
  (seed : Array Std.U8 32#usize) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let x1 ← mldsa.keccak.Xof.absorb_string x context
  let s ← lift (Array.to_slice seed)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s
  mldsa.keccak.Xof.finish x2

/-- [glaze_proof::proof::draw_at]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.draw_at_loop.body
  (places : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (m : Slice (alloc.vec.Vec field.Fp))
  (coins : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    field.Fp)) × mldsa.keccak.Stream) ((Slice (alloc.vec.Vec field.Fp)) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, coins))
  | some i =>
    let (r, _) ← Slice.index_usize places i
    let (_, c) ← Slice.index_usize places i
    let (f, coins1) ← hash.sample_fp coins
    let (v, index_mut_back) ← Slice.index_mut_usize m r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        v c
    let v1 := index_mut_back1 f
    let s := index_mut_back v1
    ok (cont (iter1, s, coins1))

/-- [glaze_proof::proof::draw_at]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.draw_at_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice (alloc.vec.Vec field.Fp))
  (places : Slice (Std.Usize × Std.Usize)) (coins : mldsa.keccak.Stream) :
  Result ((Slice (alloc.vec.Vec field.Fp)) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, m1, coins1) => proof.draw_at_loop.body places iter1 m1 coins1)
    (iter, m, coins)

/-- [glaze_proof::proof::draw_at]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.draw_at
  (m : Slice (alloc.vec.Vec field.Fp)) (places : Slice (Std.Usize × Std.Usize))
  (coins : mldsa.keccak.Stream) :
  Result ((Slice (alloc.vec.Vec field.Fp)) × mldsa.keccak.Stream)
  := do
  let i := Slice.len places
  proof.draw_at_loop { start := 0#usize, «end» := i } m places coins

/-- [glaze_proof::proof::mask]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.mask
  (su : proof.Setup) (coins : mldsa.keccak.Stream) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) ×
    mldsa.keccak.Stream)
  := do
  let v ←
    alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO su.p.s
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      field.Fp.Insts.CoreCloneClone) v su.layout.rows
  let m ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes))) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) m
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let v3 ← relation.Layout.leaf_places su.layout
  let s1 := alloc.vec.Vec.deref v3
  let (s2, coins1) ← proof.draw_at s s1 coins
  let v4 := deref_mut_back1 s2
  let m1 := deref_mut_back v4
  let (v5, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) m1
  let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
  let v6 ← relation.Layout.post_places su.layout
  let s4 := alloc.vec.Vec.deref v6
  let (s5, coins2) ← proof.draw_at s3 s4 coins1
  let v7 := deref_mut_back3 s5
  let m2 := deref_mut_back2 v7
  ok (m2, coins2)

/-- [glaze_proof::proof::block_of_rows]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.block_of_rows_loop0.body
  (key : Slice (alloc.vec.Vec field.Fp)) (fr : lppc.Frame) (p : params.Params)
  (mask : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (key_first : Std.Usize) (key_end : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : mldsa.keccak.Stream)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
    (params.Params × mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, c, polys))
  | some r =>
    let (iter2, values) ←
      if key_first <= r
      then
        do
        let v ←
          if r < key_end
          then do
               let i ← r - key_first
               Slice.index_usize key i
          else
            do
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                field.Fp.Insts.ZeroizeDefaultIsZeroes))) mask
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec field.Fp)) v1 r
        ok (iter1, v)
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            field.Fp.Insts.ZeroizeDefaultIsZeroes))) mask
        let values1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec field.Fp)) v r
        ok (iter1, values1)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) polys
    let s := alloc.vec.Vec.deref values
    let (v1, c1) ← hash.sample_fps c p.lp
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)) v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← lppc.Frame.row_poly fr s s1
    let v4 ← alloc.vec.Vec.push v v3
    let polys1 := deref_mut_back v4
    ok (cont (iter2, c1, polys1))

/-- [glaze_proof::proof::block_of_rows]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.block_of_rows_loop0
  (iter : core.ops.range.Range Std.Usize)
  (key : Slice (alloc.vec.Vec field.Fp)) (fr : lppc.Frame) (p : params.Params)
  (c : mldsa.keccak.Stream)
  (mask : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (key_first : Std.Usize) (key_end : Std.Usize) :
  Result (params.Params × mldsa.keccak.Stream × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  loop
    (fun (iter1, c1, polys1) => proof.block_of_rows_loop0.body key fr p mask
      key_first key_end iter1 c1 polys1)
    (iter, c, polys)

/-- [glaze_proof::proof::block_of_rows]: loop body 1:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.block_of_rows_loop1.body
  (fr : lppc.Frame) (iter : core.ops.range.Range Std.Usize)
  (c : mldsa.keccak.Stream)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))) (lppc.Frame ×
    mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fr, c, polys))
  | some _ =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) polys
    let i ← fr.d1 + 1#usize
    let (v1, c1) ← hash.sample_fps c i
    let v2 ← alloc.vec.Vec.push v v1
    let polys1 := deref_mut_back v2
    ok (cont (iter1, c1, polys1))

/-- [glaze_proof::proof::block_of_rows]: loop 1:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.block_of_rows_loop1
  (iter : core.ops.range.Range Std.Usize) (fr : lppc.Frame)
  (c : mldsa.keccak.Stream)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (lppc.Frame × mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))))
  := do
  loop
    (fun (iter1, c1, polys1) => proof.block_of_rows_loop1.body fr iter1 c1
      polys1)
    (iter, c, polys)

/-- [glaze_proof::proof::block_of_rows]: loop body 3:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.block_of_rows_loop2_loop0.body
  (i : poly.Interp) (m : alloc.vec.Vec field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sum : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp)
    (poly.Interp × field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, sum))
  | some h =>
    let s := alloc.vec.Vec.deref m
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        i.points h
    let f1 ← poly.eval s f
    let sum1 ← field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign sum f1
    ok (cont (iter1, sum1))

/-- [glaze_proof::proof::block_of_rows]: loop 3:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.block_of_rows_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (i : poly.Interp)
  (m : alloc.vec.Vec field.Fp) (sum : field.Fp) :
  Result (poly.Interp × field.Fp)
  := do
  loop
    (fun (iter1, sum1) => proof.block_of_rows_loop2_loop0.body i m iter1 sum1)
    (iter, sum)

/-- [glaze_proof::proof::block_of_rows]: loop body 2:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.block_of_rows_loop2.body
  (i : Std.Usize) (s_inv : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (fr : lppc.Frame) (c : mldsa.keccak.Stream)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lppc.Frame ×
    mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    field.Fp)))) (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec field.Fp)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, polys))
  | some _ =>
    let i1 ← fr.dgl + 1#usize
    let (m, c1) ← hash.sample_fps c i1
    let (i2, sum) ←
      proof.block_of_rows_loop2_loop0 { start := 0#usize, «end» := i } 
        fr.omega m field.Fp.ZERO
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        m 0#usize
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul sum s_inv
    let f2 ← field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign f f1
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) polys
    let m1 := index_mut_back f2
    let v1 ← alloc.vec.Vec.push v m1
    let polys1 := deref_mut_back v1
    ok (cont (iter1, { fr with omega := i2 }, c1, polys1))

/-- [glaze_proof::proof::block_of_rows]: loop 2:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.block_of_rows_loop2
  (iter : core.ops.range.Range Std.Usize) (fr : lppc.Frame) (i : Std.Usize)
  (c : mldsa.keccak.Stream)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (s_inv : field.Fp) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec field.Fp))))
  := do
  loop
    (fun (iter1, fr1, c1, polys1) => proof.block_of_rows_loop2.body i s_inv
      iter1 fr1 c1 polys1)
    (iter, fr, c, polys)

/-- [glaze_proof::proof::block_of_rows]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.block_of_rows
  (su : proof.Setup) (context : Slice Std.U8) (seed : Array Std.U8 32#usize)
  (key : Slice (alloc.vec.Vec field.Fp))
  (cap : Option (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))) :
  Result (core.result.Result proof.BlockState proof.Fail)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8, 47#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8, 45#u8,
        99#u8, 111#u8, 105#u8, 110#u8, 115#u8
        ]))
  let c ← proof.coins s context seed
  let (mask, c1) ← proof.mask su c
  let i := alloc.vec.Vec.len su.shape.degs
  let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i
  let polys ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes))) v
  let r ← relation.Layout.key_rows su.layout
  let r1 ← relation.Layout.key_rows su.layout
  let (p, c2, polys1) ←
    proof.block_of_rows_loop0 { start := 0#usize, «end» := su.layout.rows } key
      su.frame su.p c1 mask polys r.start r1.end
  let (fr, c3, polys2) ←
    proof.block_of_rows_loop1 { start := 0#usize, «end» := p.rho } su.frame c2
      polys1
  let i1 ← lift (UScalar.cast .U64 p.s)
  let f ← field.Fp.new i1
  let s_inv ← field.Fp.inverse f
  let (c4, polys3) ←
    proof.block_of_rows_loop2 { start := 0#usize, «end» := p.rho } fr 
      p.s c3 polys2 s_inv
  match cap with
  | none =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)))
        polys3
    let s1 := alloc.vec.Vec.deref v1
    let h ← proof.Setup.hashers su context
    let (batch, _) ← pcs.commit su.shape s1 c4 h
    let v2 ← proof.block_gamma su context batch.root
    let gamma ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes))) v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) gamma
    let s2 := alloc.vec.Vec.deref v3
    let batch1 ← pcs.Batch.set_test batch su.shape s2
    let s3 := alloc.vec.Vec.deref batch1.test
    let digest ← proof.block_digest su context batch1.root s3
    ok (core.result.Result.Ok
      { mask, polys := polys3, batch := batch1, digest })
  | some cap1 =>
    let (v1, _) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        cap1
    let (nodes, _) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array Std.U8
        64#usize)) v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)))
        polys3
    let s1 := alloc.vec.Vec.deref v2
    let h ← proof.Setup.hashers su context
    let (o, _) ← pcs.commit_from_cap su.shape s1 c4 h nodes
    let r2 ← core.option.Option.ok_or o proof.Fail.Malformed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v3 ← proof.block_gamma su context val.root
      let gamma ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          field.Fp.Insts.ZeroizeDefaultIsZeroes))) v3
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          field.Fp.Insts.ZeroizeDefaultIsZeroes))) gamma
      let s2 := alloc.vec.Vec.deref v4
      let batch ← pcs.Batch.set_test val su.shape s2
      let s3 := alloc.vec.Vec.deref batch.test
      let digest ← proof.block_digest su context batch.root s3
      ok (core.result.Result.Ok { mask, polys := polys3, batch, digest })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        proof.BlockState (core.convert.FromSame proof.Fail) residual

/-- [glaze_proof::proof::block_state]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.block_state
  (su : proof.Setup) (context : Slice Std.U8) (seed : Array Std.U8 32#usize)
  (kappa : Array Std.I32 128#usize)
  (cap : Option (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))) :
  Result (core.result.Result proof.BlockState proof.Fail)
  := do
  let r ← relation.key_rows su.layout kappa
  let r1 ←
    core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail r
      (proof.Fail.Unfit.constructor)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) val
    let s := alloc.vec.Vec.deref v
    proof.block_of_rows su context seed s cap
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      proof.BlockState (core.convert.FromSame proof.Fail) residual

/-- [glaze_proof::proof::read_cap]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.read_cap_loop.body
  (su : proof.Setup) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (cap : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 64#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cap)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        cap
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) v i
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := su.p.hash_bytes }
    let i1 ← i * su.p.hash_bytes
    let i2 ← i + 1#usize
    let i3 ← i2 * su.p.hash_bytes
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := index_mut_back1 s2
    let v1 := index_mut_back a1
    let cap1 := deref_mut_back v1
    ok (cont (iter1, cap1))

/-- [glaze_proof::proof::read_cap]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.read_cap_loop
  (su : proof.Setup) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8)
  (cap : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, cap1) => proof.read_cap_loop.body su bytes iter1 cap1)
    (iter, cap)

/-- [glaze_proof::proof::read_cap]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.read_cap
  (su : proof.Setup) (bytes : Slice Std.U8) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let o ← lift (U32.checked_sub su.p.log_n pcs.CAP)
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let n ← 1#usize <<< val
    let i := Slice.len bytes
    let i1 ← n * su.p.hash_bytes
    if i != i1
    then ok none
    else
      let a := Array.repeat 64#usize 0#u8
      let v ←
        alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8)
          a n
      let cap ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes))) v
      let cap1 ←
        proof.read_cap_loop su { start := 0#usize, «end» := n } bytes cap
      ok (some cap1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))) residual

/-- [glaze_proof::proof::block_commit]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.block_commit_body
  (p : params.Params) (context : Slice Std.U8) (seed : Array Std.U8 32#usize)
  (kappa : Array Std.I32 128#usize) :
  Result (core.result.Result (Array Std.U8 64#usize) proof.Fail)
  := do
  let r ← proof.setup p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← proof.block_state val context seed kappa none
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok val1.digest)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 64#usize) (core.convert.FromSame proof.Fail) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.U8 64#usize) (core.convert.FromSame proof.Fail) residual

/-- [glaze_proof::proof::leaf_at]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.leaf_at_loop.body
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (e : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (places : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let (r, col) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) places i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        field.Fp.Insts.ZeroizeDefaultIsZeroes)) e
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v i
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) m
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        field.Fp)) v1 r
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v2
        col
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let values1 ← alloc.vec.Vec.push values f2
    ok (cont (iter1, values1))

/-- [glaze_proof::proof::leaf_at]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.leaf_at_loop
  (iter : core.ops.range.Range Std.Usize)
  (m : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  (e : zeroize.Zeroizing (alloc.vec.Vec field.Fp))
  (places : alloc.vec.Vec (Std.Usize × Std.Usize))
  (values : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, values1) => proof.leaf_at_loop.body m e places iter1 values1)
    (iter, values)

/-- [glaze_proof::proof::leaf_at]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.leaf_at
  (su : proof.Setup) (context : Slice Std.U8)
  (block_seed : Array Std.U8 32#usize) (pre : relation.Pre) :
  Result (core.result.Result (alloc.vec.Vec field.Fp) proof.Fail)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8, 47#u8, 98#u8, 108#u8, 111#u8, 99#u8, 107#u8, 45#u8,
        99#u8, 111#u8, 105#u8, 110#u8, 115#u8
        ]))
  let c ← proof.coins s context block_seed
  let (m, _) ← proof.mask su c
  let r ← relation.Pre.entries pre
  let r1 ←
    core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail r
      (proof.Fail.Unfit.constructor)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let places ← relation.Layout.leaf_places su.layout
    let i := alloc.vec.Vec.len places
    let values := alloc.vec.Vec.with_capacity field.Fp i
    let i1 := alloc.vec.Vec.len places
    let values1 ←
      proof.leaf_at_loop { start := 0#usize, «end» := i1 } m val places values
    ok (core.result.Result.Ok values1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec field.Fp) (core.convert.FromSame proof.Fail) residual

/-- [glaze_proof::proof::leaf]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.leaf_body
  (p : params.Params) (context : Slice Std.U8)
  (block_seed : Array Std.U8 32#usize) (pre : relation.Pre) :
  Result (core.result.Result (alloc.vec.Vec field.Fp) proof.Fail)
  := do
  let r ← proof.setup p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    proof.leaf_at val context block_seed pre
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec field.Fp) (core.convert.FromSame proof.Fail) residual

/-- [glaze_proof::proof::encode]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.encode_loop.body
  (su : proof.Setup) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (w : pack.Writer) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Writer)
    pack.Writer)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some n =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v n
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := su.p.hash_bytes }
    let w1 ← pack.Writer.bytes w s
    ok (cont (iter1, w1))

/-- [glaze_proof::proof::encode]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.encode_loop
  (su : proof.Setup) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (w : pack.Writer) :
  Result pack.Writer
  := do
  loop
    (fun (iter1, w1) => proof.encode_loop.body su v iter1 w1)
    (iter, w)

/-- [glaze_proof::proof::encode]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.encode
  (su : proof.Setup) (m : proof.Message) : Result (alloc.vec.Vec Std.U8) := do
  let w ← pack.Writer.new
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) m.root
      { «end» := su.p.hash_bytes }
  let w1 ← pack.Writer.bytes w s
  let s1 := alloc.vec.Vec.deref m.test
  let w2 ← pack.Writer.fps w1 s1
  let s2 := alloc.vec.Vec.deref m.post
  let w3 ← pack.Writer.fps w2 s2
  let s3 := alloc.vec.Vec.deref m.q1
  let w4 ← pack.Writer.rows w3 s3
  let s4 := alloc.vec.Vec.deref m.q2
  let w5 ← pack.Writer.rows w4 s4
  let s5 := alloc.vec.Vec.deref m.v
  let w6 ← pack.Writer.fps w5 s5
  let s6 := alloc.vec.Vec.deref m.vbar
  let w7 ← pack.Writer.fps w6 s6
  let w8 ← pack.Writer.bits w7 m.nonce 64#u32
  let s7 := alloc.vec.Vec.deref m.cols
  let w9 ← pack.Writer.fps w8 s7
  let s8 := alloc.vec.Vec.deref m.salts
  let w10 ← pack.Writer.bytes w9 s8
  let i := alloc.vec.Vec.len m.nodes
  let i1 ← lift (UScalar.cast .U64 i)
  let w11 ← pack.Writer.bits w10 i1 16#u32
  let i2 := alloc.vec.Vec.len m.nodes
  let w12 ← proof.encode_loop su { start := 0#usize, «end» := i2 } m.nodes w11
  pack.Writer.finish w12

/-- [glaze_proof::proof::open_rows]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.open_rows_loop.body
  (rows : Slice (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some i =>
    let v ← Slice.index_usize rows i
    let s := alloc.vec.Vec.deref v
    ct.open_slice field.Fp.Insts.CoreMarkerCopy s
    ok (cont iter1)

/-- [glaze_proof::proof::open_rows]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.open_rows_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec field.Fp)) :
  Result Unit
  := do
  loop
    (fun iter1 => proof.open_rows_loop.body rows iter1)
    iter

/-- [glaze_proof::proof::open_rows]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.open_rows (rows : Slice (alloc.vec.Vec field.Fp)) : Result Unit := do
  let i := Slice.len rows
  proof.open_rows_loop { start := 0#usize, «end» := i } rows

/-- [glaze_proof::proof::masked]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.masked_loop.body
  (w : Slice (alloc.vec.Vec field.Fp)) (mask : Slice (alloc.vec.Vec field.Fp))
  (places : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (r, _) ← Slice.index_usize places i
    let (_, c) ← Slice.index_usize places i
    let v ← Slice.index_usize w r
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v c
    let v1 ← Slice.index_usize mask r
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v1 c
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [glaze_proof::proof::masked]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.masked_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice (alloc.vec.Vec field.Fp))
  (mask : Slice (alloc.vec.Vec field.Fp))
  (places : Slice (Std.Usize × Std.Usize)) (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => proof.masked_loop.body w mask places iter1 out1)
    (iter, out)

/-- [glaze_proof::proof::masked]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.masked
  (w : Slice (alloc.vec.Vec field.Fp)) (mask : Slice (alloc.vec.Vec field.Fp))
  (places : Slice (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let i := Slice.len places
  let out := alloc.vec.Vec.with_capacity field.Fp i
  let i1 := Slice.len places
  proof.masked_loop { start := 0#usize, «end» := i1 } w mask places out

/-- [glaze_proof::proof::grind]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.grind_loop.body
  (t : hash.Transcript) (bits : Std.U32) (nonce : Std.U64) :
  Result (ControlFlow Std.U64 Std.U64)
  := do
  let b ← proof.grind_ok t nonce bits
  if b
  then ok (done nonce)
  else
    let nonce1 ← lift (core.num.U64.wrapping_add nonce 1#u64)
    ok (cont nonce1)

/-- [glaze_proof::proof::grind]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.grind_loop
  (t : hash.Transcript) (nonce : Std.U64) (bits : Std.U32) :
  Result Std.U64
  := do
  loop
    (fun nonce1 => proof.grind_loop.body t bits nonce1)
    nonce

/-- [glaze_proof::proof::grind]:
    Source: 'glaze/proof/src/proof.rs' -/
@[reducible]
def _root_.glaze_proof.proof.grind
  (t : hash.Transcript) (nonce : Std.U64) (bits : Std.U32) :
  Result Std.U64
  := do
  proof.grind_loop t nonce bits

/-- [glaze_proof::proof::added]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.added_loop.body
  (a : Slice field.Fp) (b : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize a i
    let f1 ← Slice.index_usize b i
    let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let out1 ← alloc.vec.Vec.push out f2
    ok (cont (iter1, out1))

/-- [glaze_proof::proof::added]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.added_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice field.Fp)
  (b : Slice field.Fp) (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => proof.added_loop.body a b iter1 out1)
    (iter, out)

/-- [glaze_proof::proof::added]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.added
  (a : Slice field.Fp) (b : Slice field.Fp) (n : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let out := alloc.vec.Vec.with_capacity field.Fp n
  proof.added_loop { start := 0#usize, «end» := n } a b out

/-- [glaze_proof::proof::witness_polys]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.witness_polys_loop.body
  (fr : lppc.Frame) (committed : Slice (alloc.vec.Vec field.Fp))
  (offs : Slice (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp)))) (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done polys)
  | some r =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) polys
    let v1 ← Slice.index_usize committed r
    let s := alloc.vec.Vec.deref v1
    let v2 ← Slice.index_usize offs r
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← lppc.Frame.row_poly_public fr s1
    let s2 := alloc.vec.Vec.deref v3
    let i ← fr.dw + 1#usize
    let v4 ← proof.added s s2 i
    let v5 ← alloc.vec.Vec.push v v4
    let polys1 := deref_mut_back v5
    ok (cont (iter1, polys1))

/-- [glaze_proof::proof::witness_polys]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.witness_polys_loop
  (iter : core.ops.range.Range Std.Usize) (fr : lppc.Frame)
  (committed : Slice (alloc.vec.Vec field.Fp))
  (offs : Slice (alloc.vec.Vec field.Fp))
  (polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  loop
    (fun (iter1, polys1) => proof.witness_polys_loop.body fr committed offs
      iter1 polys1)
    (iter, polys)

/-- [glaze_proof::proof::witness_polys]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.witness_polys
  (fr : lppc.Frame) (committed : Slice (alloc.vec.Vec field.Fp))
  (offs : Slice (alloc.vec.Vec field.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fp)))
  := do
  let i := Slice.len offs
  let v := alloc.vec.Vec.with_capacity (alloc.vec.Vec field.Fp) i
  let polys ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      field.Fp.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len offs
  proof.witness_polys_loop { start := 0#usize, «end» := i1 } fr committed offs
    polys

/-- [glaze_proof::proof::argue]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.argue
  (su : proof.Setup) (st : relation.Statement) (sys : lppc.System)
  (w : Slice (alloc.vec.Vec field.Fp)) (block : proof.BlockState)
  (own : proof.BlockState) (seed : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)))
      own.mask
  let s := alloc.vec.Vec.deref v
  let v1 ← relation.Layout.post_places su.layout
  let s1 := alloc.vec.Vec.deref v1
  let post ← proof.masked w s s1
  let s2 := alloc.vec.Vec.deref post
  ct.open_slice field.Fp.Insts.CoreMarkerCopy s2
  let s3 ← lift (Array.to_slice block.batch.root)
  ct.open_slice core.marker.CopyU8 s3
  let s4 := alloc.vec.Vec.deref block.batch.test
  ct.open_slice field.Fp.Insts.CoreMarkerCopy s4
  let s5 := alloc.vec.Vec.deref post
  let offs ← proof.offsets su st.opened s5
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)))
      own.polys
  let s6 := alloc.vec.Vec.deref v2
  let s7 := alloc.vec.Vec.deref offs
  let polys ← proof.witness_polys su.frame s6 s7
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)))
      own.polys
  let i ← su.layout.rows + su.p.rho
  let m1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      (alloc.vec.Vec field.Fp)) v3 { start := su.layout.rows, «end» := i }
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes)))
      own.polys
  let i1 ← su.layout.rows + su.p.rho
  let m2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (alloc.vec.Vec field.Fp)) v4 { start := i1 }
  let s8 := alloc.vec.Vec.deref block.batch.test
  let s9 := alloc.vec.Vec.deref post
  let t ← proof.opening su.p st block.batch.root s8 s9
  let s10 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        99#u8, 111#u8, 109#u8, 98#u8, 105#u8, 110#u8, 97#u8, 116#u8, 105#u8,
        111#u8, 110#u8
        ]))
  let s11 ← hash.Transcript.stream t s10
  let i2 ← lppc.System.challenges sys
  let (gamma, _) ← hash.sample_rows s11 su.p.rho i2
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket field.Fp.Insts.ZeroizeDefaultIsZeroes))) polys
  let s12 := alloc.vec.Vec.deref v5
  let s13 := alloc.vec.Vec.deref gamma
  let (q1, q2) ← lppc.prove sys su.frame s12 m1 m2 s13
  let s14 := alloc.vec.Vec.deref q1
  proof.open_rows s14
  let s15 := alloc.vec.Vec.deref q2
  proof.open_rows s15
  let s16 := alloc.vec.Vec.deref q1
  let t1 ← proof.absorb_q t s16
  let s17 := alloc.vec.Vec.deref q2
  let t2 ← proof.absorb_q t1 s17
  let s18 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 111#u8, 105#u8, 110#u8, 116#u8, 115#u8 ]))
  let s19 ← hash.Transcript.stream t2 s18
  let (points, _) ← proof.draw_points s19 su.p.lp
  let s20 := alloc.vec.Vec.deref points
  let (v6, vbar) ← pcs.Batch.evals own.batch su.shape s20
  let s21 := alloc.vec.Vec.deref v6
  ct.open_slice field.Fp.Insts.CoreMarkerCopy s21
  let s22 := alloc.vec.Vec.deref vbar
  ct.open_slice field.Fp.Insts.CoreMarkerCopy s22
  let s23 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        101#u8, 118#u8, 97#u8, 108#u8, 117#u8, 97#u8, 116#u8, 105#u8, 111#u8,
        110#u8, 115#u8
        ]))
  let s24 := alloc.vec.Vec.deref v6
  let t3 ← hash.Transcript.absorb_fps t2 s23 s24
  let s25 ←
    lift (Array.to_slice
      (Array.make 18#usize [
        109#u8, 97#u8, 115#u8, 107#u8, 101#u8, 100#u8, 32#u8, 101#u8, 118#u8,
        97#u8, 108#u8, 117#u8, 97#u8, 116#u8, 105#u8, 111#u8, 110#u8, 115#u8
        ]))
  let s26 := alloc.vec.Vec.deref vbar
  let t4 ← hash.Transcript.absorb_fps t3 s25 s26
  let s27 ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8, 47#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8
        ]))
  let start ← mldsa.keccak.Xof.labelled s27
  let start1 ← mldsa.keccak.Xof.absorb_string start st.block_context
  let a ← lift (core.num.U64.to_le_bytes st.attempt)
  let s28 ← lift (Array.to_slice a)
  let start2 ← mldsa.keccak.Xof.absorb_string start1 s28
  let s29 ← lift (Array.to_slice seed)
  let start3 ← mldsa.keccak.Xof.absorb_string start2 s29
  let drawn := Array.repeat 8#usize 0#u8
  let s30 ← mldsa.keccak.Xof.finish start3
  let (s31, to_slice_mut_back) ← lift (Array.to_slice_mut drawn)
  let (_, s32) ← mldsa.keccak.Stream.squeeze s30 s31
  let drawn1 := to_slice_mut_back s32
  let i3 ← lift (core.num.U64.from_le_bytes drawn1)
  let i4 ← i3 >>> 1#i32
  let i5 ← ct.open core.marker.CopyU64 i4
  let nonce ← proof.grind t4 i5 su.p.grind
  let s33 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 110#u8, 111#u8, 110#u8, 99#u8, 101#u8 ]))
  let t5 ← hash.Transcript.absorb_number t4 s33 nonce
  let s34 ←
    lift (Array.to_slice
      (Array.make 9#usize [
        112#u8, 111#u8, 115#u8, 105#u8, 116#u8, 105#u8, 111#u8, 110#u8, 115#u8
        ]))
  let s35 ← hash.Transcript.stream t5 s34
  let (positions, _) ← proof.draw_positions s35 su.p.queries su.p.log_n
  let s36 := alloc.vec.Vec.deref positions
  let h ← proof.Setup.hashers su st.block_context
  let (cols, salts, nodes) ← pcs.Batch.open block.batch su.shape s36 h
  let v7 ←
    alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone block.batch.test
  proof.encode su
    {
      root := block.batch.root,
      test := v7,
      post,
      q1,
      q2,
      v := v6,
      vbar,
      nonce,
      cols,
      salts,
      nodes
    }

/-- [glaze_proof::proof::links_differ]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.links_differ_loop.body
  (links : Array field.Fp 4#usize) (challenge : Array field.Fp 4#usize)
  (pre : relation.Pre) (iter : core.ops.range.Range Std.Usize)
  (differs : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differs)
  | some j =>
    let f ← Array.index_usize links j
    let f1 ← Array.index_usize pre.mu j
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let f3 ← Array.index_usize challenge j
    let f4 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 pre.e
    let f5 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f4
    let i ← field.Fp.to_u64 f5
    let differs1 ← lift (differs ||| i)
    ok (cont (iter1, differs1))

/-- [glaze_proof::proof::links_differ]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.links_differ_loop
  (iter : core.ops.range.Range Std.Usize) (links : Array field.Fp 4#usize)
  (challenge : Array field.Fp 4#usize) (pre : relation.Pre) (differs : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, differs1) => proof.links_differ_loop.body links challenge pre
      iter1 differs1)
    (iter, differs)

/-- [glaze_proof::proof::links_differ]:
    Source: 'glaze/proof/src/proof.rs' -/
@[reducible]
def _root_.glaze_proof.proof.links_differ
  (links : Array field.Fp 4#usize) (challenge : Array field.Fp 4#usize)
  (pre : relation.Pre) :
  Result Std.U64
  := do
  proof.links_differ_loop { start := 0#usize, «end» := 4#usize } links
    challenge pre 0#u64

/-- [glaze_proof::proof::block_differs]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.block_differs_loop.body
  (block : Array Std.U8 64#usize) (digest : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (differs : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differs)
  | some i =>
    let i1 ← Array.index_usize block i
    let i2 ← Array.index_usize digest i
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← lift (UScalar.cast .U64 i3)
    let differs1 ← lift (differs ||| i4)
    ok (cont (iter1, differs1))

/-- [glaze_proof::proof::block_differs]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.block_differs_loop
  (iter : core.ops.range.Range Std.Usize) (block : Array Std.U8 64#usize)
  (digest : Array Std.U8 64#usize) (differs : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, differs1) => proof.block_differs_loop.body block digest iter1
      differs1)
    (iter, differs)

/-- [glaze_proof::proof::block_differs]:
    Source: 'glaze/proof/src/proof.rs' -/
@[reducible]
def _root_.glaze_proof.proof.block_differs
  (block : Array Std.U8 64#usize) (digest : Array Std.U8 64#usize)
  (n : Std.Usize) :
  Result Std.U64
  := do
  proof.block_differs_loop { start := 0#usize, «end» := n } block digest 0#u64

/-- [glaze_proof::proof::leaf_differs]: loop body 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.proof.leaf_differs_loop.body
  (places : Slice (Std.Usize × Std.Usize)) (opened : Slice field.Fp)
  (entries : Slice field.Fp) (mask : Slice (alloc.vec.Vec field.Fp))
  (iter : core.ops.range.Range Std.Usize) (differs : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differs)
  | some i =>
    let (r, _) ← Slice.index_usize places i
    let (_, c) ← Slice.index_usize places i
    let f ← Slice.index_usize opened i
    let f1 ← Slice.index_usize entries i
    let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let v ← Slice.index_usize mask r
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v c
    let f4 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f3
    let i1 ← field.Fp.to_u64 f4
    let differs1 ← lift (differs ||| i1)
    ok (cont (iter1, differs1))

/-- [glaze_proof::proof::leaf_differs]: loop 0:
    Source: 'glaze/proof/src/proof.rs' -/
@[rust_loop]
def _root_.glaze_proof.proof.leaf_differs_loop
  (iter : core.ops.range.Range Std.Usize)
  (places : Slice (Std.Usize × Std.Usize)) (opened : Slice field.Fp)
  (entries : Slice field.Fp) (mask : Slice (alloc.vec.Vec field.Fp))
  (differs : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, differs1) => proof.leaf_differs_loop.body places opened
      entries mask iter1 differs1)
    (iter, differs)

/-- [glaze_proof::proof::leaf_differs]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.leaf_differs
  (places : Slice (Std.Usize × Std.Usize)) (opened : Slice field.Fp)
  (entries : Slice field.Fp) (mask : Slice (alloc.vec.Vec field.Fp)) :
  Result Std.U64
  := do
  let i := Slice.len places
  proof.leaf_differs_loop { start := 0#usize, «end» := i } places opened
    entries mask 0#u64

/-- [glaze_proof::proof::prove_honest]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.prove_honest
  (su : proof.Setup) (st : relation.Statement) (pre : relation.Pre)
  (radius : Std.U32) (block_seed : Array Std.U8 32#usize)
  (seed : Array Std.U8 32#usize) (cap : Option (Slice Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) proof.Fail)
  := do
  let b ← proof.well_formed st
  if b
  then
    match cap with
    | none =>
      let r ← proof.block_state su st.block_context block_seed pre.kappa none
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← relation.Pre.entries pre
        let r2 ←
          core.result.Result.map_err
            P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail r1
            (proof.Fail.Unfit.constructor)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let v ← relation.Layout.leaf_places su.layout
          let s := alloc.vec.Vec.deref v
          let v1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              field.Fp.Insts.ZeroizeDefaultIsZeroes)) val1
          let s1 := alloc.vec.Vec.deref v1
          let v2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              field.Fp.Insts.ZeroizeDefaultIsZeroes))) val.mask
          let s2 := alloc.vec.Vec.deref v2
          let i ← proof.leaf_differs s st.opened s1 s2
          let i1 ← proof.block_differs st.block val.digest su.p.hash_bytes
          let i2 ← lift (i ||| i1)
          let i3 ← proof.links_differ st.links st.link_challenge pre
          let differs ← lift (i2 ||| i3)
          let b1 ← ct.open core.core.marker.CopyBool (differs != 0#u64)
          if b1
          then ok (core.result.Result.Err proof.Fail.Leaf)
          else
            let r3 ← relation.witness su.layout st pre radius
            let r4 ←
              core.result.Result.map_err
                P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail r3
                (proof.Fail.Unfit.constructor)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let sys ← relation.system su.layout st
              let v3 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  field.Fp.Insts.ZeroizeDefaultIsZeroes))) val2
              let s3 := alloc.vec.Vec.deref v3
              let v4 ← proof.argue su st sys s3 val val seed
              ok (core.result.Result.Ok v4)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame proof.Fail)
                residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame proof.Fail) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame proof.Fail) residual
    | some b1 =>
      let o ← proof.read_cap su b1
      let r ← core.option.Option.ok_or o proof.Fail.Malformed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ←
          proof.block_state su st.block_context block_seed pre.kappa (some val)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r2 ← relation.Pre.entries pre
          let r3 ←
            core.result.Result.map_err
              P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail r2
              (proof.Fail.Unfit.constructor)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let v ← relation.Layout.leaf_places su.layout
            let s := alloc.vec.Vec.deref v
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                field.Fp.Insts.ZeroizeDefaultIsZeroes)) val2
            let s1 := alloc.vec.Vec.deref v1
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                field.Fp.Insts.ZeroizeDefaultIsZeroes))) val1.mask
            let s2 := alloc.vec.Vec.deref v2
            let i ← proof.leaf_differs s st.opened s1 s2
            let i1 ← proof.block_differs st.block val1.digest su.p.hash_bytes
            let i2 ← lift (i ||| i1)
            let i3 ← proof.links_differ st.links st.link_challenge pre
            let differs ← lift (i2 ||| i3)
            let b2 ← ct.open core.core.marker.CopyBool (differs != 0#u64)
            if b2
            then ok (core.result.Result.Err proof.Fail.Leaf)
            else
              let r4 ← relation.witness su.layout st pre radius
              let r5 ←
                core.result.Result.map_err
                  P.Insts.CoreOpsFunctionFnOnceTupleUnfitFail r4
                  (proof.Fail.Unfit.constructor)
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf3 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let sys ← relation.system su.layout st
                let v3 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket
                    field.Fp.Insts.ZeroizeDefaultIsZeroes))) val3
                let s3 := alloc.vec.Vec.deref v3
                let v4 ← proof.argue su st sys s3 val1 val1 seed
                ok (core.result.Result.Ok v4)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame proof.Fail)
                  residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame proof.Fail)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame proof.Fail) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame proof.Fail) residual
  else ok (core.result.Result.Err proof.Fail.Malformed)

/-- [glaze_proof::proof::proving]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.proving
  (p : params.Params) (st : relation.Statement) (pre : relation.Pre)
  (radius : Std.U32) (block_seed : Array Std.U8 32#usize)
  (seed : Array Std.U8 32#usize) (cap : Option (Slice Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) proof.Fail)
  := do
  let r ← proof.setup p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    proof.prove_honest val st pre radius block_seed seed cap
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U8) (core.convert.FromSame proof.Fail) residual

/-- [glaze_proof::proof::prove]:
    Source: 'glaze/proof/src/proof.rs' -/
def _root_.glaze_proof.proof.prove_body
  (p : params.Params) (st : relation.Statement) (pre : relation.Pre)
  (radius : Std.U32) (block_seed : Array Std.U8 32#usize)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) proof.Fail)
  := do
  let z ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) radius
  let i ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) z
  proof.proving p st pre i block_seed seed none

end glaze_proof
