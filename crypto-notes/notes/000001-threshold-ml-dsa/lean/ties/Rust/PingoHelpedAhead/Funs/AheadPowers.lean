-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
import Rust.PingoHelpedAhead.Funs.AheadFold
import Rust.PingoHelpedAhead.Funs.AheadValues
import Rust.PingoHelpedAhead.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::ahead::powers::got]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.got
  (series : Std.Usize) (r : Std.Usize) : Result Std.Usize := do
  if r <= ahead.powers.TOP
  then 32#usize * series
  else ok 32#usize

/-- [glaze_helped::ahead::powers::ROUNDS]
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.powers.ROUNDS : Result Std.Usize := ahead.powers.TOP + 2#usize

/-- [glaze_helped::ahead::powers::sent]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.sent
  (t : Std.Usize) (series : Std.Usize) (r : Std.Usize) : Result Std.Usize := do
  let i ← ahead.powers.ROUNDS
  if r = i
  then let i1 ← t - 1#usize
       32#usize * i1
  else ahead.powers.got series r

/-- [glaze_helped::ahead::powers::toward]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.toward
  (sums : Slice pingo.field.Fe) (last : Bool) (v : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if last
  then
    let i ← v + 1#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        pingo.field.Fe) sums { start := v, «end» := i }
    ahead.values.write s
  else ahead.values.write sums

/-- [glaze_helped::ahead::powers::add_all]: loop body 1:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.add_all_loop0_loop0.body
  (last : Bool) (j : Std.Usize) (values : alloc.vec.Vec pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe)) (Slice pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let (iter2, «at») ←
      if last
      then do
           let i ← if x >= j
                   then x + 1#usize
                   else ok x
           ok (iter1, i)
      else ok (iter1, x)
    let f ← Slice.index_usize sums «at»
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) values x
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f1
    let s ← Slice.update sums «at» f2
    ok (cont (iter2, s))

/-- [glaze_helped::ahead::powers::add_all]: loop 1:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.add_all_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (last : Bool)
  (sums : Slice pingo.field.Fe) (j : Std.Usize)
  (values : alloc.vec.Vec pingo.field.Fe) :
  Result (Slice pingo.field.Fe)
  := do
  loop
    (fun (iter1, sums1) => ahead.powers.add_all_loop0_loop0.body last j values
      iter1 sums1)
    (iter, sums)

/-- [glaze_helped::ahead::powers::add_all]: loop body 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.add_all_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (count : Std.Usize) (last : Bool) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe)) ((core.result.Result Unit pingo.Abort) × (Slice
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), sums))
  | some j =>
    let v ← Slice.index_usize messages j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := «from» }
    let r ← ahead.values.read s count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let sums1 ←
        ahead.powers.add_all_loop0_loop0 { start := 0#usize, «end» := count }
          last sums j val
      ok (cont (iter1, sums1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, sums))

/-- [glaze_helped::ahead::powers::add_all]: loop 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.add_all_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (count : Std.Usize) (last : Bool) (sums : Slice pingo.field.Fe) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe))
  := do
  loop
    (fun (iter1, sums1) => ahead.powers.add_all_loop0.body messages «from»
      count last iter1 sums1)
    (iter, sums)

/-- [glaze_helped::ahead::powers::add_all]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.add_all
  (messages : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (count : Std.Usize) (last : Bool) (sums : Slice pingo.field.Fe) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe))
  := do
  let i := Slice.len messages
  ahead.powers.add_all_loop0 { start := 0#usize, «end» := i } messages «from»
    count last sums

/-- [glaze_helped::ahead::powers::relay]: loop body 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.relay_loop.body
  (last : Bool) (sums : alloc.vec.Vec pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let s := alloc.vec.Vec.deref sums
    let v1 ← ahead.powers.toward s last v
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::powers::relay]: loop 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.relay_loop
  (iter : core.ops.range.Range Std.Usize) (last : Bool)
  (sums : alloc.vec.Vec pingo.field.Fe)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => ahead.powers.relay_loop.body last sums iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::powers::relay]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.relay
  (t : Std.Usize) (series : Std.Usize) (r : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  let i ← ahead.powers.sent t series r
  let count ← i / 32#usize
  let i1 ← ahead.powers.ROUNDS
  let i2 ← lift (UScalar.cast_fromBool .Usize (r = i1))
  let i3 ← count + i2
  let sums ←
    alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone pingo.field.Fe.ZERO
      i3
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
  let (r1, s1) ← ahead.powers.add_all messages «from» count (r = i1) s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) t
    let sums1 := deref_mut_back s1
    let out1 ←
      ahead.powers.relay_loop { start := 0#usize, «end» := t } (r = i1) sums1
        out
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      pingo.Abort) residual

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::verdict]: loop body 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.Powers.verdict_loop.body
  (a : Array Std.U8 64#usize) (d : pingo.params.Derived) (s : Slice Std.Usize)
  (i : Std.Usize) (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (error : pingo.field.Fe) (t : Std.Usize)
  (blinds : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (weight : pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe)) × (alloc.vec.Vec Std.U8))
    ((zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, out))
  | some v =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) blinds
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 v
    let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 error
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f2 ] : Array
        pingo.field.Fe 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let y1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) ret
    let s3 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let v2 ← pingo.names.input a s3
    let s4 := alloc.vec.Vec.deref v2
    let (v3, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) y1
    let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
    let s6 ←
      ahead.values.pad { d, set := s, place := i, seeds := s1, pairs := s2 } t
        (Rust.toStr "pingo/helped-power-verdict") s4 s5
    if v = i
    then
      let v4 := deref_mut_back1 s6
      let y2 := deref_mut_back v4
      ok (cont (iter1, y2, out))
    else
      let v4 := deref_mut_back1 s6
      let y2 := deref_mut_back v4
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          pingo.field.Fe.Insts.ZeroizeZeroize) y2
      let s7 := alloc.vec.Vec.deref v5
      let v6 ← ahead.values.write s7
      let s8 := alloc.vec.Vec.deref v6
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
      ok (cont (iter1, z, out1))

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::verdict]: loop 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.Powers.verdict_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (d : pingo.params.Derived) (s : Slice Std.Usize) (i : Std.Usize)
  (s1 : pingo.seeds.Seeds) (s2 : Slice (Array Std.U8 32#usize))
  (error : pingo.field.Fe) (t : Std.Usize)
  (blinds : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (weight : pingo.field.Fe) (out : alloc.vec.Vec Std.U8) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, z1, out1) => ahead.powers.Powers.verdict_loop.body a d s i s1
      s2 error t blinds weight iter1 z1 out1)
    (iter, z, out)

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::verdict]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.Powers.verdict
  (self : ahead.powers.Powers) (p : pingo.engine.Parts)
  (error : pingo.field.Fe) :
  Result ((alloc.vec.Vec Std.U8) × ahead.powers.Powers)
  := do
  let t := Slice.len p.set
  let s ← lift (Array.to_slice self.g)
  let blinds ← ahead.values.common p (Rust.toStr "pingo/helped-power-blind") s t
  let v ← pingo.seeds.lagrange t
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      v p.place
  let i ← 32#usize * t
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let (z, out1) ←
    ahead.powers.Powers.verdict_loop { start := 0#usize, «end» := t } 
      self.g self.kept p.d p.set p.place p.seeds p.pairs error t blinds weight
      out
  ok (out1, { self with kept := z })

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::send]: loop body 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.Powers.send_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (weight : pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (forms : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some x =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) forms
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v x
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) z
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 x
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f2
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) forms
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v2 x
    let v3 := index_mut_back f3
    let forms1 := deref_mut_back v3
    ok (cont (iter1, forms1))

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::send]: loop 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.Powers.send_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (forms : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (weight : pingo.field.Fe) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, forms1) => ahead.powers.Powers.send_loop.body z weight iter1
      forms1)
    (iter, forms)

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::send]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.Powers.send
  (self : ahead.powers.Powers) (p : pingo.engine.Parts)
  (forms : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result ((alloc.vec.Vec Std.U8) × ahead.powers.Powers)
  := do
  let i := Slice.len p.set
  let v ← pingo.seeds.lagrange i
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      v p.place
  let s ← lift (Array.to_slice (Array.make 1#usize [ self.round ]))
  let «name» ← pingo.names.input self.pid s
  let s1 := alloc.vec.Vec.deref «name»
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      forms
  let i1 := alloc.vec.Vec.len v1
  let z ← ahead.values.common p (Rust.toStr "pingo/helped-power-mask") s1 i1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      forms
  let i2 := alloc.vec.Vec.len v2
  let forms1 ←
    ahead.powers.Powers.send_loop { start := 0#usize, «end» := i2 } z forms
      weight
  let a ← pingo.hash.number self.round
  let s2 ← lift (Array.to_slice a)
  let name1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  let s3 ← lift (Array.to_slice self.g)
  let name2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 name1 s3
  let i3 := Slice.len p.set
  let s4 := alloc.vec.Vec.deref name2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      forms1
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let s6 ← ahead.values.pad p i3 (Rust.toStr "pingo/helped-power-pad") s4 s5
  let v4 := deref_mut_back1 s6
  let forms2 := deref_mut_back v4
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      forms2
  let s7 := alloc.vec.Vec.deref v5
  let v6 ← ahead.values.write s7
  ok (v6, { self with kept := z })

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::sum]: loop body 1:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.Powers.sum_loop0_loop0.body
  (mu : Slice pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (weights : mldsa.keccak.Stream)
  (form : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))) (mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, form))
  | some u =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) form
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v 0#usize
    let (f1, weights1) ← pingo.hash.field weights
    let f2 ← Slice.index_usize mu 1#usize
    let i ← u - 1#usize
    let f3 ← Slice.index_usize mu i
    let f4 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f2 f3
    let f5 ← Slice.index_usize mu 0#usize
    let f6 ← Slice.index_usize mu u
    let f7 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f5 f6
    let f8 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f4 f7
    let f9 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 f8
    let f10 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f9
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) form
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 0#usize
    let v2 := index_mut_back f10
    let form1 := deref_mut_back v2
    ok (cont (iter1, weights1, form1))

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::sum]: loop 1:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.Powers.sum_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : mldsa.keccak.Stream)
  (form : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (mu : Slice pingo.field.Fe) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  loop
    (fun (iter1, weights1, form1) => ahead.powers.Powers.sum_loop0_loop0.body
      mu iter1 weights1 form1)
    (iter, weights, form)

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::sum]: loop body 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.Powers.sum_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (iter : core.ops.range.Range Std.Usize) (weights : mldsa.keccak.Stream)
  (form : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))) (mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (weights, form))
  | some s =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) z
    let i ← ahead.powers.TOP + 1#usize
    let i1 ← i * s
    let i2 ← ahead.powers.TOP + 1#usize
    let i3 ← s + 1#usize
    let i4 ← i2 * i3
    let mu ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        pingo.field.Fe) v { start := i1, «end» := i4 }
    let i5 ← ahead.powers.TOP + 1#usize
    let (weights1, form1) ←
      ahead.powers.Powers.sum_loop0_loop0 { start := 2#usize, «end» := i5 }
        weights form mu
    ok (cont (iter1, weights1, form1))

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::sum]: loop 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.Powers.sum_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (weights : mldsa.keccak.Stream)
  (form : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  loop
    (fun (iter1, weights1, form1) => ahead.powers.Powers.sum_loop0.body z iter1
      weights1 form1)
    (iter, weights, form)

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::sum]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.Powers.sum
  (self : ahead.powers.Powers) (p : pingo.engine.Parts)
  (weights : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.U8) × ahead.powers.Powers × mldsa.keccak.Stream)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ pingo.field.Fe.ZERO ] :
      Array pingo.field.Fe 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let form ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) ret
  let (weights1, form1) ←
    ahead.powers.Powers.sum_loop0 { start := 0#usize, «end» := self.series }
      self.mu weights form
  let (v, self1) ← ahead.powers.Powers.send self p form1
  ok (v, self1, weights1)

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::power]: loop body 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.Powers.power_loop.body
  (i : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (iter : core.ops.range.Range Std.Usize)
  (forms : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some s =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) forms
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) z1
    let i1 ← ahead.powers.TOP + 1#usize
    let i2 ← i1 * s
    let i3 ← i2 + i
    let i4 ← i3 - 1#usize
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i4
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) z
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v2 s
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let v3 ← alloc.vec.Vec.push v f2
    let forms1 := deref_mut_back v3
    ok (cont (iter1, forms1))

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::power]: loop 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.Powers.power_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (forms : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, forms1) => ahead.powers.Powers.power_loop.body i z z1 iter1
      forms1)
    (iter, forms)

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::power]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.Powers.power
  (self : ahead.powers.Powers) (p : pingo.engine.Parts) :
  Result ((alloc.vec.Vec Std.U8) × ahead.powers.Powers)
  := do
  let v := alloc.vec.Vec.with_capacity pingo.field.Fe self.series
  let forms ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v
  let forms1 ←
    ahead.powers.Powers.power_loop { start := 0#usize, «end» := self.series }
      self.round self.z self.mu forms
  ahead.powers.Powers.send self p forms1

/-- [glaze_helped::ahead::powers::chain]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.chain
  (r : Std.Usize) (before : Array Std.U8 64#usize) (reply : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × mldsa.keccak.Stream)
  := do
  let a ← pingo.hash.number r
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice before)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, reply ]))
  let s3 ← pingo.hash.xof (Rust.toStr "pingo/helped-power-chain") s2
  let g := Array.repeat 64#usize 0#u8
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut g)
  let (s5, s6) ← mldsa.keccak.Stream.squeeze s3 s4
  let g1 := to_slice_mut_back s6
  ok (g1, s5)

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::step]: loop body 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.Powers.step_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) (r : Std.Usize)
  (e : alloc.vec.Vec pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z1)
  | some s =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) e s
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) z
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v s
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) z1
    let i ← ahead.powers.TOP + 1#usize
    let i1 ← i * s
    let i2 ← i1 + r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i2
    let v2 := index_mut_back f2
    let z2 := deref_mut_back v2
    ok (cont (iter1, z2))

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::step]: loop 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.Powers.step_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) (r : Std.Usize)
  (e : alloc.vec.Vec pingo.field.Fe) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, z2) => ahead.powers.Powers.step_loop.body z1 r e iter1 z2)
    (iter, z)

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::step]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.Powers.step
  (self : ahead.powers.Powers) (p : pingo.engine.Parts) (reply : Slice Std.U8)
  :
  Result (core.result.Result ahead.powers.Next pingo.Abort)
  := do
  let i ← ahead.powers.got self.series self.round
  let i1 ← i / 32#usize
  let r ← ahead.values.read reply i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ← ahead.powers.ROUNDS
    if self.round = i2
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) val 0#usize
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize
          pingo.field.Fe.Insts.ZeroizeZeroize) self.kept
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) v 0#usize
      let f2 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f1
      let left ← pingo.field.Fe.words f2
      let i3 ← Array.index_usize left 0#usize
      let i4 ← Array.index_usize left 1#usize
      let i5 ← lift (i3 ||| i4)
      let i6 ← Array.index_usize left 2#usize
      let i7 ← lift (i5 ||| i6)
      let i8 ← Array.index_usize left 3#usize
      let i9 ← lift (i7 ||| i8)
      let i10 ← core.hint.black_box i9
      let wrong ← ct.open core.core.marker.CopyBool (i10 != 0#u64)
      if wrong
      then ok (core.result.Result.Err pingo.Abort.Test)
      else
        let (z, _) ←
          core.mem.take (zeroize.Zeroizing.Insts.CoreDefaultDefault
            (alloc.vec.Vec.Insts.CoreDefaultDefault pingo.field.Fe)
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            pingo.field.Fe.Insts.ZeroizeZeroize)) self.mu
        ok (core.result.Result.Ok (ahead.powers.Next.Pass z))
    else
      let (g, weights) ← ahead.powers.chain self.round self.g reply
      let i3 ← self.round + 1#usize
      if self.round > ahead.powers.TOP
      then
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            pingo.field.Fe) val 0#usize
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize
            pingo.field.Fe.Insts.ZeroizeZeroize) self.kept
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            pingo.field.Fe) v 0#usize
        let f2 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f1
        let (out, self1) ←
          ahead.powers.Powers.verdict { self with round := i3, g } p f2
        ok (core.result.Result.Ok (ahead.powers.Next.Send self1 out))
      else
        let z ←
          ahead.powers.Powers.step_loop
            { start := 0#usize, «end» := self.series } self.mu self.kept
            self.round val
        if self.round < ahead.powers.TOP
        then
          let (out, self1) ←
            ahead.powers.Powers.power { self with round := i3, g, mu := z } p
          ok (core.result.Result.Ok (ahead.powers.Next.Send self1 out))
        else
          let (out, self1, _) ←
            ahead.powers.Powers.sum { self with round := i3, g, mu := z } p
              weights
          ok (core.result.Result.Ok (ahead.powers.Next.Send self1 out))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ahead.powers.Next (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::start]: loop body 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.powers.Powers.start_loop.body
  (lambda : pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (mu : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mu)
  | some s =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) mu
    let i ← ahead.powers.TOP + 1#usize
    let i1 ← i * s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i1
    let v1 := index_mut_back lambda
    let mu1 := deref_mut_back v1
    ok (cont (iter1, mu1))

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::start]: loop 0:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.powers.Powers.start_loop
  (iter : core.ops.range.Range Std.Usize) (lambda : pingo.field.Fe)
  (mu : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, mu1) => ahead.powers.Powers.start_loop.body lambda iter1 mu1)
    (iter, mu)

/-- [glaze_helped::ahead::powers::{glaze_helped::ahead::powers::Powers}::start]:
    Source: 'glaze/helped/src/ahead/powers.rs' -/
def _root_.glaze_helped.ahead.powers.Powers.start
  (p : pingo.engine.Parts) (pid : Array Std.U8 64#usize)
  (lambda : pingo.field.Fe)
  (z : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ahead.powers.Powers × (alloc.vec.Vec Std.U8))
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      z
  let series := alloc.vec.Vec.len v
  let i ← ahead.powers.TOP + 1#usize
  let i1 ← i * series
  let v1 ←
    alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone pingo.field.Fe.ZERO
      i1
  let mu ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v1
  let mu1 ←
    ahead.powers.Powers.start_loop { start := 0#usize, «end» := series } lambda
      mu
  let kept ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) (alloc.vec.Vec.new pingo.field.Fe)
  let (out, e) ←
    ahead.powers.Powers.power
      { pid, series, round := 1#usize, g := pid, z, mu := mu1, kept } p
  ok (e, out)

end glaze_helped
