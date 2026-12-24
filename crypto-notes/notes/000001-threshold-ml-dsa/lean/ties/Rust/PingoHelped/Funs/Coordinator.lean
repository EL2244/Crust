-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelped.Types
import Rust.PingoHelped.Ext
import Rust.Pingo.Models
import Rust.PingoHelped.Funs.Key
import Rust.PingoHelped.Funs.Names
import Rust.PingoHelped.Funs.Relay
import Rust.PingoHelped.Funs.Rows
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::coordinator::lengths]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.lengths_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some i =>
    let v ← Slice.index_usize replies i
    let i1 := alloc.vec.Vec.len v
    ok (cont (iter1, fine && (i1 = len)))

/-- [glaze_helped::coordinator::lengths]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.lengths_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => coordinator.lengths_loop.body replies len iter1
      fine1)
    (iter, fine)

/-- [glaze_helped::coordinator::lengths]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.lengths
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (len : Std.Usize) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let i := Slice.len replies
  let i1 := Slice.len replies
  let fine ←
    coordinator.lengths_loop { start := 0#usize, «end» := i1 } replies len (i =
      count)
  if fine
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err pingo.Abort.Malformed)

/-- [glaze_helped::coordinator::coefficients]: loop body 2:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.coefficients_loop0_loop0_loop0.body
  (l : Std.Usize)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (basis : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec pingo.field.Fe)) (alloc.vec.Vec
    pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done basis)
  | some i =>
    let i1 ← i - 1#usize
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) basis i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) basis i
    let i2 ← lift (UScalar.cast .U64 l)
    let i3 ← i2 + 1#u64
    let f2 ← pingo.field.Fe.small i3
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 f2
    let f4 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f f3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) basis i
    let basis1 := index_mut_back f4
    ok (cont (iter1, basis1))

/-- [glaze_helped::coordinator::coefficients]: loop 2:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.coefficients_loop0_loop0_loop0
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (basis : alloc.vec.Vec pingo.field.Fe) (l : Std.Usize) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, basis1) => coordinator.coefficients_loop0_loop0_loop0.body l
      iter1 basis1)
    (iter, basis)

/-- [glaze_helped::coordinator::coefficients]: loop body 1:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.coefficients_loop0_loop0.body
  (n : Std.Usize) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (basis : alloc.vec.Vec pingo.field.Fe) (below : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe) × pingo.field.Fe) ((alloc.vec.Vec pingo.field.Fe) ×
    pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (basis, below))
  | some l =>
    if l != j
    then
      let iter2 ←
        core.iter.traits.iterator.Iterator.rev.trait_default
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
          (core.ops.range.Range.Insts.DoubleEndedIterator
          core.iter.range.StepUsize) { start := 1#usize, «end» := n }
      let basis1 ← coordinator.coefficients_loop0_loop0_loop0 iter2 basis l
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) basis1 0#usize
      let i ← lift (UScalar.cast .U64 l)
      let i1 ← i + 1#u64
      let f1 ← pingo.field.Fe.small i1
      let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
      let f3 ← pingo.field.Fe.Insts.CoreOpsArithNegFe.neg f2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) basis1 0#usize
      let i2 ← lift (UScalar.hcast .I128 j)
      let i3 ← lift (UScalar.hcast .I128 l)
      let i4 ← i2 - i3
      let f4 ← pingo.field.Fe.signed i4
      let below1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul below f4
      let basis2 := index_mut_back f3
      ok (cont (iter1, basis2, below1))
    else ok (cont (iter1, basis, below))

/-- [glaze_helped::coordinator::coefficients]: loop 1:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.coefficients_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (j : Std.Usize)
  (basis : alloc.vec.Vec pingo.field.Fe) (below : pingo.field.Fe) :
  Result ((alloc.vec.Vec pingo.field.Fe) × pingo.field.Fe)
  := do
  loop
    (fun (iter1, basis1, below1) => coordinator.coefficients_loop0_loop0.body n
      j iter1 basis1 below1)
    (iter, basis, below)

/-- [glaze_helped::coordinator::coefficients]: loop body 3:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.coefficients_loop0_loop1.body
  (basis : alloc.vec.Vec pingo.field.Fe) (weight : pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pingo.field.Fe)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) basis i
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul weight f1
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out i
    let out1 := index_mut_back f3
    ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::coefficients]: loop 3:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.coefficients_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pingo.field.Fe)
  (basis : alloc.vec.Vec pingo.field.Fe) (weight : pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => coordinator.coefficients_loop0_loop1.body basis
      weight iter1 out1)
    (iter, out)

/-- [glaze_helped::coordinator::coefficients]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.coefficients_loop0.body
  (values : Slice pingo.field.Fe) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pingo.field.Fe)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let basis ←
      alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone
        pingo.field.Fe.ZERO n
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) basis 0#usize
    let basis1 := index_mut_back pingo.field.Fe.ONE
    let (basis2, below) ←
      coordinator.coefficients_loop0_loop0 { start := 0#usize, «end» := n } n j
        basis1 pingo.field.Fe.ONE
    let f ← Slice.index_usize values j
    let f1 ← pingo.field.Fe.inverse below
    let weight ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let out1 ←
      coordinator.coefficients_loop0_loop1 { start := 0#usize, «end» := n } out
        basis2 weight
    ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::coefficients]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.coefficients_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice pingo.field.Fe)
  (n : Std.Usize) (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => coordinator.coefficients_loop0.body values n iter1
      out1)
    (iter, out)

/-- [glaze_helped::coordinator::coefficients]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.coefficients
  (values : Slice pingo.field.Fe) : Result (alloc.vec.Vec pingo.field.Fe) := do
  let n := Slice.len values
  let out ←
    alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone pingo.field.Fe.ZERO
      n
  coordinator.coefficients_loop0 { start := 0#usize, «end» := n } values n out

/-- [glaze_helped::coordinator::add_parts]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.add_parts_loop.body
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (keys : Slice pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (Slice pingo.field.Fe)) ((core.result.Result Unit pingo.Abort) ×
    pingo.wire.Reader × (Slice pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), r, keys))
  | some m =>
    let f ← Slice.index_usize keys m
    let (r1, r2) ← pingo.wire.Reader.field r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let f1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f val
      let s ← Slice.update keys m f1
      ok (cont (iter1, r2, s))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, r2, keys))

/-- [glaze_helped::coordinator::add_parts]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.add_parts_loop
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (keys : Slice pingo.field.Fe) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    pingo.field.Fe))
  := do
  loop
    (fun (iter1, r1, keys1) => coordinator.add_parts_loop.body iter1 r1 keys1)
    (iter, r, keys)

/-- [glaze_helped::coordinator::add_parts]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.add_parts
  (r : pingo.wire.Reader) (keys : Slice pingo.field.Fe) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    pingo.field.Fe))
  := do
  let i := Slice.len keys
  coordinator.add_parts_loop { start := 0#usize, «end» := i } r keys

/-- [glaze_helped::coordinator::add_response]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.add_response_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), z))
  | some x =>
    let i ← Slice.index_usize values x
    if i >= mldsa.ring.Q
    then ok (done (core.result.Result.Err pingo.Abort.Malformed, z))
    else
      let i1 ← x / 256#usize
      let i2 ← x % 256#usize
      let a ← Slice.index_usize z i1
      let i3 ← Array.index_usize a i2
      let i4 ← Slice.index_usize values x
      let i5 ← mldsa.ring.add i3 i4
      let i6 ← x / 256#usize
      let i7 ← x % 256#usize
      let (a1, index_mut_back) ← Slice.index_mut_usize z i6
      let a2 ← Array.update a1 i7 i5
      let s := index_mut_back a2
      ok (cont (iter1, s))

/-- [glaze_helped::coordinator::add_response]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.add_response_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.U32
    256#usize)))
  := do
  loop
    (fun (iter1, z1) => coordinator.add_response_loop.body values iter1 z1)
    (iter, z)

/-- [glaze_helped::coordinator::add_response]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.add_response
  (values : Slice Std.U32) (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.U32
    256#usize)))
  := do
  let i := Slice.len values
  coordinator.add_response_loop { start := 0#usize, «end» := i } values z

/-- [glaze_helped::coordinator::add_reply]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.add_reply
  (reply : Slice Std.U8) (active : Bool) (keys : Slice pingo.field.Fe)
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe) ×
    (Slice (Array Std.U32 256#usize)))
  := do
  let r ← pingo.wire.Reader.new reply
  let (r1, r2, keys1) ← coordinator.add_parts r keys
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if active
    then
      let i ← pingo.names.RESPONSE
      let (r3, r4) ← pingo.wire.Reader.take r2 i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← 5#usize * 256#usize
        let r5 ← pingo.wire.unpack val 23#u32 i1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s := alloc.vec.Vec.deref val1
          let (r6, z1) ← coordinator.add_response s z
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let r7 ← pingo.wire.Reader.done r4
            ok (r7, keys1, z1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame pingo.Abort) residual
            ok (r7, keys1, z1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame pingo.Abort) residual
          ok (r6, keys1, z)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (r5, keys1, z)
    else let r3 ← pingo.wire.Reader.done r2
         ok (r3, keys1, z)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, keys1, z)

/-- [glaze_helped::coordinator::add_replies]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.add_replies_loop.body
  (g : key.Group) (b : Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (keys : Slice pingo.field.Fe)
  (z : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe) × (Slice (Array Std.U32 256#usize))) ((core.result.Result
    Unit pingo.Abort) × (Slice pingo.field.Fe) × (Slice (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), keys, z))
  | some p =>
    let v ← Slice.index_usize replies p
    let s := alloc.vec.Vec.deref v
    let o1 ← key.Group.slot g b p
    let b1 := core.option.Option.is_some o1
    let (r, keys1, z1) ← coordinator.add_reply s b1 keys z
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, keys1, z1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, keys1, z1))

/-- [glaze_helped::coordinator::add_replies]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.add_replies_loop
  (iter : core.ops.range.Range Std.Usize) (g : key.Group) (b : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (keys : Slice pingo.field.Fe)
  (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe) ×
    (Slice (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, keys1, z1) => coordinator.add_replies_loop.body g b replies
      iter1 keys1 z1)
    (iter, keys, z)

/-- [glaze_helped::coordinator::add_replies]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.add_replies
  (g : key.Group) (b : Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8))
  (keys : Slice pingo.field.Fe) (z : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe) ×
    (Slice (Array Std.U32 256#usize)))
  := do
  let i := Slice.len replies
  coordinator.add_replies_loop { start := 0#usize, «end» := i } g b replies
    keys z

/-- [glaze_helped::coordinator::joined]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.joined_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize parts i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::joined]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.joined_loop.body parts iter1 out1)
    (iter, out)

/-- [glaze_helped::coordinator::joined]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.joined
  (parts : Slice (alloc.vec.Vec Std.U8)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len parts
  coordinator.joined_loop { start := 0#usize, «end» := i } parts
    (alloc.vec.Vec.new Std.U8)

/-- [glaze_helped::coordinator::others]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.others_loop.body
  (parts : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if i != place
    then
      let v ← Slice.index_usize parts i
      let s := alloc.vec.Vec.deref v
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::coordinator::others]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.others_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.others_loop.body parts place iter1 out1)
    (iter, out)

/-- [glaze_helped::coordinator::others]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.others
  (parts : Slice (alloc.vec.Vec Std.U8)) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parts
  coordinator.others_loop { start := 0#usize, «end» := i } parts place
    (alloc.vec.Vec.new Std.U8)

/-- [glaze_helped::coordinator::root_lengths]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.root_lengths_loop.body
  (g : key.Group) (layout : pingo.engine.Layout)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result Unit
    pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok ()))
  | some p =>
    let v ← Slice.index_usize replies p
    let i := alloc.vec.Vec.len v
    let i1 ← names.roots_len g layout p
    if i != i1
    then ok (done (core.result.Result.Err pingo.Abort.Malformed))
    else ok (cont iter1)

/-- [glaze_helped::coordinator::root_lengths]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.root_lengths_loop
  (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (layout : pingo.engine.Layout) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  loop
    (fun iter1 => coordinator.root_lengths_loop.body g layout replies iter1)
    iter

/-- [glaze_helped::coordinator::root_lengths]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.root_lengths
  (g : key.Group) (layout : pingo.engine.Layout)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let i := Slice.len replies
  coordinator.root_lengths_loop { start := 0#usize, «end» := i } g layout
    replies

/-- [glaze_helped::coordinator::first_points]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.first_points_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (core.result.Result (alloc.vec.Vec pingo.field.Fe)
    pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok points))
  | some p =>
    let v ← Slice.index_usize replies p
    let s := alloc.vec.Vec.deref v
    let r ← pingo.wire.Reader.new s
    let (r1, _) ← pingo.wire.Reader.field r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let points1 ← alloc.vec.Vec.push points val
      ok (cont (iter1, points1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec pingo.field.Fe) (core.convert.FromSame pingo.Abort)
          residual
      ok (done r2)

/-- [glaze_helped::coordinator::first_points]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.first_points_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (points : alloc.vec.Vec pingo.field.Fe) :
  Result (core.result.Result (alloc.vec.Vec pingo.field.Fe) pingo.Abort)
  := do
  loop
    (fun (iter1, points1) => coordinator.first_points_loop.body replies iter1
      points1)
    (iter, points)

/-- [glaze_helped::coordinator::first_points]:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[reducible]
def _root_.glaze_helped.coordinator.first_points
  (replies : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec pingo.field.Fe) pingo.Abort)
  := do
  coordinator.first_points_loop { start := 0#usize, «end» := count } replies
    (alloc.vec.Vec.new pingo.field.Fe)

/-- [glaze_helped::coordinator::add_cells]: loop body 1:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.add_cells_loop0_loop0.body
  (cells : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some x =>
    let i ← Slice.index_usize sum x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) cells
        x
    let i2 ← i + i1
    let i3 ← lift (i2 &&& 1023#u32)
    let s ← Slice.update sum x i3
    ok (cont (iter1, s))

/-- [glaze_helped::coordinator::add_cells]: loop 1:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.add_cells_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (cells : alloc.vec.Vec Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => coordinator.add_cells_loop0_loop0.body cells iter1
      sum1)
    (iter, sum)

/-- [glaze_helped::coordinator::add_cells]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.add_cells_loop0.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (cms : alloc.vec.Vec Std.U8)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Slice Std.U32)) ((core.result.Result Unit pingo.Abort) ×
    (alloc.vec.Vec Std.U8) × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), cms, sum))
  | some a =>
    let v ← Slice.index_usize replies a
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := 64#usize }
    let cms1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cms s
    let v1 ← Slice.index_usize replies a
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := 64#usize }
    let i := Slice.len sum
    let r ← pingo.wire.unpack s1 10#u32 i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 := Slice.len sum
      let sum1 ←
        coordinator.add_cells_loop0_loop0 { start := 0#usize, «end» := i1 } sum
          val
      ok (cont (iter1, cms1, sum1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, cms1, sum))

/-- [glaze_helped::coordinator::add_cells]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.add_cells_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (cms : alloc.vec.Vec Std.U8)
  (sum : Slice Std.U32) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8) ×
    (Slice Std.U32))
  := do
  loop
    (fun (iter1, cms1, sum1) => coordinator.add_cells_loop0.body replies iter1
      cms1 sum1)
    (iter, cms, sum)

/-- [glaze_helped::coordinator::add_cells]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.add_cells
  (replies : Slice (alloc.vec.Vec Std.U8)) (cms : alloc.vec.Vec Std.U8)
  (sum : Slice Std.U32) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec Std.U8) ×
    (Slice Std.U32))
  := do
  let i := Slice.len replies
  coordinator.add_cells_loop0 { start := 0#usize, «end» := i } replies cms sum

/-- [glaze_helped::coordinator::told]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.told
  (head : Slice Std.U8) (cells : Slice Std.U8) (approves : Bool)
  (mu : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 head
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out cells
  if approves
  then ok out1
  else
    let s ← lift (Array.to_slice mu)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s

/-- [glaze_helped::coordinator::read_sd]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.read_sd
  (reply : Slice Std.U8) (sds : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec (Array Std.U8
    48#usize)))
  := do
  let r ← pingo.wire.Reader.new reply
  let (r1, r2) ← pingo.wire.Reader.array 48#usize r
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let sds1 ← alloc.vec.Vec.push sds val
    let r3 ← pingo.wire.Reader.done r2
    ok (r3, sds1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, sds)

/-- [glaze_helped::coordinator::read_sds]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.read_sds_loop.body
  (parties : Slice Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (sds : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec
    (Array Std.U8 48#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), sds))
  | some a =>
    let i ← Slice.index_usize parties a
    let v ← Slice.index_usize replies i
    let s := alloc.vec.Vec.deref v
    let (r, sds1) ← coordinator.read_sd s sds
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, sds1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, sds1))

/-- [glaze_helped::coordinator::read_sds]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.read_sds_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (sds : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec (Array Std.U8
    48#usize)))
  := do
  loop
    (fun (iter1, sds1) => coordinator.read_sds_loop.body parties replies iter1
      sds1)
    (iter, sds)

/-- [glaze_helped::coordinator::read_sds]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.read_sds
  (parties : Slice Std.Usize) (replies : Slice (alloc.vec.Vec Std.U8))
  (sds : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec (Array Std.U8
    48#usize)))
  := do
  let i := Slice.len parties
  coordinator.read_sds_loop { start := 0#usize, «end» := i } parties replies
    sds

/-- [glaze_helped::coordinator::lift_covers]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.lift_covers_loop.body
  (ct1 : Array Std.U8 64#usize) (j : Std.Usize) (keepers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (sds : Slice (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (Slice (Array Std.U8 48#usize))) ((core.result.Result Unit pingo.Abort) ×
    pingo.wire.Reader × (Slice (Array Std.U8 48#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), r, sds))
  | some a =>
    let i ← Slice.index_usize keepers a
    let (r1, r2) ← pingo.wire.Reader.take r 32#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (a1, index_mut_back) ← Slice.index_mut_usize sds a
      let a2 ← pingo.names.cover ct1 j i val a1
      let s := index_mut_back a2
      ok (cont (iter1, r2, s))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, r2, sds))

/-- [glaze_helped::coordinator::lift_covers]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.lift_covers_loop
  (iter : core.ops.range.Range Std.Usize) (ct1 : Array Std.U8 64#usize)
  (j : Std.Usize) (keepers : Slice Std.Usize) (r : pingo.wire.Reader)
  (sds : Slice (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (Array Std.U8 48#usize)))
  := do
  loop
    (fun (iter1, r1, sds1) => coordinator.lift_covers_loop.body ct1 j keepers
      iter1 r1 sds1)
    (iter, r, sds)

/-- [glaze_helped::coordinator::lift_covers]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.lift_covers
  (ct1 : Array Std.U8 64#usize) (j : Std.Usize) (keepers : Slice Std.Usize)
  (r : pingo.wire.Reader) (sds : Slice (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (Array Std.U8 48#usize)))
  := do
  let i := Slice.len keepers
  coordinator.lift_covers_loop { start := 0#usize, «end» := i } ct1 j keepers r
    sds

/-- [glaze_helped::coordinator::uncover]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.uncover
  (ct1 : Array Std.U8 64#usize) (j : Std.Usize) (keepers : Slice Std.Usize)
  (reply : Slice Std.U8) (sds : Slice (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.U8
    48#usize)))
  := do
  let r ← pingo.wire.Reader.new reply
  let (r1, r2, sds1) ← coordinator.lift_covers ct1 j keepers r sds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r3 ← pingo.wire.Reader.done r2
    ok (r3, sds1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, sds1)

/-- [glaze_helped::coordinator::uncover_all]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.uncover_all_loop.body
  (ct1 : Array Std.U8 64#usize) (waiting : Std.U64) (keepers : Slice Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (sds : Slice (Array Std.U8 48#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    48#usize))) ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.U8
    48#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), sds))
  | some j =>
    let i ← waiting >>> j
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let v ← Slice.index_usize replies j
      let s := alloc.vec.Vec.deref v
      let (r, sds1) ← coordinator.uncover ct1 j keepers s sds
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, sds1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (done (r1, sds1))
    else ok (cont (iter1, sds))

/-- [glaze_helped::coordinator::uncover_all]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.uncover_all_loop
  (iter : core.ops.range.Range Std.Usize) (ct1 : Array Std.U8 64#usize)
  (waiting : Std.U64) (keepers : Slice Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (sds : Slice (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.U8
    48#usize)))
  := do
  loop
    (fun (iter1, sds1) => coordinator.uncover_all_loop.body ct1 waiting keepers
      replies iter1 sds1)
    (iter, sds)

/-- [glaze_helped::coordinator::uncover_all]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.uncover_all
  (ct1 : Array Std.U8 64#usize) (waiting : Std.U64) (keepers : Slice Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (sds : Slice (Array Std.U8 48#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (Array Std.U8
    48#usize)))
  := do
  let i := Slice.len replies
  coordinator.uncover_all_loop { start := 0#usize, «end» := i } ct1 waiting
    keepers replies sds

/-- [glaze_helped::coordinator::scores_of]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.scores_of_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (scores : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (core.result.Result (alloc.vec.Vec Std.U16) pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok scores))
  | some a =>
    let v ← Slice.index_usize replies a
    let i ← 2#usize * k
    let i1 ← 2#usize * k
    let i2 ← i1 + 2#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i, «end» := i2 }
    let r ← pingo.wire.Reader.new s
    let (r1, _) ← pingo.wire.Reader.score r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let scores1 ← alloc.vec.Vec.push scores val
      ok (cont (iter1, scores1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U16) (core.convert.FromSame pingo.Abort) residual
      ok (done r2)

/-- [glaze_helped::coordinator::scores_of]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.scores_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (scores : alloc.vec.Vec Std.U16) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) pingo.Abort)
  := do
  loop
    (fun (iter1, scores1) => coordinator.scores_of_loop.body replies k iter1
      scores1)
    (iter, scores)

/-- [glaze_helped::coordinator::scores_of]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.scores_of
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U16) pingo.Abort)
  := do
  let i := Slice.len replies
  let scores := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 := Slice.len replies
  coordinator.scores_of_loop { start := 0#usize, «end» := i1 } replies k scores

/-- [glaze_helped::coordinator::add_scores]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.add_scores_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let v ← Slice.index_usize replies a
    let i ← 2#usize * k
    let i1 ← 2#usize * k
    let i2 ← i1 + 2#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i, «end» := i2 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::add_scores]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.add_scores_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.add_scores_loop.body replies k iter1
      out1)
    (iter, out)

/-- [glaze_helped::coordinator::add_scores]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.add_scores
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len replies
  coordinator.add_scores_loop { start := 0#usize, «end» := i } replies k out

/-- [glaze_helped::coordinator::with_proofs]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.with_proofs_loop.body
  (actives : Slice Std.Usize) (place : Std.Usize)
  (proofs : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize actives a
    if place != i
    then
      let v ← Slice.index_usize proofs a
      let s := alloc.vec.Vec.deref v
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::coordinator::with_proofs]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.with_proofs_loop
  (iter : core.ops.range.Range Std.Usize) (actives : Slice Std.Usize)
  (place : Std.Usize) (proofs : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.with_proofs_loop.body actives place
      proofs iter1 out1)
    (iter, out)

/-- [glaze_helped::coordinator::with_proofs]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.with_proofs
  (head : Slice Std.U8) (actives : Slice Std.Usize) (place : Std.Usize)
  (proofs : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 head
  let i := Slice.len actives
  coordinator.with_proofs_loop { start := 0#usize, «end» := i } actives place
    proofs out

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::new]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.new
  (group : alloc.sync.Arc key.Group) (set : Slice Std.Usize)
  (active : Slice Std.Usize) (layout : pingo.engine.Layout) :
  Result (core.result.Result (coordinator.Coordinator × (alloc.vec.Vec Std.U8))
    pingo.Abort)
  := do
  let i ← pingo.params.MOST_ATTEMPTS
  let small : Bool ←
    if layout.blocks < i
    then do
         let i1 ← pingo.params.MOST_ATTEMPTS
         ok (layout.attempts < i1)
    else ok false
  if small
  then
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
    let i1 ← rows.Plan.impl.forms g.plan
    if i1 != 0#u8
    then ok (core.result.Result.Err pingo.Abort.Refused)
    else
      let i2 ← pingo.engine.Layout.count layout
      if i2 = 0#usize
      then ok (core.result.Result.Err pingo.Abort.Refused)
      else
        let i3 ← pingo.engine.Layout.count layout
        let i4 ← pingo.params.MOST_ATTEMPTS
        if i3 > i4
        then ok (core.result.Result.Err pingo.Abort.Refused)
        else
          let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
          let r ← key.Group.places g1 set active
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let request ← names.request set layout active
            let a := Array.repeat 64#usize 0#u8
            let zero := Array.repeat 64#usize 0#u8
            let out ← alloc.vec.CloneVec.clone core.clone.CloneU8 request
            ok (core.result.Result.Ok
              ({
                 group,
                 order := val,
                 request,
                 layout,
                 pid := zero,
                 relay := none,
                 coins :=
                   { masked := (alloc.vec.Vec.new Std.U16), digest := a },
                 lst := zero,
                 tr := zero
               }, out))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (coordinator.Coordinator × (alloc.vec.Vec Std.U8))
              (core.convert.FromSame pingo.Abort) residual
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::order]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.impl.order
  (self : coordinator.Coordinator) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.order)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::actives]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.actives
  (self : coordinator.Coordinator) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  key.Group.actives g b

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::named]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.named
  (self : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.order
  let r ← coordinator.lengths replies i 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let list ← coordinator.joined replies
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let s := alloc.vec.Vec.deref self.request
    let s1 := alloc.vec.Vec.deref list
    let a ← pingo.names.pool g.kid s s1
    ok (core.result.Result.Ok list, { self with pid := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::coins]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.impl.coins
  (self : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.After pingo.Abort) ×
    coordinator.Coordinator)
  := do
  let (o, _) := core.option.Option.take self.relay
  let relay ←
    match o with
    | none =>
      do
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      pingo.engine.Relay.new g.d self.pid self.layout
    | some relay1 => ok relay1
  let (next, relay1) ← pingo.engine.Relay.impl.round relay replies
  let cf ← core.result.Result.Insts.CoreOpsTry.branch next
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | pingo.engine.Replies.All message =>
      ok (core.result.Result.Ok (coordinator.After.Coins message),
        { self with relay := (some relay1) })
    | pingo.engine.Replies.Last messages coins =>
      ok (core.result.Result.Ok (coordinator.After.Roots messages),
        { self with relay := (some relay1), coins })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        coordinator.After (core.convert.FromSame pingo.Abort) residual
    ok (r, { self with relay := (some relay1) })

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::rooted]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.rooted_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let v ← coordinator.others replies p
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::rooted]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.rooted_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.rooted_loop.body replies
      iter1 out1)
    (iter, out)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::rooted]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.rooted
  (self : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × coordinator.Coordinator)
  := do
  let t := alloc.vec.Vec.len self.order
  let i := alloc.vec.Vec.len self.coins.masked
  let i1 ← pingo.engine.Layout.count self.layout
  if i != i1
  then ok (core.result.Result.Err pingo.Abort.Refused, self)
  else
    let i2 := Slice.len replies
    if i2 != t
    then ok (core.result.Result.Err pingo.Abort.Malformed, self)
    else
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let r ← coordinator.root_lengths g self.layout replies
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← pingo.names.list self.pid replies
        let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) t
        let out1 ←
          coordinator.Coordinator.rooted_loop { start := 0#usize, «end» := t }
            replies out
        ok (core.result.Result.Ok out1, { self with lst := a })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
        ok (r1, self)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::tossed]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.tossed_loop.body
  (all : alloc.vec.Vec pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) all i
    let a ← pingo.field.Fe.encode f
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::tossed]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.tossed_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec pingo.field.Fe)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.tossed_loop.body all iter1
      out1)
    (iter, out)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::tossed]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.tossed
  (self : coordinator.Coordinator) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.order
  let r ← coordinator.lengths replies i 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let i1 ← g.d.row.f + 1#usize
    let r1 ← coordinator.first_points replies i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let all ← coordinator.coefficients s
      let i2 := alloc.vec.Vec.len all
      let out ←
        coordinator.Coordinator.tossed_loop { start := 0#usize, «end» := i2 }
          all (alloc.vec.Vec.new Std.U8)
      let s1 := alloc.vec.Vec.deref out
      let a ← pingo.names.turn self.lst self.coins s1
      ok (core.result.Result.Ok out, { self with tr := a })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::commit]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.commit
  (self : coordinator.Coordinator) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← pingo.hash.number b
  let s ← lift (Array.to_slice a)
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::committed]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.committed
  (self : coordinator.Coordinator) (b : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result coordinator.Committed pingo.Abort)
  := do
  if b >= self.layout.blocks
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let i := alloc.vec.Vec.len self.coins.masked
    let i1 ← pingo.engine.Layout.count self.layout
    if i != i1
    then ok (core.result.Result.Err pingo.Abort.Refused)
    else
      let i2 ← pingo.names.CELLS
      let count ← self.layout.attempts * i2
      let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let i3 ← pingo.names.CELL_BYTES
      let i4 ← self.layout.attempts * i3
      let i5 ← 64#usize + i4
      let r ← coordinator.lengths replies g.d.row.active i5
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let sum ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
        let (r1, cms, s1) ←
          coordinator.add_cells replies (alloc.vec.Vec.new Std.U8) s
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let sum1 := deref_mut_back s1
          let s2 := alloc.vec.Vec.deref sum1
          let padded ← pingo.wire.pack s2 10#u32 (alloc.vec.Vec.new Std.U8)
          ok (core.result.Result.Ok { pid := self.pid, b, cms, padded })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Committed (core.convert.FromSame pingo.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Committed (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::owns]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.owns
  (self : coordinator.Coordinator) (block : coordinator.Committed) :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 block.pid
      self.pid
  if b
  then
    if block.b < self.layout.blocks
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err pingo.Abort.Refused)
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::keepers]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.keepers
  (self : coordinator.Coordinator) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let actives ← coordinator.Coordinator.actives self b
  let s := alloc.vec.Vec.deref self.order
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i ← g.d.row.f + 1#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) actives { «end» := i }
  let i1 ← names.group s s1
  let a ← lift (core.num.U64.to_le_bytes i1)
  let s2 ← lift (Array.to_slice a)
  alloc.slice.Slice.to_vec core.clone.CloneU8 s2

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::ask]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.ask_loop.body
  (v : alloc.vec.Vec Std.Usize) (b : Std.Usize) (v1 : alloc.vec.Vec Std.U8)
  (approvers : Std.U64) (mu : Array Std.U8 64#usize) (g : key.Group)
  (sum : Array Std.U8 64#usize) (head : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v p
    let i1 ← approvers >>> i
    let i2 ← lift (i1 &&& 1#u64)
    let o1 ← key.Group.slot g b p
    let b1 := core.option.Option.is_some o1
    if b1
    then
      let s := alloc.vec.Vec.deref head
      let s1 := alloc.vec.Vec.deref v1
      let v2 ← coordinator.told s s1 (i2 = 1#u64) mu
      let out1 ← alloc.vec.Vec.push out v2
      ok (cont (iter1, out1))
    else
      let s := alloc.vec.Vec.deref head
      let s1 ← lift (Array.to_slice sum)
      let v2 ← coordinator.told s s1 (i2 = 1#u64) mu
      let out1 ← alloc.vec.Vec.push out v2
      ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::ask]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.ask_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (b : Std.Usize) (v1 : alloc.vec.Vec Std.U8) (approvers : Std.U64)
  (mu : Array Std.U8 64#usize) (g : key.Group) (sum : Array Std.U8 64#usize)
  (head : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.ask_loop.body v b v1
      approvers mu g sum head iter1 out1)
    (iter, out)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::ask]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.ask
  (self : coordinator.Coordinator) (block : coordinator.Committed)
  (approvers : Std.U64) (mu : Array Std.U8 64#usize) :
  Result (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let s := alloc.vec.Vec.deref block.padded
  let sum ← pingo.names.sum self.pid block.b s
  let a ← pingo.hash.number block.b
  let s1 ← lift (Array.to_slice a)
  let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let a1 ← lift (core.num.U64.to_le_bytes approvers)
  let s2 ← lift (Array.to_slice a1)
  let head1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head s2
  let s3 := alloc.vec.Vec.deref block.cms
  let head2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head1 s3
  let i := alloc.vec.Vec.len self.order
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := alloc.vec.Vec.len self.order
  let out1 ←
    coordinator.Coordinator.ask_loop { start := 0#usize, «end» := i1 }
      self.order block.b block.padded approvers mu g sum head2 out
  let s4 := alloc.vec.Vec.deref block.cms
  let ct1 ← names.content self.tr block.b mu approvers s4 sum
  let a2 := Array.repeat 64#usize 0#u8
  ok
    ({
       block,
       approvers,
       mu,
       ct := ct1,
       sds := (alloc.vec.Vec.new (Array Std.U8 48#usize)),
       call := none,
       view := a2
     }, out1)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::reveal]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.reveal
  (self : coordinator.Coordinator) (block : coordinator.Committed)
  (approvers : Std.U64) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (coordinator.Session × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) pingo.Abort)
  := do
  let r ← coordinator.Coordinator.owns self block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let o ← mldsa.hash.mu g.public.tr ctx msg
    let r1 ← core.option.Option.ok_or o pingo.Abort.Refused
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
      let s := alloc.vec.Vec.deref self.order
      let i ← names.all s
      let b ← rows.Plan.approving g1.plan approvers i
      if b
      then
        let p ← coordinator.Coordinator.ask self block approvers val
        ok (core.result.Result.Ok p)
      else ok (core.result.Result.Err pingo.Abort.Refused)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Session × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::parties]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.parties_loop.body
  (self : coordinator.Coordinator) (actives : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives a
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.order i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::parties]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.parties_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (actives : alloc.vec.Vec Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.parties_loop.body self
      actives iter1 out1)
    (iter, out)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::parties]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.parties
  (self : coordinator.Coordinator) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let actives ← coordinator.Coordinator.actives self b
  let i := alloc.vec.Vec.len actives
  coordinator.Coordinator.parties_loop { start := 0#usize, «end» := i } self
    actives (alloc.vec.Vec.new Std.Usize)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::revealed]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.revealed_loop.body
  (v : alloc.vec.Vec (Array Std.U8 48#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        48#usize)) v a
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::revealed]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.revealed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 48#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.revealed_loop.body v iter1
      out1)
    (iter, out)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::revealed]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.revealed
  (self : coordinator.Coordinator) (s : coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    coordinator.Session)
  := do
  let r ← coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let parties ← coordinator.Coordinator.parties self s.block.b
    let i := Slice.len replies
    if i != g.d.row.n
    then ok (core.result.Result.Err pingo.Abort.Malformed, s)
    else
      let v ← alloc.vec.Vec.clear Global s.sds
      let s1 := alloc.vec.Vec.deref parties
      let (r1, v1) ← coordinator.read_sds s1 replies v
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 := alloc.vec.Vec.deref self.order
        let i1 ← names.all s2
        let i2 ← lift (s.approvers ||| i1)
        let s3 := alloc.vec.Vec.deref parties
        let i3 ← names.all s3
        let i4 ← lift (~~~ i3)
        let waiting ← lift (i2 &&& i4)
        let i5 ← g.d.row.f + 1#usize
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.Usize) parties { «end» := i5 }
        let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
        let (r2, s6) ← coordinator.uncover_all s.ct waiting s4 replies s5
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a ← pingo.hash.number s.block.b
          let s7 ← lift (Array.to_slice a)
          let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
          let v2 := deref_mut_back s6
          let i6 := alloc.vec.Vec.len v2
          let out1 ←
            coordinator.Coordinator.revealed_loop
              { start := 0#usize, «end» := i6 } v2 out
          ok (core.result.Result.Ok out1, { s with sds := v2 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
              residual
          let v2 := deref_mut_back s6
          ok (r3, { s with sds := v2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r2, { s with sds := v1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, s)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::opened]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.opened
  (self : coordinator.Coordinator) (s : coordinator.Session) :
  Result Bool
  := do
  let parties ← coordinator.Coordinator.parties self s.block.b
  let r ← coordinator.Coordinator.owns self s.block
  let b ← core.result.Result.is_ok r
  let whole : Bool ←
    if b
    then
      let i := alloc.vec.Vec.len s.sds
      let i1 := alloc.vec.Vec.len parties
      ok (i = i1)
    else ok false
  if whole
  then
    let s1 := alloc.vec.Vec.deref parties
    let s2 := alloc.vec.Vec.deref s.block.cms
    let s3 := alloc.vec.Vec.deref s.block.padded
    let s4 := alloc.vec.Vec.deref s.sds
    let r1 ← pingo.names.open self.pid s.block.b s1 s2 s3 s4
    core.result.Result.is_ok r1
  else ok false

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::pick]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.pick
  (self : coordinator.Coordinator) (b : Std.Usize) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (core.result.Result (Option glaze.steer.Pick) pingo.Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let r ← coordinator.scores_of replies k
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← b * self.layout.attempts
    let i1 ← i + k
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        self.coins.masked i1
    let s := alloc.vec.Vec.deref val
    let b1 ← pingo.names.passes g.d i2 s
    if b1
    then
      let i3 ← 6#usize * k
      let i4 ← 6#usize * k
      let i5 ← i4 + 6#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.U16
          256#usize)) cells { start := i3, «end» := i5 }
      let o ← pingo.steer.steer g.steering mu s1 g.d.row.active
      ok (core.result.Result.Ok o)
    else ok (core.result.Result.Ok none)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Option glaze.steer.Pick) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::first_pick]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.first_pick_loop.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize)
  (a1 : Array Std.U8 64#usize) (o : Option pingo.engine.Relay)
  (c : pingo.engine.Coins) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (b : Std.Usize) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    (Option (Std.Usize × glaze.steer.Pick)) pingo.Abort))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (core.result.Result.Ok none))
  | some k =>
    let r ←
      coordinator.Coordinator.pick
        {
          group := a,
          order := v,
          request := v1,
          layout := { blocks := i, attempts := i1 },
          pid := a1,
          relay := o,
          coins := c,
          lst := a2,
          tr := a3
        } b mu cells replies k
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none => ok (cont iter1)
      | some pick => ok (done (core.result.Result.Ok (some (k, pick))))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (Std.Usize × glaze.steer.Pick)) (core.convert.FromSame
          pingo.Abort) residual
      ok (done r1)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::first_pick]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.first_pick_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (i1 : Std.Usize) (a1 : Array Std.U8 64#usize) (o : Option pingo.engine.Relay)
  (c : pingo.engine.Coins) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (b : Std.Usize) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (Std.Usize × glaze.steer.Pick))
    pingo.Abort)
  := do
  loop
    (fun iter1 => coordinator.Coordinator.first_pick_loop.body a v v1 i i1 a1 o
      c a2 a3 b mu cells replies iter1)
    iter

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::first_pick]:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[reducible]
def _root_.glaze_helped.coordinator.Coordinator.first_pick
  (self : coordinator.Coordinator) (b : Std.Usize) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result (core.result.Result (Option (Std.Usize × glaze.steer.Pick))
    pingo.Abort)
  := do
  coordinator.Coordinator.first_pick_loop
    { start := «from», «end» := self.layout.attempts } self.group self.order
    self.request self.layout.blocks self.layout.attempts self.pid self.relay
    self.coins self.lst self.tr b mu cells replies

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::scored_from]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.scored_from
  (self : coordinator.Coordinator) (s : coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result ((core.result.Result (Option (Std.Usize × (alloc.vec.Vec Std.U8)))
    pingo.Abort) × coordinator.Session)
  := do
  let r ← coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let i ← 2#usize * self.layout.attempts
    let r1 ← coordinator.lengths replies g.d.row.active i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := alloc.vec.Vec.len s.sds
      if i1 != g.d.row.active
      then ok (core.result.Result.Err pingo.Abort.Refused, s)
      else
        let v ← coordinator.Coordinator.parties self s.block.b
        let s1 := alloc.vec.Vec.deref v
        let s2 := alloc.vec.Vec.deref s.block.cms
        let s3 := alloc.vec.Vec.deref s.block.padded
        let s4 := alloc.vec.Vec.deref s.sds
        let r2 ← pingo.names.open self.pid s.block.b s1 s2 s3 s4
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s5 := alloc.vec.Vec.deref val
          let r3 ←
            coordinator.Coordinator.first_pick self s.block.b s.mu s5 replies
              «from»
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            match val1 with
            | none => ok (core.result.Result.Ok none, s)
            | some p =>
              let (k, pick) := p
              let a ← pingo.hash.number k
              let s6 ← lift (Array.to_slice a)
              let call ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
              let a1 ← pingo.hash.number s.block.b
              let s7 ← lift (Array.to_slice a1)
              let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
              let s8 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
                  pick.c_tilde { «end» := pingo.names.HASH }
              let call1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 call s8
              let call2 ← coordinator.add_scores replies k call1
              let a2 ← pingo.hash.number k
              let s9 ← lift (Array.to_slice a2)
              let out1 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s9
              let out2 ← coordinator.add_scores replies k out1
              ok (core.result.Result.Ok (some (k, out2)),
                { s with call := (some (pick, call2)) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Option (Std.Usize × (alloc.vec.Vec Std.U8)))
                (core.convert.FromSame pingo.Abort) residual
            ok (r4, s)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (Std.Usize × (alloc.vec.Vec Std.U8)))
              (core.convert.FromSame pingo.Abort) residual
          ok (r3, s)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (Std.Usize × (alloc.vec.Vec Std.U8))) (core.convert.FromSame
          pingo.Abort) residual
      ok (r2, s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (Std.Usize × (alloc.vec.Vec Std.U8))) (core.convert.FromSame
        pingo.Abort) residual
    ok (r1, s)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::scored]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.scored
  (self : coordinator.Coordinator) (s : coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (Std.Usize × (alloc.vec.Vec Std.U8)))
    pingo.Abort) × coordinator.Session)
  := do
  coordinator.Coordinator.scored_from self s replies 0#usize

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::passing]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.passing_loop.body
  (count : Std.Usize) (c : pingo.engine.Coins) (c1 : coordinator.Committed)
  (replies : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (i9 : Std.I64) (i10 : Std.U16)
  (i11 : Std.U16) (i12 : Std.U16) (i13 : Std.I128) (i14 : Std.I128)
  (i15 : Std.U32) (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize)
    (core.result.Result Std.Usize pingo.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some k =>
    let r ← coordinator.scores_of replies k
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i16 ← c1.b * count
      let i17 ← i16 + k
      let i18 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
          c.masked i17
      let s := alloc.vec.Vec.deref val
      let b ←
        pingo.names.passes
          {
            row :=
              {
                t := i,
                n := i1,
                f := i2,
                active := i3,
                dev1 := i4,
                dev2 := i5,
                b := i6,
                level := i7,
                chain := i8
              },
            b := i9,
            low := i10,
            high := i11,
            far := i12,
            half := i13,
            tolerance := i14,
            extra := i15
          } i18 s
      let i19 ← lift (UScalar.cast_fromBool .Usize b)
      let out1 ← out + i19
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame pingo.Abort) residual
      ok (done r1)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::passing]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.passing_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (c : pingo.engine.Coins) (c1 : coordinator.Committed)
  (replies : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I64) (i5 : Std.I64)
  (i6 : Std.I64) (i7 : Std.I64) (i8 : Std.Usize) (i9 : Std.I64) (i10 : Std.U16)
  (i11 : Std.U16) (i12 : Std.U16) (i13 : Std.I128) (i14 : Std.I128)
  (i15 : Std.U32) (out : Std.Usize) :
  Result (core.result.Result Std.Usize pingo.Abort)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.passing_loop.body count c c1
      replies i i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 iter1 out1)
    (iter, out)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::passing]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.passing
  (self : coordinator.Coordinator) (s : coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result Std.Usize pingo.Abort)
  := do
  let r ← coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let i ← 2#usize * self.layout.attempts
    let r1 ← coordinator.lengths replies g.d.row.active i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      coordinator.Coordinator.passing_loop
        { start := 0#usize, «end» := self.layout.attempts }
        self.layout.attempts self.coins s.block replies g.d.row.t g.d.row.n
        g.d.row.f g.d.row.active g.d.row.dev1 g.d.row.dev2 g.d.row.b
        g.d.row.level g.d.row.chain g.d.b g.d.low g.d.high g.d.far g.d.half
        g.d.tolerance g.d.extra 0#usize
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::proved]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.proved_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (actives : alloc.vec.Vec Std.Usize)
  (head : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let s := alloc.vec.Vec.deref head
    let s1 := alloc.vec.Vec.deref actives
    let v ← coordinator.with_proofs s s1 p replies
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::proved]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.proved_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (actives : alloc.vec.Vec Std.Usize)
  (head : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.proved_loop.body replies
      actives head iter1 out1)
    (iter, out)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::proved]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.proved
  (self : coordinator.Coordinator) (s : coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × coordinator.Session)
  := do
  let r ← coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let i ← pingo.names.proof_len g.d self.layout
    let r1 ← coordinator.lengths replies g.d.row.active i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match s.call with
      | none => ok (core.result.Result.Err pingo.Abort.Refused, s)
      | some p =>
        let (_, call) := p
        let actives ← coordinator.Coordinator.actives self s.block.b
        let a ← pingo.hash.number s.block.b
        let s1 ← lift (Array.to_slice a)
        let head ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let s2 := alloc.vec.Vec.deref call
        let head1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head s2
        let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) g.d.row.t
        let out1 ←
          coordinator.Coordinator.proved_loop
            { start := 0#usize, «end» := g.d.row.t } replies actives head1 out
        let s3 := alloc.vec.Vec.deref call
        let (a1, _) ← pingo.names.view s.ct s3 replies
        ok (core.result.Result.Ok out1, { s with view := a1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
      ok (r2, s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        pingo.Abort) residual
    ok (r1, s)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::answered]: loop body 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.answered_loop0.body
  (v : alloc.vec.Vec Std.Usize) (a : Array Std.U8 64#usize)
  (keys : alloc.vec.Vec pingo.field.Fe) (actives : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        actives m
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) keys m
    let s ← pingo.names.lock a i1 f
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut z)
    let (_, s2) ← pingo.names.shift s false s1
    let z1 := deref_mut_back s2
    ok (cont (iter1, z1))

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::answered]: loop 0:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.answered_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 64#usize) (keys : alloc.vec.Vec pingo.field.Fe)
  (z : alloc.vec.Vec (Array Std.U32 256#usize))
  (actives : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, z1) => coordinator.Coordinator.answered_loop0.body v a keys
      actives iter1 z1)
    (iter, z)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::answered]: loop body 2:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.answered_loop1_loop0.body
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) sum l
    let i1 ← Array.index_usize a i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) z l
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← i1 + i3
    let i5 ← core.num.I64.rem_euclid i4 pingo.params.Q
    let i6 ← lift (IScalar.hcast .U32 i5)
    let i7 ← mldsa.ring.centre i6
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) sum l
    let i8 ← lift (IScalar.cast .I64 i7)
    let a3 ← Array.update a2 i i8
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::answered]: loop 2:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.answered_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize))
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sum1) => coordinator.Coordinator.answered_loop1_loop0.body z l
      iter1 sum1)
    (iter, sum)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::answered]: loop body 1:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.coordinator.Coordinator.answered_loop1.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.U32 256#usize))
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) z l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v l
    let a2 ← mldsa.ring.multiply c a1
    let a3 ← mldsa.ring.sub_assign a a2
    let z1 := index_mut_back a3
    let sum1 ←
      coordinator.Coordinator.answered_loop1_loop0
        { start := 0#usize, «end» := 256#usize } z1 sum l
    ok (cont (iter1, z1, sum1))

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::answered]: loop 1:
    Source: 'glaze/helped/src/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.coordinator.Coordinator.answered_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (z : alloc.vec.Vec (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (sum : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, z1, sum1) => coordinator.Coordinator.answered_loop1.body v c
      iter1 z1 sum1)
    (iter, z, sum)

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Coordinator}::answered]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Coordinator.answered
  (self : coordinator.Coordinator) (s : coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) pingo.Abort)
  := do
  let r ← coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    match s.call with
    | none => ok (core.result.Result.Err pingo.Abort.Refused)
    | some p =>
      let (pick, _) := p
      let i := Slice.len replies
      if i != g.d.row.t
      then ok (core.result.Result.Err pingo.Abort.Malformed)
      else
        let i1 ← g.d.row.f + 1#usize
        let keys ←
          alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone
            pingo.field.Fe.ZERO i1
        let a := Array.repeat 256#usize 0#u32
        let z ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a 5#usize
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keys)
        let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut z)
        let (r1, s3, s4) ← coordinator.add_replies g s.block.b replies s1 s2
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let actives ← coordinator.Coordinator.actives self s.block.b
          let keys1 := deref_mut_back s3
          let i2 := alloc.vec.Vec.len keys1
          let z1 := deref_mut_back1 s4
          let z2 ←
            coordinator.Coordinator.answered_loop0
              { start := 0#usize, «end» := i2 } self.order s.view keys1 z1
              actives
          let s5 ← lift (Array.to_slice pick.c_tilde)
          let (c, _) ← pingo.names.challenge s5
          let sum ← glaze.steer.offset pingo.params.FORMAT pick
          let sum1 ←
            coordinator.Coordinator.answered_loop1
              { start := 0#usize, «end» := 5#usize } g.fraction z2 c sum
          let s6 ← lift (Array.to_slice pick.c_tilde)
          let s7 := alloc.vec.Vec.deref sum1
          let s8 := alloc.vec.Vec.deref pick.w1
          let o ← glaze.fips.Public.finish g.public s6 s7 s8
          ok (core.result.Result.Ok o)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
            residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
      residual

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Session}::content]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Session.content
  (self : coordinator.Session) : Result (Array Std.U8 64#usize) := do
  ok self.ct

/-- [glaze_helped::coordinator::{glaze_helped::coordinator::Session}::view]:
    Source: 'glaze/helped/src/coordinator.rs' -/
def _root_.glaze_helped.coordinator.Session.impl.view
  (self : coordinator.Session) : Result (Array Std.U8 64#usize) := do
  ok self.view

end glaze_helped
