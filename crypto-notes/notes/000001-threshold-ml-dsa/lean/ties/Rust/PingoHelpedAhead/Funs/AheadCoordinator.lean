-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
import Rust.Pingo.Models
import Rust.PingoHelpedAhead.Funs.Ahead
import Rust.PingoHelpedAhead.Funs.AheadBinary
import Rust.PingoHelpedAhead.Funs.AheadBlocks
import Rust.PingoHelpedAhead.Funs.AheadFold
import Rust.PingoHelpedAhead.Funs.AheadPowers
import Rust.PingoHelpedAhead.Funs.AheadValues
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::ahead::coordinator::without]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.without_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    if p != a
    then
      let v ← Slice.index_usize replies a
      let s := alloc.vec.Vec.deref v
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::ahead::coordinator::without]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.without_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (p : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.coordinator.without_loop.body replies p iter1
      out1)
    (iter, out)

/-- [glaze_helped::ahead::coordinator::without]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.without
  (head : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
  (p : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 head
  let i := Slice.len replies
  ahead.coordinator.without_loop { start := 0#usize, «end» := i } replies p out

/-- [glaze_helped::ahead::coordinator::others]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.others_loop.body
  (head : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8))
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
    let v ← ahead.coordinator.without head replies p
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::coordinator::others]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.others_loop
  (iter : core.ops.range.Range Std.Usize) (head : Slice Std.U8)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => ahead.coordinator.others_loop.body head replies iter1
      out1)
    (iter, out)

/-- [glaze_helped::ahead::coordinator::others]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.others
  (head : Slice Std.U8) (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len replies
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len replies
  ahead.coordinator.others_loop { start := 0#usize, «end» := i1 } head replies
    out

/-- [glaze_helped::ahead::coordinator::after]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.after
  (x : Std.Usize) (bytes : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let a ← pingo.hash.number x
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out bytes

/-- [glaze_helped::ahead::coordinator::add_both]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.add_both_loop0.body
  (values : Slice pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (prime : Slice pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe)) (Slice pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done prime)
  | some x =>
    let f ← Slice.index_usize prime x
    let f1 ← Slice.index_usize values x
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f1
    let s ← Slice.update prime x f2
    ok (cont (iter1, s))

/-- [glaze_helped::ahead::coordinator::add_both]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.add_both_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice pingo.field.Fe)
  (prime : Slice pingo.field.Fe) :
  Result (Slice pingo.field.Fe)
  := do
  loop
    (fun (iter1, prime1) => ahead.coordinator.add_both_loop0.body values iter1
      prime1)
    (iter, prime)

/-- [glaze_helped::ahead::coordinator::add_both]: loop body 1:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.add_both_loop1.body
  (twins : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (binary : Slice ahead.binary.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    ahead.binary.Big)) (Slice ahead.binary.Big))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done binary)
  | some x =>
    let b ← Slice.index_usize binary x
    let i ← 32#usize * x
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) twins
        { start := i }
    let b1 ← ahead.binary.Big.decode s
    let b2 ← ahead.binary.Big.plus b b1
    let s1 ← Slice.update binary x b2
    ok (cont (iter1, s1))

/-- [glaze_helped::ahead::coordinator::add_both]: loop 1:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.add_both_loop1
  (iter : core.ops.range.Range Std.Usize) (twins : Slice Std.U8)
  (binary : Slice ahead.binary.Big) :
  Result (Slice ahead.binary.Big)
  := do
  loop
    (fun (iter1, binary1) => ahead.coordinator.add_both_loop1.body twins iter1
      binary1)
    (iter, binary)

/-- [glaze_helped::ahead::coordinator::add_both]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.add_both
  (values : Slice pingo.field.Fe) (twins : Slice Std.U8)
  (prime : Slice pingo.field.Fe) (binary : Slice ahead.binary.Big) :
  Result ((Slice pingo.field.Fe) × (Slice ahead.binary.Big))
  := do
  let i := Slice.len prime
  let prime1 ←
    ahead.coordinator.add_both_loop0 { start := 0#usize, «end» := i } values
      prime
  let i1 := Slice.len binary
  let binary1 ←
    ahead.coordinator.add_both_loop1 { start := 0#usize, «end» := i1 } twins
      binary
  ok (prime1, binary1)

/-- [glaze_helped::ahead::coordinator::add]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.add
  (r : pingo.wire.Reader) (prime : Slice pingo.field.Fe)
  (binary : Slice ahead.binary.Big) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    pingo.field.Fe) × (Slice ahead.binary.Big))
  := do
  let i := Slice.len prime
  let i1 ← 32#usize * i
  let (r1, r2) ← pingo.wire.Reader.take r i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := Slice.len prime
    let r3 ← ahead.values.read val i2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i3 := Slice.len binary
      let i4 ← 32#usize * i3
      let (r4, r5) ← pingo.wire.Reader.take r2 i4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref val1
        let (prime1, binary1) ← ahead.coordinator.add_both s val2 prime binary
        ok (core.result.Result.Ok (), r5, prime1, binary1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (r6, r5, prime, binary)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r4, r2, prime, binary)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, r2, prime, binary)

/-- [glaze_helped::ahead::coordinator::add_each]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.add_each_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (prime : Slice pingo.field.Fe)
  (binary : Slice ahead.binary.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe) × (Slice ahead.binary.Big)) ((core.result.Result Unit
    pingo.Abort) × (Slice pingo.field.Fe) × (Slice ahead.binary.Big)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), prime, binary))
  | some a =>
    let v ← Slice.index_usize replies a
    let s := alloc.vec.Vec.deref v
    let r ← pingo.wire.Reader.new s
    let (r1, _, prime1, binary1) ← ahead.coordinator.add r prime binary
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, prime1, binary1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r2, prime1, binary1))

/-- [glaze_helped::ahead::coordinator::add_each]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.add_each_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (prime : Slice pingo.field.Fe)
  (binary : Slice ahead.binary.Big) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe) ×
    (Slice ahead.binary.Big))
  := do
  loop
    (fun (iter1, prime1, binary1) => ahead.coordinator.add_each_loop.body
      replies iter1 prime1 binary1)
    (iter, prime, binary)

/-- [glaze_helped::ahead::coordinator::add_each]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.add_each
  (replies : Slice (alloc.vec.Vec Std.U8)) (prime : Slice pingo.field.Fe)
  (binary : Slice ahead.binary.Big) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe) ×
    (Slice ahead.binary.Big))
  := do
  let i := Slice.len replies
  ahead.coordinator.add_each_loop { start := 0#usize, «end» := i } replies
    prime binary

/-- [glaze_helped::ahead::coordinator::heads]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.heads_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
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
    let v ← Slice.index_usize replies p
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := len }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::coordinator::heads]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.heads_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => ahead.coordinator.heads_loop.body replies len iter1
      out1)
    (iter, out)

/-- [glaze_helped::ahead::coordinator::heads]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.heads
  (replies : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len replies
  ahead.coordinator.heads_loop { start := 0#usize, «end» := i } replies len
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [glaze_helped::ahead::coordinator::read_roots]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.read_roots_loop.body
  (d : pingo.params.Derived) (z : ahead.Sizes)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec ahead.Roots) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ahead.Roots)) ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec
    ahead.Roots)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), out))
  | some a =>
    let v ← Slice.index_usize replies a
    let s := alloc.vec.Vec.deref v
    let r ← ahead.read_roots d z s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, out))

/-- [glaze_helped::ahead::coordinator::read_roots]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.read_roots_loop
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (z : ahead.Sizes) (replies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec ahead.Roots) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec ahead.Roots))
  := do
  loop
    (fun (iter1, out1) => ahead.coordinator.read_roots_loop.body d z replies
      iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::coordinator::read_roots]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.read_roots
  (d : pingo.params.Derived) (z : ahead.Sizes)
  (replies : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec ahead.Roots) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec ahead.Roots))
  := do
  let i := Slice.len replies
  ahead.coordinator.read_roots_loop { start := 0#usize, «end» := i } d z
    replies out

/-- [glaze_helped::ahead::coordinator::read_proofs]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.read_proofs_loop.body
  (d : pingo.params.Derived) (z : ahead.Sizes)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec ahead.Proof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ahead.Proof)) ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec
    ahead.Proof)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), out))
  | some a =>
    let v ← Slice.index_usize replies a
    let s := alloc.vec.Vec.deref v
    let r ← ahead.read_proof d z s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, out))

/-- [glaze_helped::ahead::coordinator::read_proofs]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.read_proofs_loop
  (iter : core.ops.range.Range Std.Usize) (d : pingo.params.Derived)
  (z : ahead.Sizes) (replies : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec ahead.Proof) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec ahead.Proof))
  := do
  loop
    (fun (iter1, out1) => ahead.coordinator.read_proofs_loop.body d z replies
      iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::coordinator::read_proofs]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.read_proofs
  (d : pingo.params.Derived) (z : ahead.Sizes)
  (replies : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec ahead.Proof) :
  Result ((core.result.Result Unit pingo.Abort) × (alloc.vec.Vec ahead.Proof))
  := do
  let i := Slice.len replies
  ahead.coordinator.read_proofs_loop { start := 0#usize, «end» := i } d z
    replies out

/-- [glaze_helped::ahead::coordinator::tags]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.tags_loop.body
  (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : pingo.wire.Reader) (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (Slice (alloc.vec.Vec Std.U8))) ((core.result.Result Unit pingo.Abort) ×
    pingo.wire.Reader × (Slice (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), r, out))
  | some a =>
    if a != p
    then
      let (v, index_mut_back) ← Slice.index_mut_usize out a
      let (r1, r2) ← pingo.wire.Reader.take r 32#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v val
        let s := index_mut_back v1
        ok (cont (iter1, r2, s))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        let out1 := index_mut_back v
        ok (done (r3, r2, out1))
    else ok (cont (iter1, r, out))

/-- [glaze_helped::ahead::coordinator::tags]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.tags_loop
  (iter : core.ops.range.Range Std.Usize) (p : Std.Usize)
  (r : pingo.wire.Reader) (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, r1, out1) => ahead.coordinator.tags_loop.body p iter1 r1 out1)
    (iter, r, out)

/-- [glaze_helped::ahead::coordinator::tags]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.tags
  (p : Std.Usize) (r : pingo.wire.Reader) (out : Slice (alloc.vec.Vec Std.U8))
  :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len out
  ahead.coordinator.tags_loop { start := 0#usize, «end» := i } p r out

/-- [glaze_helped::ahead::coordinator::add_one]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.add_one
  (z : ahead.Sizes) (s : Std.Usize) (r : pingo.wire.Reader)
  (prime : Slice pingo.field.Fe) (binary : Slice ahead.binary.Big) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    pingo.field.Fe) × (Slice ahead.binary.Big))
  := do
  let each ← 1#usize + z.signers
  let i ← ahead.Sizes.of_series z
  let i1 ← s * i
  let i2 ← s + 1#usize
  let i3 ← ahead.Sizes.of_series z
  let i4 ← i2 * i3
  let (values, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice pingo.field.Fe) prime
      { start := i1, «end» := i4 }
  let i5 ← s * each
  let i6 ← 1#usize + i5
  let i7 ← s + 1#usize
  let i8 ← i7 * each
  let i9 ← 1#usize + i8
  let (s1, index_mut_back1) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice ahead.binary.Big) binary
      { start := i6, «end» := i9 }
  let (r1, r2, values1, s2) ← ahead.coordinator.add r values s1
  let prime1 := index_mut_back values1
  let binary1 := index_mut_back1 s2
  ok (r1, r2, prime1, binary1)

/-- [glaze_helped::ahead::coordinator::add_series]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.add_series_loop.body
  (b : Bool) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : pingo.wire.Reader) (prime : Slice pingo.field.Fe)
  (binary : Slice ahead.binary.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.wire.Reader ×
    (Slice pingo.field.Fe) × (Slice ahead.binary.Big)) ((core.result.Result
    Unit pingo.Abort) × pingo.wire.Reader × (Slice pingo.field.Fe) × (Slice
    ahead.binary.Big)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), r, prime, binary))
  | some s =>
    let (r1, r2, prime1, binary1) ←
      ahead.coordinator.add_one
        {
          coin := b,
          series := i,
          blocks := i1,
          attempts := i2,
          holders := i3,
          signers := i4
        } s r prime binary
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, r2, prime1, binary1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r3, r2, prime1, binary1))

/-- [glaze_helped::ahead::coordinator::add_series]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.add_series_loop
  (iter : core.ops.range.Range Std.Usize) (b : Bool) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (r : pingo.wire.Reader) (prime : Slice pingo.field.Fe)
  (binary : Slice ahead.binary.Big) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    pingo.field.Fe) × (Slice ahead.binary.Big))
  := do
  loop
    (fun (iter1, r1, prime1, binary1) => ahead.coordinator.add_series_loop.body
      b i i1 i2 i3 i4 iter1 r1 prime1 binary1)
    (iter, r, prime, binary)

/-- [glaze_helped::ahead::coordinator::add_series]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.coordinator.add_series
  (z : ahead.Sizes) (r : pingo.wire.Reader) (prime : Slice pingo.field.Fe)
  (binary : Slice ahead.binary.Big) :
  Result ((core.result.Result Unit pingo.Abort) × pingo.wire.Reader × (Slice
    pingo.field.Fe) × (Slice ahead.binary.Big))
  := do
  ahead.coordinator.add_series_loop { start := 0#usize, «end» := z.series }
    z.coin z.series z.blocks z.attempts z.holders z.signers r prime binary

/-- [glaze_helped::ahead::coordinator::echo]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.echo
  (z : ahead.Sizes) (p : Std.Usize) (reply : Slice Std.U8)
  (out : Slice (alloc.vec.Vec Std.U8)) (sums : ahead.coordinator.Sums) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (alloc.vec.Vec
    Std.U8)) × ahead.coordinator.Sums)
  := do
  let r ← pingo.wire.Reader.new reply
  let (r1, r2, out1) ← ahead.coordinator.tags p r out
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if p < z.signers
    then ok (core.result.Result.Ok (), out1, sums)
    else
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums.pool)
      let (s1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          ahead.binary.Big) sums.binary { «end» := 1#usize }
      let (r3, r4, s2, s3) ← ahead.coordinator.add r2 s s1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums.prime)
        let v := index_mut_back s3
        let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v)
        let (r5, r6, s6, s7) ← ahead.coordinator.add_series z r4 s4 s5
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (s8, _) ←
            lift (Array.to_slice_mut (Std.Array.empty pingo.field.Fe))
          let v1 := deref_mut_back2 s7
          let i ← 1#usize + z.signers
          let i1 ← z.series * i
          let i2 ← 1#usize + i1
          let (s9, index_mut_back1) ←
            alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice ahead.binary.Big)
              v1 { start := i2 }
          let (r7, _, _, s10) ← ahead.coordinator.add r6 s8 s9
          let v2 := deref_mut_back s2
          let v3 := deref_mut_back1 s6
          let v4 := index_mut_back1 s10
          ok (r7, out1, { pool := v2, prime := v3, binary := v4 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame pingo.Abort) residual
          let v1 := deref_mut_back s2
          let v2 := deref_mut_back1 s6
          let v3 := deref_mut_back2 s7
          ok (r7, out1, { pool := v1, prime := v2, binary := v3 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        let v := deref_mut_back s2
        let v1 := index_mut_back s3
        ok (r5, out1, { sums with pool := v, binary := v1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, out1, sums)

/-- [glaze_helped::ahead::coordinator::echoes]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.echoes_loop.body
  (z : ahead.Sizes) (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (sums : ahead.coordinator.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8)) × ahead.coordinator.Sums) ((core.result.Result Unit pingo.Abort) ×
    (Slice (alloc.vec.Vec Std.U8)) × ahead.coordinator.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), out, sums))
  | some p =>
    let v ← Slice.index_usize replies p
    let s := alloc.vec.Vec.deref v
    let (r, out1, sums1) ← ahead.coordinator.echo z p s out sums
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, out1, sums1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, out1, sums1))

/-- [glaze_helped::ahead::coordinator::echoes]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.echoes_loop
  (iter : core.ops.range.Range Std.Usize) (z : ahead.Sizes)
  (replies : Slice (alloc.vec.Vec Std.U8)) (out : Slice (alloc.vec.Vec Std.U8))
  (sums : ahead.coordinator.Sums) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (alloc.vec.Vec
    Std.U8)) × ahead.coordinator.Sums)
  := do
  loop
    (fun (iter1, out1, sums1) => ahead.coordinator.echoes_loop.body z replies
      iter1 out1 sums1)
    (iter, out, sums)

/-- [glaze_helped::ahead::coordinator::echoes]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.echoes
  (z : ahead.Sizes) (replies : Slice (alloc.vec.Vec Std.U8))
  (out : Slice (alloc.vec.Vec Std.U8)) (sums : ahead.coordinator.Sums) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (alloc.vec.Vec
    Std.U8)) × ahead.coordinator.Sums)
  := do
  let i := Slice.len replies
  ahead.coordinator.echoes_loop { start := 0#usize, «end» := i } z replies out
    sums

/-- [glaze_helped::ahead::coordinator::add_answer]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.add_answer
  (reply : Slice Std.U8) (keys : Slice pingo.field.Fe)
  (twins : Slice ahead.binary.Big) (sum : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe) ×
    (Slice ahead.binary.Big) × (Slice (Array Std.U32 256#usize)))
  := do
  let r ← pingo.wire.Reader.new reply
  let (r1, r2, keys1, twins1) ← ahead.coordinator.add r keys twins
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← pingo.names.RESPONSE
    let (r3, _) ← pingo.wire.Reader.take r2 i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← 5#usize * 256#usize
      let r4 ← pingo.wire.unpack val 23#u32 i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s := alloc.vec.Vec.deref val1
        let (r5, sum1) ← coordinator.add_response s sum
        ok (r5, keys1, twins1, sum1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame pingo.Abort) residual
        ok (r5, keys1, twins1, sum)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r4, keys1, twins1, sum)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame pingo.Abort) residual
    ok (r3, keys1, twins1, sum)

/-- [glaze_helped::ahead::coordinator::add_answers]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.add_answers_loop.body
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (keys : Slice pingo.field.Fe)
  (twins : Slice ahead.binary.Big) (sum : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    pingo.field.Fe) × (Slice ahead.binary.Big) × (Slice (Array Std.U32
    256#usize))) ((core.result.Result Unit pingo.Abort) × (Slice
    pingo.field.Fe) × (Slice ahead.binary.Big) × (Slice (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), keys, twins, sum))
  | some a =>
    let v ← Slice.index_usize replies a
    let s := alloc.vec.Vec.deref v
    let (r, keys1, twins1, sum1) ←
      ahead.coordinator.add_answer s keys twins sum
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, keys1, twins1, sum1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (done (r1, keys1, twins1, sum1))

/-- [glaze_helped::ahead::coordinator::add_answers]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.add_answers_loop
  (iter : core.ops.range.Range Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (keys : Slice pingo.field.Fe)
  (twins : Slice ahead.binary.Big) (sum : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe) ×
    (Slice ahead.binary.Big) × (Slice (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, keys1, twins1, sum1) =>
      ahead.coordinator.add_answers_loop.body replies iter1 keys1 twins1 sum1)
    (iter, keys, twins, sum)

/-- [glaze_helped::ahead::coordinator::add_answers]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.add_answers
  (replies : Slice (alloc.vec.Vec Std.U8)) (keys : Slice pingo.field.Fe)
  (twins : Slice ahead.binary.Big) (sum : Slice (Array Std.U32 256#usize)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice pingo.field.Fe) ×
    (Slice ahead.binary.Big) × (Slice (Array Std.U32 256#usize)))
  := do
  let i := Slice.len replies
  ahead.coordinator.add_answers_loop { start := 0#usize, «end» := i } replies
    keys twins sum

/-- [glaze_helped::ahead::coordinator::twists]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.twists_loop.body
  (tr : Array Std.U8 64#usize) (call : ahead.Call) (signers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec Std.I32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × (alloc.vec.Vec Std.I32)))) (alloc.vec.Vec (Std.U64 ×
    (alloc.vec.Vec Std.I32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize signers a
    let twist ← pingo.latent.twist tr call.b call.k i
    let v ← pingo.latent.Twist.matrix twist
    let out1 ← alloc.vec.Vec.push out (twist.shift, v)
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::coordinator::twists]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.twists_loop
  (iter : core.ops.range.Range Std.Usize) (tr : Array Std.U8 64#usize)
  (call : ahead.Call) (signers : Slice Std.Usize)
  (out : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec Std.I32))) :
  Result (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec Std.I32)))
  := do
  loop
    (fun (iter1, out1) => ahead.coordinator.twists_loop.body tr call signers
      iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::coordinator::twists]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.twists
  (tr : Array Std.U8 64#usize) (call : ahead.Call) (signers : Slice Std.Usize)
  :
  Result (alloc.vec.Vec (Std.U64 × (alloc.vec.Vec Std.I32)))
  := do
  let i := Slice.len signers
  let out := alloc.vec.Vec.with_capacity (Std.U64 × (alloc.vec.Vec Std.I32)) i
  let i1 := Slice.len signers
  ahead.coordinator.twists_loop { start := 0#usize, «end» := i1 } tr call
    signers out

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::new]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.new
  (group : alloc.sync.Arc key.Group) (set : Slice Std.Usize)
  (signers : Slice Std.Usize) (shape : ahead.Shape) :
  Result (core.result.Result (ahead.coordinator.Coordinator × (alloc.vec.Vec
    Std.U8)) pingo.Abort)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
  let i ← rows.Plan.impl.forms g.plan
  let (b, i1) ← if shape.coin
                then ok (true, 2#u8)
                else ok (false, 1#u8)
  let i2 ← lift (i &&& i1)
  if i2 = 0#u8
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let b1 ← ahead.Shape.fine { shape with coin := b }
    if b1
    then
      let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
      let r ← key.Group.places g1 set signers
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let request ← ahead.request set signers { shape with coin := b }
        let g2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global group
        let s ← ahead.Sizes.new g2.d { shape with coin := b }
        let b2 ← ahead.fold.Basis.new b
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 request
        let a := Array.repeat 64#usize 0#u8
        let a1 := Array.repeat 64#usize 0#u8
        let a2 := Array.repeat 64#usize 0#u8
        let a3 := Array.repeat 64#usize 0#u8
        ok (core.result.Result.Ok
          ({
             group,
             order := val,
             request := v,
             z := s,
             basis := b2,
             pid := a,
             round := 1#usize,
             relay := none,
             coins := { masked := (alloc.vec.Vec.new Std.U16), digest := a1 },
             roots := (alloc.vec.Vec.new ahead.Roots),
             lst := a2,
             tr := a3,
             one := pingo.field.Fe.ZERO,
             kappa := (alloc.vec.Vec.new pingo.field.Fe),
             prime := (alloc.vec.Vec.new pingo.field.Fe),
             binary := (alloc.vec.Vec.new ahead.binary.Big)
           }, request))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (ahead.coordinator.Coordinator × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame pingo.Abort) residual
    else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::order]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.impl.order
  (self : ahead.coordinator.Coordinator) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.order)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::named]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.named
  (self : ahead.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.coordinator.Coordinator)
  := do
  let r ← coordinator.lengths replies self.z.holders 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let list ← coordinator.joined replies
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let s := alloc.vec.Vec.deref self.request
    let s1 := alloc.vec.Vec.deref list
    let a ← pingo.names.pool g.kid s s1
    let g1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let l ← ahead.Sizes.layout self.z
    let r1 ← pingo.engine.Relay.new g1.d a l
    ok (core.result.Result.Ok list, { self with pid := a, relay := (some r1) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, self)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::powers_round]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.Coordinator.powers_round_loop.body
  (more : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let (v, index_mut_back) ← Slice.index_mut_usize out p
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) more p
    let s := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let s1 := index_mut_back v2
    ok (cont (iter1, s1))

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::powers_round]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.Coordinator.powers_round_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (more : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => ahead.coordinator.Coordinator.powers_round_loop.body
      more iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::powers_round]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.powers_round
  (self : ahead.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) (first : Std.Usize)
  (second : Std.Usize) (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit pingo.Abort) × (Slice (alloc.vec.Vec
    Std.U8)))
  := do
  if second = 0#usize
  then ok (core.result.Result.Ok (), out)
  else
    let r ←
      ahead.powers.relay self.z.holders self.z.series self.round replies first
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ←
        ahead.coordinator.Coordinator.powers_round_loop
          { start := 0#usize, «end» := self.z.holders } out val
      ok (core.result.Result.Ok (), out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame pingo.Abort) residual
      ok (r1, out)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::coins_round]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.coins_round
  (self : ahead.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) (first : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × ahead.coordinator.Coordinator)
  := do
  if first = 0#usize
  then
    let v ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
        (alloc.vec.Vec.new Std.U8) self.z.holders
    ok (core.result.Result.Ok v, self)
  else
    let (o, o1) := core.option.Option.take self.relay
    match o with
    | none =>
      ok (core.result.Result.Err pingo.Abort.Refused,
        { self with relay := o1 })
    | some relay =>
      let v ← ahead.coordinator.heads replies first
      let s := alloc.vec.Vec.deref v
      let (next, relay1) ← pingo.engine.Relay.impl.round relay s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch next
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        match val with
        | pingo.engine.Replies.All message =>
          let v1 ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) message self.z.holders
          ok (core.result.Result.Ok v1, { self with relay := (some relay1) })
        | pingo.engine.Replies.Last messages coins =>
          ok (core.result.Result.Ok messages,
            { self with relay := (some relay1), coins })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
        ok (r, { self with relay := (some relay1) })

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::engines]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.engines
  (self : ahead.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ahead.coordinator.After pingo.Abort) ×
    ahead.coordinator.Coordinator)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let last ← ahead.Sizes.rounds self.z g.d
  let b := core.option.Option.is_none self.relay
  if b
  then ok (core.result.Result.Err pingo.Abort.Refused, self)
  else
    if self.round > last
    then ok (core.result.Result.Err pingo.Abort.Refused, self)
    else
      let (first, _) ← ahead.Sizes.of_coins self.z g.d self.round
      let (second, _) ← ahead.Sizes.of_powers self.z self.round
      let i ← first + second
      let r ← coordinator.lengths replies self.z.holders i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r1, self1) ←
          ahead.coordinator.Coordinator.coins_round self replies first
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut val)
          let (r2, s1) ←
            ahead.coordinator.Coordinator.powers_round self1 replies first
              second s
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i1 ← self1.round + 1#usize
            if self.round = last
            then
              let val1 := deref_mut_back s1
              ok (core.result.Result.Ok (ahead.coordinator.After.Roots val1),
                { self1 with round := i1 })
            else
              let val1 := deref_mut_back s1
              ok (core.result.Result.Ok (ahead.coordinator.After.Engines val1),
                { self1 with round := i1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ahead.coordinator.After (core.convert.FromSame pingo.Abort)
                residual
            ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ahead.coordinator.After (core.convert.FromSame pingo.Abort)
              residual
          ok (r2, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ahead.coordinator.After (core.convert.FromSame pingo.Abort)
            residual
        ok (r1, self)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::rooted]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.rooted
  (self : ahead.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × ahead.coordinator.Coordinator)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i := alloc.vec.Vec.len self.coins.masked
  let l ← ahead.Sizes.layout self.z
  let i1 ← pingo.engine.Layout.count l
  if i != i1
  then ok (core.result.Result.Err pingo.Abort.Refused, self)
  else
    let i2 ← ahead.Sizes.roots self.z g.d
    let r ← coordinator.lengths replies self.z.signers i2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ← alloc.vec.Vec.clear Global self.roots
      let (r1, v1) ← ahead.coordinator.read_roots g.d self.z replies v
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let digest ← pingo.names.list self.pid replies
        let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let out ← ahead.coordinator.others s replies
        let a ← ahead.list self.pid digest
        let s1 ← lift (Array.to_slice digest)
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        let out1 ←
          alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneU8)
            out self.z.holders v2
        ok (core.result.Result.Ok out1, { self with roots := v1, lst := a })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
        ok (r2, { self with roots := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          pingo.Abort) residual
      ok (r1, self)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::tossed]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.tossed
  (self : ahead.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.coordinator.Coordinator)
  := do
  let r ← coordinator.lengths replies self.z.holders 32#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice (alloc.vec.Vec Std.U8))
        replies { «end» := self.z.signers }
    let v ← coordinator.joined s
    let s1 := alloc.vec.Vec.deref v
    let r1 ← ahead.values.read s1 self.z.signers
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s2 := alloc.vec.Vec.deref val
      let v1 ← coordinator.coefficients s2
      let s3 := alloc.vec.Vec.deref v1
      let out ← ahead.values.write s3
      let s4 := alloc.vec.Vec.deref out
      let a ← pingo.names.turn self.lst self.coins s4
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

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::echoed]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.echoed
  (self : ahead.coordinator.Coordinator)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × ahead.coordinator.Coordinator)
  := do
  let i := Slice.len replies
  if i != self.z.holders
  then ok (core.result.Result.Err pingo.Abort.Refused, self)
  else
    let i1 := alloc.vec.Vec.len self.roots
    if i1 != self.z.signers
    then ok (core.result.Result.Err pingo.Abort.Refused, self)
    else
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice (alloc.vec.Vec Std.U8))
          replies { «end» := self.z.signers }
      let i2 ← self.z.signers - 1#usize
      let i3 ← 32#usize * i2
      let r ← coordinator.lengths s self.z.signers i3
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice (alloc.vec.Vec
            Std.U8)) replies { start := self.z.signers }
        let i4 ← self.z.holders - self.z.signers
        let i5 ← 32#usize * self.z.signers
        let i6 ← ahead.Sizes.deposits self.z
        let i7 ← i5 + i6
        let r1 ← coordinator.lengths s1 i4 i7
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i8 ← pingo.params.KAPPA * self.z.signers
          let i9 ← 1#usize + i8
          let pool ←
            alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone
              pingo.field.Fe.ZERO i9
          let i10 ← ahead.Sizes.of_series self.z
          let i11 ← self.z.series * i10
          let prime ←
            alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone
              pingo.field.Fe.ZERO i11
          let i12 ← 1#usize + self.z.signers
          let i13 ← self.z.series * i12
          let i14 ← 1#usize + i13
          let l ← ahead.Sizes.layout self.z
          let i15 ← pingo.engine.Layout.count l
          let i16 ← i14 + i15
          let binary ←
            alloc.vec.from_elem ahead.binary.Big.Insts.CoreCloneClone
              ahead.binary.Big.ZERO i16
          let out ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) (alloc.vec.Vec.new Std.U8) self.z.signers
          let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
          let (r2, s3, sums) ←
            ahead.coordinator.echoes self.z replies s2 { pool, prime, binary }
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let f ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                pingo.field.Fe) sums.pool 0#usize
            let s4 := alloc.vec.Vec.deref self.roots
            let s5 := alloc.vec.Vec.deref sums.pool
            let v ← ahead.kappas s4 s5
            let out1 := deref_mut_back s3
            ok (core.result.Result.Ok out1,
              {
                self
                  with
                  one := f,
                  kappa := v,
                  prime := sums.prime,
                  binary := sums.binary
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                pingo.Abort) residual
            ok (r3, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              pingo.Abort) residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
        ok (r1, self)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::commit]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.commit
  (self : ahead.coordinator.Coordinator) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← pingo.hash.number b
  let s ← lift (Array.to_slice a)
  alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::committed]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.committed
  (self : ahead.coordinator.Coordinator) (b : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result ahead.coordinator.Committed pingo.Abort)
  := do
  let l ← ahead.Sizes.layout self.z
  if b >= l.blocks
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let b1 ← alloc.vec.Vec.is_empty Global self.prime
    if b1
    then ok (core.result.Result.Err pingo.Abort.Refused)
    else
      let i ← pingo.names.CELLS
      let count ← self.z.attempts * i
      let i1 ← pingo.names.CELL_BYTES
      let i2 ← self.z.attempts * i1
      let i3 ← 64#usize + i2
      let r ← coordinator.lengths replies self.z.signers i3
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
            ahead.coordinator.Committed (core.convert.FromSame pingo.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ahead.coordinator.Committed (core.convert.FromSame pingo.Abort)
          residual

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::owns]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.owns
  (self : ahead.coordinator.Coordinator) (block : ahead.coordinator.Committed)
  :
  Result (core.result.Result Unit pingo.Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 block.pid
      self.pid
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err pingo.Abort.Refused)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::reveal]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.reveal
  (self : ahead.coordinator.Coordinator) (block : ahead.coordinator.Committed)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (core.result.Result (ahead.coordinator.Session × (alloc.vec.Vec
    Std.U8)) pingo.Abort)
  := do
  let r ← ahead.coordinator.Coordinator.owns self block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let o ← mldsa.hash.mu g.public.tr ctx msg
    let r1 ← core.option.Option.ok_or o pingo.Abort.Refused
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref block.padded
      let sum ← pingo.names.sum self.pid block.b s
      let s1 := alloc.vec.Vec.deref block.cms
      let ct1 ← pingo.names.content self.tr block.b val s1 sum
      let s2 := alloc.vec.Vec.deref block.cms
      let out ← ahead.coordinator.after block.b s2
      let s3 := alloc.vec.Vec.deref block.padded
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s3
      let a := Array.repeat 64#usize 0#u8
      let a1 := Array.repeat 64#usize 0#u8
      ok (core.result.Result.Ok
        ({
           block,
           mu := val,
           ct := ct1,
           sds := (alloc.vec.Vec.new (Array Std.U8 48#usize)),
           call := none,
           proofs := (alloc.vec.Vec.new ahead.Proof),
           first := a,
           coin := pingo.field.Fe.ZERO,
           second := (alloc.vec.Vec.new (alloc.vec.Vec pingo.field.Fe)),
           view := a1,
           weights := (alloc.vec.Vec.new pingo.field.Fe)
         }, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (ahead.coordinator.Session × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (ahead.coordinator.Session × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::revealed]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.revealed
  (self : ahead.coordinator.Coordinator) (s : ahead.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.coordinator.Session)
  := do
  let r ← ahead.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← coordinator.lengths replies self.z.signers pingo.names.SD
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let all ← coordinator.joined replies
      let s1 := alloc.vec.Vec.deref all
      let r2 ← pingo.wire.Reader.new s1
      let (r3, _) ← session.arrays 48#usize r2 self.z.signers
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s2 := alloc.vec.Vec.deref all
        let v ← ahead.coordinator.after s.block.b s2
        ok (core.result.Result.Ok v, { s with sds := val })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r4, s)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r2, s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, s)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::pick]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.pick
  (self : ahead.coordinator.Coordinator) (b : Std.Usize)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (scores : Slice Std.U16) (k : Std.Usize) :
  Result (Option glaze.steer.Pick)
  := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
  let i ← b * self.z.attempts
  let i1 ← i + k
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
      self.coins.masked i1
  let b1 ← pingo.names.passes g.d i2 scores
  if b1
  then
    let i3 ← 6#usize * k
    let i4 ← 6#usize * k
    let i5 ← i4 + 6#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U16 256#usize)) cells { start := i3, «end» := i5 }
    pingo.steer.steer g.steering mu s self.z.signers
  else ok none

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::first_pick]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.Coordinator.first_pick_loop.body
  (a : alloc.sync.Arc key.Group) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U8) (b : Bool) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b1 : ahead.fold.Basis)
  (a1 : Array Std.U8 64#usize) (i5 : Std.Usize) (o : Option pingo.engine.Relay)
  (c : pingo.engine.Coins) (v2 : alloc.vec.Vec ahead.Roots)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (f : pingo.field.Fe) (v3 : alloc.vec.Vec pingo.field.Fe)
  (v4 : alloc.vec.Vec pingo.field.Fe) (v5 : alloc.vec.Vec ahead.binary.Big)
  (b2 : Std.Usize) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (core.result.Result
    (Option (Std.Usize × glaze.steer.Pick × (alloc.vec.Vec Std.U16)))
    pingo.Abort))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (core.result.Result.Ok none))
  | some k =>
    let r ← coordinator.scores_of replies k
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let o2 ←
        ahead.coordinator.Coordinator.pick
          {
            group := a,
            order := v,
            request := v1,
            z :=
              {
                coin := b,
                series := i,
                blocks := i1,
                attempts := i2,
                holders := i3,
                signers := i4
              },
            basis := b1,
            pid := a1,
            round := i5,
            relay := o,
            coins := c,
            roots := v2,
            lst := a2,
            tr := a3,
            one := f,
            kappa := v3,
            prime := v4,
            binary := v5
          } b2 mu cells s k
      match o2 with
      | none => ok (cont iter1)
      | some pick => ok (done (core.result.Result.Ok (some (k, pick, val))))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (Std.Usize × glaze.steer.Pick × (alloc.vec.Vec Std.U16)))
          (core.convert.FromSame pingo.Abort) residual
      ok (done r1)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::first_pick]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.Coordinator.first_pick_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc key.Group)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U8) (b : Bool)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b1 : ahead.fold.Basis) (a1 : Array Std.U8 64#usize)
  (i5 : Std.Usize) (o : Option pingo.engine.Relay) (c : pingo.engine.Coins)
  (v2 : alloc.vec.Vec ahead.Roots) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (f : pingo.field.Fe)
  (v3 : alloc.vec.Vec pingo.field.Fe) (v4 : alloc.vec.Vec pingo.field.Fe)
  (v5 : alloc.vec.Vec ahead.binary.Big) (b2 : Std.Usize)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (Std.Usize × glaze.steer.Pick ×
    (alloc.vec.Vec Std.U16))) pingo.Abort)
  := do
  loop
    (fun iter1 => ahead.coordinator.Coordinator.first_pick_loop.body a v v1 b i
      i1 i2 i3 i4 b1 a1 i5 o c v2 a2 a3 f v3 v4 v5 b2 mu cells replies iter1)
    iter

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::first_pick]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.coordinator.Coordinator.first_pick
  (self : ahead.coordinator.Coordinator) (b : Std.Usize)
  (mu : Array Std.U8 64#usize) (cells : Slice (Array Std.U16 256#usize))
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result (core.result.Result (Option (Std.Usize × glaze.steer.Pick ×
    (alloc.vec.Vec Std.U16))) pingo.Abort)
  := do
  ahead.coordinator.Coordinator.first_pick_loop
    { start := «from», «end» := self.z.attempts } self.group self.order
    self.request self.z.coin self.z.series self.z.blocks self.z.attempts
    self.z.holders self.z.signers self.basis self.pid self.round self.relay
    self.coins self.roots self.lst self.tr self.one self.kappa self.prime
    self.binary b mu cells replies

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::scored]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.scored
  (self : ahead.coordinator.Coordinator) (s : ahead.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize) :
  Result ((core.result.Result (Option (Std.Usize × (alloc.vec.Vec Std.U8)))
    pingo.Abort) × ahead.coordinator.Session)
  := do
  let r ← ahead.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← 2#usize * self.z.attempts
    let r1 ← coordinator.lengths replies self.z.signers i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := alloc.vec.Vec.len s.sds
      if i1 != self.z.signers
      then ok (core.result.Result.Err pingo.Abort.Refused, s)
      else
        let signers ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.Usize) self.order { «end» := self.z.signers }
        let s1 := alloc.vec.Vec.deref s.block.cms
        let s2 := alloc.vec.Vec.deref s.block.padded
        let s3 := alloc.vec.Vec.deref s.sds
        let r2 ← pingo.names.open self.pid s.block.b signers s1 s2 s3
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s4 := alloc.vec.Vec.deref val
          let r3 ←
            ahead.coordinator.Coordinator.first_pick self s.block.b s.mu s4
              replies «from»
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            match val1 with
            | none => ok (core.result.Result.Ok none, s)
            | some t =>
              let (k, pick, scores) := t
              let s5 ← lift (Array.to_slice pick.c_tilde)
              let r4 ← pingo.wire.Reader.new s5
              let (r5, _) ← pingo.wire.Reader.array 48#usize r4
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let s6 ← lift (Array.to_slice val2)
                let named ← ahead.coordinator.after k s6
                let a ← pingo.hash.number k
                let s7 ← lift (Array.to_slice a)
                let out ← ahead.coordinator.after s.block.b s7
                let named1 ← coordinator.add_scores replies k named
                let out1 ← coordinator.add_scores replies k out
                ok (core.result.Result.Ok (some (k, out1)),
                  {
                    s
                      with
                      call :=
                        (some
                          (pick,
                          {
                            b := s.block.b,
                            k,
                            ct := s.ct,
                            hash := val2,
                            c := pick.c,
                            scores
                          },
                          named1))
                  })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (Option (Std.Usize × (alloc.vec.Vec Std.U8)))
                    (core.convert.FromSame pingo.Abort) residual
                ok (r6, s)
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

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::proved]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.proved
  (self : ahead.coordinator.Coordinator) (s : ahead.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × ahead.coordinator.Session)
  := do
  let r ← ahead.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    let i ← ahead.Sizes.proof self.z g.d
    let r1 ← coordinator.lengths replies self.z.signers i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match s.call with
      | none => ok (core.result.Result.Err pingo.Abort.Refused, s)
      | some t =>
        let (_, _, named) := t
        let v ← alloc.vec.Vec.clear Global s.proofs
        let (r2, v1) ← ahead.coordinator.read_proofs g.d self.z replies v
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (a, a1, v2) ←
            if self.z.coin
            then
              do
              let s1 := alloc.vec.Vec.deref named
              let a2 ← ahead.first_view s.ct s1 replies
              ok (a2, s.view, s.weights)
            else
              do
              let s1 := alloc.vec.Vec.deref named
              let (a2, v3) ← pingo.names.view s.ct s1 replies
              ok (s.first, a2, v3)
          let s1 := alloc.vec.Vec.deref named
          let v3 ← ahead.coordinator.after s.block.b s1
          let s2 := alloc.vec.Vec.deref v3
          let v4 ← ahead.coordinator.others s2 replies
          ok (core.result.Result.Ok v4,
            { s with proofs := v1, first := a, view := a1, weights := v2 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              pingo.Abort) residual
          ok (r3, { s with proofs := v1 })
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

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::coined]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.Coordinator.coined_loop.body
  (parts : alloc.vec.Vec pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (f : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some a =>
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) parts a
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f1
    ok (cont (iter1, f2))

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::coined]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.Coordinator.coined_loop
  (iter : core.ops.range.Range Std.Usize) (f : pingo.field.Fe)
  (parts : alloc.vec.Vec pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, f1) => ahead.coordinator.Coordinator.coined_loop.body parts
      iter1 f1)
    (iter, f)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::coined]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.coined
  (self : ahead.coordinator.Coordinator) (s : ahead.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.coordinator.Session)
  := do
  let r ← ahead.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← coordinator.lengths replies self.z.signers 32#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ← coordinator.joined replies
      let s1 := alloc.vec.Vec.deref v
      let r2 ← ahead.values.read s1 self.z.signers
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i := alloc.vec.Vec.len val
        let f ←
          ahead.coordinator.Coordinator.coined_loop
            { start := 0#usize, «end» := i } pingo.field.Fe.ZERO val
        let a ← pingo.field.Fe.encode f
        let s2 ← lift (Array.to_slice a)
        let v1 ← ahead.coordinator.after s.block.b s2
        ok (core.result.Result.Ok v1, { s with coin := f })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
        ok (r3, s)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r2, s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, s)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::folded]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.folded
  (self : ahead.coordinator.Coordinator) (s : ahead.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    pingo.Abort) × ahead.coordinator.Session)
  := do
  let r ← ahead.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← 32#usize * ahead.fold.SECOND
    let r1 ← coordinator.lengths replies self.z.signers i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← ahead.blocks.seconds replies
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (a, v) ← ahead.second_view s.first s.coin replies
        let a1 ← pingo.hash.number s.block.b
        let s1 ← lift (Array.to_slice a1)
        let v1 ← ahead.coordinator.others s1 replies
        ok (core.result.Result.Ok v1,
          { s with second := val, view := a, weights := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            pingo.Abort) residual
        ok (r3, s)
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

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::opened]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.opened
  (self : ahead.coordinator.Coordinator) (s : ahead.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) pingo.Abort) ×
    ahead.coordinator.Session)
  := do
  let r ← ahead.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← coordinator.lengths replies self.z.signers 64#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match s.call with
      | none => ok (core.result.Result.Err pingo.Abort.Refused, s)
      | some t =>
        let (_, call, _) := t
        let (b, seconds) ←
          if self.z.coin
          then ok (true, self.z.signers)
          else ok (false, 0#usize)
        let i := alloc.vec.Vec.len s.proofs
        if i != self.z.signers
        then ok (core.result.Result.Err pingo.Abort.Refused, s)
        else
          let i1 := alloc.vec.Vec.len s.weights
          if i1 < self.z.signers
          then ok (core.result.Result.Err pingo.Abort.Refused, s)
          else
            let i2 := alloc.vec.Vec.len s.second
            if i2 != seconds
            then ok (core.result.Result.Err pingo.Abort.Refused, s)
            else
              let series ← call.b / self.z.blocks
              let s1 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize)
                  self.order { «end» := self.z.signers }
              let twists ← ahead.coordinator.twists self.tr call s1
              let s2 := alloc.vec.Vec.deref self.order
              let s3 := alloc.vec.Vec.deref s.proofs
              let s4 := alloc.vec.Vec.deref twists
              let s5 := alloc.vec.Vec.deref s.weights
              let s6 := alloc.vec.Vec.deref s.second
              let i3 ← ahead.Sizes.of_series { self.z with coin := b }
              let i4 ← series * i3
              let i5 ← series + 1#usize
              let i6 ← ahead.Sizes.of_series { self.z with coin := b }
              let i7 ← i5 * i6
              let values ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  pingo.field.Fe) self.prime { start := i4, «end» := i7 }
              let g ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
              let s7 := alloc.vec.Vec.deref self.kappa
              let f ←
                ahead.View.apply
                  {
                    pid := self.pid,
                    call,
                    series,
                    parties := s2,
                    proofs := s3,
                    twists := s4,
                    weights := s5,
                    first := s.first,
                    coin := s.coin,
                    second := s6
                  } g.d { self.z with coin := b } self.basis values s7 
                  self.one
              let i8 ← 1#usize + self.z.signers
              let i9 ← self.z.series * i8
              let i10 ← 1#usize + i9
              let i11 ← call.b * self.z.attempts
              let i12 ← i10 + i11
              let i13 ← i12 + call.k
              let y ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  ahead.binary.Big) self.binary i13
              let s8 := alloc.vec.Vec.deref s.proofs
              let b1 ← ahead.all_chi s8
              let b2 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  ahead.binary.Big) self.binary 0#usize
              let fixed ← ahead.binary.Big.times b1 b2
              let i14 ← 1#usize + self.z.signers
              let i15 ← series * i14
              let i16 ← 1#usize + i15
              let b3 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  ahead.binary.Big) self.binary i16
              let b4 ← ahead.binary.Big.plus y b3
              let b5 ← ahead.binary.Big.plus b4 fixed
              let (s9, to_slice_mut_back) ←
                lift (Array.to_slice_mut (Array.make 1#usize [ f ]))
              let (s10, to_slice_mut_back1) ←
                lift (Array.to_slice_mut (Array.make 1#usize [ b5 ]))
              let (r2, s11, s12) ← ahead.coordinator.add_each replies s9 s10
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let e := to_slice_mut_back s11
                let f1 ← Array.index_usize e 0#usize
                let a ← pingo.field.Fe.encode f1
                let s13 ← lift (Array.to_slice a)
                let sums ← alloc.slice.Slice.to_vec core.clone.CloneU8 s13
                let twin := to_slice_mut_back1 s12
                let b6 ← Array.index_usize twin 0#usize
                let a1 ← ahead.binary.Big.encode b6
                let s14 ← lift (Array.to_slice a1)
                let sums1 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sums s14
                let s15 := alloc.vec.Vec.deref sums1
                let a2 ← ahead.last_view s.view s15
                let v ← alloc.vec.Vec.clear Global s.weights
                let s16 := alloc.vec.Vec.deref sums1
                let v1 ← ahead.coordinator.after call.b s16
                ok (core.result.Result.Ok v1,
                  { s with view := a2, weights := v })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort)
                    residual
                ok (r3, s)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
      ok (r2, s)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame pingo.Abort) residual
    ok (r1, s)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::answered]: loop body 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.Coordinator.answered_loop0.body
  (v : alloc.vec.Vec Std.Usize) (a : Array Std.U8 64#usize)
  (keys : alloc.vec.Vec pingo.field.Fe)
  (twins : alloc.vec.Vec ahead.binary.Big)
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some a1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        a1
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) keys a1
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) twins a1
    let s ← ahead.lock a i f b
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let (_, s2) ← pingo.names.shift s false s1
    let sum1 := deref_mut_back s2
    ok (cont (iter1, sum1))

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::answered]: loop 0:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.Coordinator.answered_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (a : Array Std.U8 64#usize) (keys : alloc.vec.Vec pingo.field.Fe)
  (twins : alloc.vec.Vec ahead.binary.Big)
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => ahead.coordinator.Coordinator.answered_loop0.body v a
      keys twins iter1 sum1)
    (iter, sum)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::answered]: loop body 2:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.Coordinator.answered_loop1_loop0.body
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) z l
    let i1 ← Array.index_usize a i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) sum l
    let i2 ← Array.index_usize a1 i
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← i1 + i3
    let i5 ← core.num.I64.rem_euclid i4 pingo.params.Q
    let i6 ← lift (IScalar.hcast .U32 i5)
    let i7 ← mldsa.ring.centre i6
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) z l
    let i8 ← lift (IScalar.cast .I64 i7)
    let a3 ← Array.update a2 i i8
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::answered]: loop 2:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.Coordinator.answered_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.U32 256#usize))
  (z : alloc.vec.Vec (Array Std.I64 256#usize)) (l : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, z1) => ahead.coordinator.Coordinator.answered_loop1_loop0.body
      sum l iter1 z1)
    (iter, z)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::answered]: loop body 1:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.coordinator.Coordinator.answered_loop1.body
  (g : key.Group) (c : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.U32 256#usize))
  (z : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize))) (key.Group
    × (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, z))
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) sum l
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) g.fraction l
    let a2 ← mldsa.ring.multiply c a1
    let a3 ← mldsa.ring.sub_assign a a2
    let sum1 := index_mut_back a3
    let z1 ←
      ahead.coordinator.Coordinator.answered_loop1_loop0
        { start := 0#usize, «end» := 256#usize } sum1 z l
    ok (cont (iter1, sum1, z1))

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::answered]: loop 1:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.coordinator.Coordinator.answered_loop1
  (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (sum : alloc.vec.Vec (Array Std.U32 256#usize)) (c : Array Std.U32 256#usize)
  (z : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (key.Group × (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, sum1, z1) => ahead.coordinator.Coordinator.answered_loop1.body
      g c iter1 sum1 z1)
    (iter, sum, z)

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Coordinator}::answered]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Coordinator.answered
  (self : ahead.coordinator.Coordinator) (s : ahead.coordinator.Session)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) pingo.Abort)
  := do
  let r ← ahead.coordinator.Coordinator.owns self s.block
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.group
    match s.call with
    | none => ok (core.result.Result.Err pingo.Abort.Refused)
    | some t =>
      let (pick, call, _) := t
      let i ← 64#usize * self.z.signers
      let i1 ← pingo.names.RESPONSE
      let i2 ← i + i1
      let r1 ← coordinator.lengths replies self.z.signers i2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let series ← call.b / self.z.blocks
        let i3 ← series + 1#usize
        let i4 ← ahead.Sizes.of_series self.z
        let «end» ← i3 * i4
        let i5 ← 1#usize + self.z.signers
        let i6 ← series * i5
        let «from» ← 2#usize + i6
        let i7 ← «end» - self.z.signers
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            pingo.field.Fe) self.prime { start := i7, «end» }
        let keys ←
          alloc.slice.Slice.to_vec pingo.field.Fe.Insts.CoreCloneClone s1
        let i8 ← «from» + self.z.signers
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            ahead.binary.Big) self.binary { start := «from», «end» := i8 }
        let twins ←
          alloc.slice.Slice.to_vec ahead.binary.Big.Insts.CoreCloneClone s2
        let a := Array.repeat 256#usize 0#u32
        let sum ←
          alloc.vec.from_elem (core.clone.CloneArray 256#usize
            core.clone.CloneU32) a 5#usize
        let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut keys)
        let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut twins)
        let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sum)
        let (r2, s6, s7, s8) ← ahead.coordinator.add_answers replies s3 s4 s5
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let sum1 := deref_mut_back2 s8
          let twins1 := deref_mut_back1 s7
          let keys1 := deref_mut_back s6
          let sum2 ←
            ahead.coordinator.Coordinator.answered_loop0
              { start := 0#usize, «end» := self.z.signers } self.order 
              s.view keys1 twins1 sum1
          let s9 ← lift (Array.to_slice pick.c_tilde)
          let (c, _) ← pingo.names.challenge s9
          let z ← glaze.steer.offset pingo.params.FORMAT pick
          let (g1, z1) ←
            ahead.coordinator.Coordinator.answered_loop1
              { start := 0#usize, «end» := 5#usize } g sum2 c z
          let s10 ← lift (Array.to_slice pick.c_tilde)
          let s11 := alloc.vec.Vec.deref z1
          let s12 := alloc.vec.Vec.deref pick.w1
          let o ← glaze.fips.Public.finish g1.public s10 s11 s12
          ok (core.result.Result.Ok o)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
          residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame pingo.Abort)
      residual

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Session}::content]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Session.content
  (self : ahead.coordinator.Session) : Result (Array Std.U8 64#usize) := do
  ok self.ct

/-- [glaze_helped::ahead::coordinator::{glaze_helped::ahead::coordinator::Session}::view]:
    Source: 'glaze/helped/src/ahead/coordinator.rs' -/
def _root_.glaze_helped.ahead.coordinator.Session.impl.view
  (self : ahead.coordinator.Session) : Result (Array Std.U8 64#usize) := do
  ok self.view

end glaze_helped
