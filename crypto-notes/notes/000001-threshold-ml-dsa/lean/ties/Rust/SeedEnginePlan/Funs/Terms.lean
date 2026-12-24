-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.Pick
import Rust.SeedEnginePlan.Funs.Program
import Rust.SeedEnginePlan.Funs.Store
import Rust.SeedEnginePlan.Funs.TermsDot
import Rust.SeedEnginePlan.Funs.TermsLarge
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::terms::flip_all]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.flip_all_loop.body
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← Slice.index_usize words i
    let i2 ← lift (~~~ i1)
    let s ← Slice.update words i i2
    ok (cont (iter1, s))

/-- [seed_engine::terms::flip_all]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.flip_all_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1) => terms.flip_all_loop.body iter1 words1)
    (iter, words)

/-- [seed_engine::terms::flip_all]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.flip_all
  (words : Slice Std.U64) (count : Std.Usize) : Result (Slice Std.U64) := do
  let i ← count / 64#usize
  let words1 ← terms.flip_all_loop { start := 0#usize, «end» := i } words
  let b ← core.num.Usize.is_multiple_of count 64#usize
  if b
  then ok words1
  else
    let i1 ← count % 64#usize
    let i2 ← 1#u64 <<< i1
    let i3 ← i2 - 1#u64
    let i4 ← count / 64#usize
    let i5 ← Slice.index_usize words1 i4
    let i6 ← lift (i5 ^^^ i3)
    Slice.update words1 i4 i6

/-- [seed_engine::terms::xor_into]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.xor_into_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize into i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update into i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::xor_into]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.xor_into_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => terms.xor_into_loop.body x iter1 into1)
    (iter, into)

/-- [seed_engine::terms::xor_into]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.xor_into
  (into : Slice Std.U64) (x : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  terms.xor_into_loop { start := 0#usize, «end» := i } into x

/-- [seed_engine::terms::linear]: loop body 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.linear_loop0_loop0.body
  (count : Std.Usize) (w : Std.Usize) (x : Slice Std.U64) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← c * count
    let i2 ← i1 + i
    let i3 ← Slice.index_usize x i2
    let i4 ← lift (i3 &&& 1#u64)
    let i5 ← i % 64#usize
    let i6 ← i4 <<< i5
    let i7 ← c * w
    let i8 ← i / 64#usize
    let i9 ← i7 + i8
    let (i10, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i9
    let i11 ← lift (i10 ||| i6)
    let out1 := index_mut_back i11
    ok (cont (iter1, out1))

/-- [seed_engine::terms::linear]: loop 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.linear_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) (w : Std.Usize)
  (out : alloc.vec.Vec Std.U64) (x : Slice Std.U64) (c : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.linear_loop0_loop0.body count w x c iter1 out1)
    (iter, out)

/-- [seed_engine::terms::linear]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.linear_loop0.body
  (count : Std.Usize) (w : Std.Usize) (x : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      terms.linear_loop0_loop0 { start := 0#usize, «end» := count } count w out
        x c
    ok (cont (iter1, out1))

/-- [seed_engine::terms::linear]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.linear_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) (w : Std.Usize)
  (out : alloc.vec.Vec Std.U64) (x : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.linear_loop0.body count w x iter1 out1)
    (iter, out)

/-- [seed_engine::terms::linear]: loop body 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.linear_loop1.body
  (of : Slice store.Data) (parts : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        parts i
    let d ← Slice.index_usize of w
    let s1 ← store.Data.words d
    let s2 ← terms.xor_into s s1
    let out1 := deref_mut_back s2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::linear]: loop 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.linear_loop1
  (iter : core.ops.range.Range Std.Usize) (of : Slice store.Data)
  (parts : alloc.vec.Vec program.Wire) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.linear_loop1.body of parts iter1 out1)
    (iter, out)

/-- [seed_engine::terms::linear]: loop body 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.linear_loop2_loop0.body
  (bits : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (plane : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done plane)
  | some i =>
    let i1 ← Slice.index_usize bits i
    let i2 ← Slice.index_usize plane i
    let i3 ← lift (i2 &&& i1)
    let s ← Slice.update plane i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::linear]: loop 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.linear_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U64)
  (plane : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, plane1) => terms.linear_loop2_loop0.body bits iter1 plane1)
    (iter, plane)

/-- [seed_engine::terms::linear]: loop body 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.linear_loop2.body
  (w : Std.Usize) (bits : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * w
    let i1 ← c + 1#usize
    let i2 ← i1 * w
    let (plane, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) out { start := i, «end» := i2 }
    let plane1 ←
      terms.linear_loop2_loop0 { start := 0#usize, «end» := w } bits plane
    let out1 := index_mut_back plane1
    ok (cont (iter1, out1))

/-- [seed_engine::terms::linear]: loop 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.linear_loop2
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize)
  (out : alloc.vec.Vec Std.U64) (bits : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.linear_loop2.body w bits iter1 out1)
    (iter, out)

/-- [seed_engine::terms::linear]: loop body 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.linear_loop3_loop0.body
  (w : Std.Usize) («to» : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (source : Slice Std.U64) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * step
    let i1 ← c + 1#usize
    let i2 ← i1 * step
    let plane ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) source { start := i, «end» := i2 }
    let i3 ← c * w
    let i4 ← c + 1#usize
    let i5 ← i4 * w
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) out { start := i3, «end» := i5 }
    let s1 ← wire.copy_bits s «to» plane «from» len
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [seed_engine::terms::linear]: loop 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.linear_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Std.Usize)
  (out : alloc.vec.Vec Std.U64) («to» : Std.Usize) («from» : Std.Usize)
  (len : Std.Usize) (source : Slice Std.U64) (step : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.linear_loop3_loop0.body w «to» «from» len
      source step iter1 out1)
    (iter, out)

/-- [seed_engine::terms::linear]: loop body 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.linear_loop3.body
  (v : alloc.vec.Vec program.Node) (of : Slice store.Data) (m : Std.Usize)
  (w : Std.Usize)
  (parts : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  («to» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.Usize) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, «from», len) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) parts i
    let d ← Slice.index_usize of a
    let source ← store.Data.words d
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v a
    let step ← core.num.Usize.div_ceil n.count 64#usize
    let out1 ←
      terms.linear_loop3_loop0 { start := 0#usize, «end» := m } w out «to»
        «from» len source step
    let to1 ← «to» + len
    ok (cont (iter1, out1, to1))

/-- [seed_engine::terms::linear]: loop 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.linear_loop3
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (of : Slice store.Data) (m : Std.Usize) (w : Std.Usize)
  (parts : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec Std.U64) («to» : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1, to1) => terms.linear_loop3.body v of m w parts iter1
      out1 to1)
    (iter, out, «to»)

/-- [seed_engine::terms::linear]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.linear
  (plan : program.Plan) (of : Slice store.Data) (publics : Slice store.Data)
  («at» : Std.Usize) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes «at»
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes «at»
  let w ← core.num.Usize.div_ceil n1.count 64#usize
  let n2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes «at»
  match n2.op with
  | program.Op.Drawn _ _ => ok (alloc.vec.Vec.new Std.U64)
  | program.Op.Second _ _ => ok (alloc.vec.Vec.new Std.U64)
  | program.Op.Low a =>
    let i ← m * w
    let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let d ← Slice.index_usize of a
    let x ← store.Data.wide d
    terms.linear_loop0 { start := 0#usize, «end» := m } n.count w out x
  | program.Op.Sum parts one =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        parts 0#usize
    let d ← Slice.index_usize of w1
    let s ← store.Data.words d
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let i := alloc.vec.Vec.len parts
    let out1 ← terms.linear_loop1 { start := 1#usize, «end» := i } of parts out
    if one
    then
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
      let s2 ← terms.flip_all s1 n.count
      ok (deref_mut_back s2)
    else ok out1
  | program.Op.Given => ok (alloc.vec.Vec.new Std.U64)
  | program.Op.OfSet _ => ok (alloc.vec.Vec.new Std.U64)
  | program.Op.Shown => ok (alloc.vec.Vec.new Std.U64)
  | program.Op.Xor a b =>
    let d ← Slice.index_usize of a
    let s ← store.Data.words d
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let d1 ← Slice.index_usize of b
    let s2 ← store.Data.words d1
    let s3 ← terms.xor_into s1 s2
    ok (deref_mut_back s3)
  | program.Op.Not a =>
    let d ← Slice.index_usize of a
    let s ← store.Data.words d
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s2 ← terms.flip_all s1 n.count
    ok (deref_mut_back s2)
  | program.Op.And a p =>
    let d ← Slice.index_usize of a
    let s ← store.Data.words d
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let d1 ← Slice.index_usize publics p
    let bits ← store.Data.words d1
    terms.linear_loop2 { start := 0#usize, «end» := m } w out bits
  | program.Op.Flip a p =>
    let d ← Slice.index_usize of a
    let s ← store.Data.words d
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let d1 ← Slice.index_usize publics p
    let s2 ← store.Data.words d1
    let s3 ← terms.xor_into s1 s2
    ok (deref_mut_back s3)
  | program.Op.Concat parts =>
    let i ← m * w
    let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let i1 := alloc.vec.Vec.len parts
    terms.linear_loop3 { start := 0#usize, «end» := i1 } plan.nodes of m w
      parts out 0#usize
  | program.Op.Pick «from» «by» =>
    let s := alloc.vec.Vec.deref «from»
    let d ← Slice.index_usize publics «by»
    let s1 ← store.Data.residues d
    pick.lanes plan of s s1 m
  | program.Op.Zero =>
    let i ← m * w
    alloc.vec.from_elem core.clone.CloneU64 0#u64 i

/-- [seed_engine::terms::operands]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.operands_loop.body
  (parts : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (w, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × Std.Usize × Std.Usize)) parts i
    let out1 ← alloc.vec.Vec.push out w
    ok (cont (iter1, out1))

/-- [seed_engine::terms::operands]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.operands_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (program.Wire × Std.Usize × Std.Usize))
  (out : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, out1) => terms.operands_loop.body parts iter1 out1)
    (iter, out)

/-- [seed_engine::terms::operands]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.operands
  (op : program.Op) : Result (alloc.vec.Vec program.Wire) := do
  match op with
  | program.Op.Drawn _ _ => ok (alloc.vec.Vec.new program.Wire)
  | program.Op.Second _ _ => ok (alloc.vec.Vec.new program.Wire)
  | program.Op.Low a =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ a ] : Array program.Wire
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.Op.Sum parts _ =>
    alloc.vec.CloneVec.clone program.Wire.Insts.CoreCloneClone parts
  | program.Op.Given => ok (alloc.vec.Vec.new program.Wire)
  | program.Op.OfSet _ => ok (alloc.vec.Vec.new program.Wire)
  | program.Op.Shown => ok (alloc.vec.Vec.new program.Wire)
  | program.Op.Xor a b =>
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ a, b ] : Array
        program.Wire 2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.Op.Not a =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ a ] : Array program.Wire
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.Op.And a _ =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ a ] : Array program.Wire
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.Op.Flip a _ =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ a ] : Array program.Wire
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.Op.Concat parts =>
    let i := alloc.vec.Vec.len parts
    let out := alloc.vec.Vec.with_capacity program.Wire i
    let i1 := alloc.vec.Vec.len parts
    terms.operands_loop { start := 0#usize, «end» := i1 } parts out
  | program.Op.Pick «from» _ =>
    alloc.vec.CloneVec.clone program.Wire.Insts.CoreCloneClone «from»
  | program.Op.Zero => ok (alloc.vec.Vec.new program.Wire)

/-- [seed_engine::terms::form]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop0.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop0.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop1.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop1
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop1.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop2.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop2
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop2.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop3.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop3
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop3.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop4.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop4
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop4.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop5.body
  (v : alloc.vec.Vec store.Data) («at» : Std.Usize) (w : Std.Usize)
  (phi : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← phi >>> c
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let i2 ← c * w
      let i3 ← c + 1#usize
      let i4 ← i3 * w
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) out { start := i2, «end» := i4 }
      let d ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
          v «at»
      let s1 ← store.Data.words d
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      let out1 := index_mut_back s2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::terms::form]: loop 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop5
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec store.Data)
  («at» : Std.Usize) (w : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (phi : Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.form_loop5.body v «at» w phi iter1 out1)
    (iter, out)

/-- [seed_engine::terms::form]: loop body 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop6.body
  (store1 : store.Store) («at» : Std.Usize) (w : Std.Usize) (phi : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (store.Store × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, out))
  | some c =>
    let i ← phi >>> c
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let i2 ← c * w
      let i3 ← c + 1#usize
      let i4 ← i3 * w
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U64) out { start := i2, «end» := i4 }
      let d ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
          store1.values «at»
      let s1 ← store.Data.words d
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      let out1 := index_mut_back s2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::terms::form]: loop 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop6
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  («at» : Std.Usize) (w : Std.Usize) (out : alloc.vec.Vec Std.U64)
  (phi : Std.U8) :
  Result (store.Store × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => terms.form_loop6.body store1 «at» w phi iter1 out1)
    (iter, out)

/-- [seed_engine::terms::form]: loop body 7:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop7.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 7:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop7
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop7.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 8:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop8.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 8:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop8
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop8.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 9:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop9.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 9:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop9
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop9.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 10:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop10.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 10:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop10
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop10.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 11:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop11.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 11:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop11
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop11.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 12:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop12.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 12:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop12
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop12.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 13:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop13.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 13:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop13
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop13.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]: loop body 14:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.form_loop14.body
  (store1 : store.Store) (reads : alloc.vec.Vec program.Wire)
  (iter : core.ops.range.Range Std.Usize) (knows : Bool) (there : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool)
    (store.Store × Bool × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (store1, knows, there))
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Wire)
        reads i
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store1.points w
    let b ← store.Data.is_some d
    let (knows1, iter2, b1) ←
      if b
      then
        do
        let b2 : Bool ←
          if knows
          then
            do
            let w1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                program.Wire) reads i
            let d1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                store.Data) store1.values w1
            store.Data.is_some d1
          else ok true
        ok (knows, iter1, b2)
      else ok (knows, iter1, false)
    ok (cont (iter2, knows1, there && b1))

/-- [seed_engine::terms::form]: loop 14:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.form_loop14
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store) (knows : Bool)
  (reads : alloc.vec.Vec program.Wire) (there : Bool) :
  Result (store.Store × Bool × Bool)
  := do
  loop
    (fun (iter1, knows1, there1) => terms.form_loop14.body store1 reads iter1
      knows1 there1)
    (iter, knows, there)

/-- [seed_engine::terms::form]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.form
  (plan : program.Plan) (store1 : store.Store) («at» : Std.Usize)
  (e : small.Small) (me : Std.Usize) :
  Result (Bool × store.Store)
  := do
  let node ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
      plan.nodes «at»
  let i ← node.known >>> me
  let i1 ← lift (i &&& 1#u32)
  let w ← core.num.Usize.div_ceil node.count 64#usize
  match node.op with
  | program.Op.Drawn _ _ =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop0 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Second _ _ =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop1 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Low _ =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop2 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Sum _ _ =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop3 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Given =>
    let reads ← terms.operands program.Op.Given
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop4 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.OfSet set =>
    if i1 = 1#u32
    then
      let d ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
          store1.values «at»
      let b ← store.Data.is_some d
      if b
      then
        let i2 ← e.m * w
        let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
        let i3 ← keys.Terms.slot plan.terms node.slot
        let phi ← small.Small.phi_at e set me i3
        let out1 ←
          terms.form_loop5 { start := 0#usize, «end» := e.m } store1.values
            «at» w out phi
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store1.points «at»
        let v := index_mut_back (store.Data.Words out1)
        ok (true, { store1 with points := v })
      else ok (false, store1)
    else
      let i2 ← e.m * w
      let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
      let i3 ← keys.Terms.slot plan.terms node.slot
      let phi ← small.Small.phi_at e set me i3
      let (store2, out1) ←
        terms.form_loop6 { start := 0#usize, «end» := e.m } store1 «at» w out
          phi
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      let v := index_mut_back (store.Data.Words out1)
      ok (true, { store2 with points := v })
  | program.Op.Shown =>
    let reads ← terms.operands program.Op.Shown
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop7 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Xor _ _ =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop8 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Not _ =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop9 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.And _ p =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop10 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store2.publics p
    let b ← store.Data.is_some d
    if there && b
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Flip _ p =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop11 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store2.publics p
    let b ← store.Data.is_some d
    if there && b
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Concat _ =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop12 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Pick _ p =>
    let reads ← terms.operands node.op
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop13 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        store2.publics p
    let b ← store.Data.is_some d
    if there && b
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)
  | program.Op.Zero =>
    let reads ← terms.operands program.Op.Zero
    let i2 := alloc.vec.Vec.len reads
    let (store2, knows, there) ←
      terms.form_loop14 { start := 0#usize, «end» := i2 } store1 (i1 = 1#u32)
        reads true
    if there
    then
      let s := alloc.vec.Vec.deref store2.points
      let s1 := alloc.vec.Vec.deref store2.publics
      let v ← terms.linear plan s s1 «at» e.m
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) store2.points «at»
      if knows
      then
        let s2 := alloc.vec.Vec.deref store2.values
        let s3 := alloc.vec.Vec.deref store2.publics
        let v1 ← terms.linear plan s2 s3 «at» 1#usize
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store2.values «at»
        let v2 := index_mut_back (store.Data.Words v)
        let v3 := index_mut_back1 (store.Data.Words v1)
        ok (true, { store2 with points := v2, values := v3 })
      else
        let v1 := index_mut_back (store.Data.Words v)
        ok (true, { store2 with points := v1 })
    else ok (false, store2)

/-- [seed_engine::terms::{seed_engine::terms::Part}::pad_bytes]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.Part.pad_bytes (self : terms.Part) : Result Std.Usize := do
  match self with
  | terms.Part.Bytes x => ok (alloc.vec.Vec.len x)
  | terms.Part.Values x => let i := alloc.vec.Vec.len x
                           3#usize * i
  | terms.Part.Wide x n => let i := alloc.vec.Vec.len x
                           wire.bytes i n
  | terms.Part.Primes x => let i := alloc.vec.Vec.len x
                           8#usize * i
  | terms.Part.Short x => let i := alloc.vec.Vec.len x
                          2#usize * i
  | terms.Part.Large x => let i := alloc.vec.Vec.len x
                          8#usize * i

/-- [seed_engine::terms::join_wide]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.join_wide_loop.body
  (y : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::join_wide]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.join_wide_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => terms.join_wide_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::join_wide]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.join_wide
  (x : Slice Std.U64) (y : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  terms.join_wide_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::{seed_engine::terms::Part}::join]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.Part.join_loop0.body
  (y : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) y i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) x
        i
    let i3 ← lift (i2 ^^^ i1)
    let x1 := index_mut_back i3
    ok (cont (iter1, x1))

/-- [seed_engine::terms::{seed_engine::terms::Part}::join]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.Part.join_loop0
  (iter : core.ops.range.Range Std.Usize) (y : alloc.vec.Vec Std.U8)
  (x : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, x1) => terms.Part.join_loop0.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::{seed_engine::terms::Part}::join]: loop body 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.Part.join_loop1.body
  (y : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) y i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) x
        i
    let x1 := index_mut_back i3
    ok (cont (iter1, x1))

/-- [seed_engine::terms::{seed_engine::terms::Part}::join]: loop 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.Part.join_loop1
  (iter : core.ops.range.Range Std.Usize) (y : alloc.vec.Vec Std.U32)
  (x : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, x1) => terms.Part.join_loop1.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::{seed_engine::terms::Part}::join]: loop body 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.Part.join_loop2.body
  (y : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) y i
    let i3 ← fp.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) x
        i
    let x1 := index_mut_back i3
    ok (cont (iter1, x1))

/-- [seed_engine::terms::{seed_engine::terms::Part}::join]: loop 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.Part.join_loop2
  (iter : core.ops.range.Range Std.Usize) (y : alloc.vec.Vec Std.U32)
  (x : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, x1) => terms.Part.join_loop2.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::{seed_engine::terms::Part}::join]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.Part.join
  (self : terms.Part) (other : terms.Part) : Result terms.Part := do
  match self with
  | terms.Part.Bytes x =>
    match other with
    | terms.Part.Bytes y =>
      let i := alloc.vec.Vec.len x
      let x1 ← terms.Part.join_loop0 { start := 0#usize, «end» := i } y x
      ok (terms.Part.Bytes x1)
    | terms.Part.Values _ => fail panic
    | terms.Part.Wide _ _ => fail panic
    | terms.Part.Primes _ => fail panic
    | terms.Part.Short _ => fail panic
    | terms.Part.Large _ => fail panic
  | terms.Part.Values x =>
    match other with
    | terms.Part.Bytes _ => fail panic
    | terms.Part.Values y =>
      let i := alloc.vec.Vec.len x
      let x1 ← terms.Part.join_loop1 { start := 0#usize, «end» := i } y x
      ok (terms.Part.Values x1)
    | terms.Part.Wide _ _ => fail panic
    | terms.Part.Primes _ => fail panic
    | terms.Part.Short _ => fail panic
    | terms.Part.Large _ => fail panic
  | terms.Part.Wide x i =>
    match other with
    | terms.Part.Bytes _ => fail panic
    | terms.Part.Values _ => fail panic
    | terms.Part.Wide y _ =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
      let s1 := alloc.vec.Vec.deref y
      let s2 ← terms.join_wide s s1
      let x1 := deref_mut_back s2
      ok (terms.Part.Wide x1 i)
    | terms.Part.Primes _ => fail panic
    | terms.Part.Short _ => fail panic
    | terms.Part.Large _ => fail panic
  | terms.Part.Primes _ => fail panic
  | terms.Part.Short x =>
    match other with
    | terms.Part.Bytes _ => fail panic
    | terms.Part.Values _ => fail panic
    | terms.Part.Wide _ _ => fail panic
    | terms.Part.Primes _ => fail panic
    | terms.Part.Short y =>
      let i := alloc.vec.Vec.len x
      let x1 ← terms.Part.join_loop2 { start := 0#usize, «end» := i } y x
      ok (terms.Part.Short x1)
    | terms.Part.Large _ => fail panic
  | terms.Part.Large _ => fail panic

/-- [seed_engine::terms::{impl core::ops::drop::Drop for seed_engine::terms::Part}::drop]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.Part.Insts.CoreOpsDropDrop.drop
  (self : terms.Part) : Result terms.Part := do
  match self with
  | terms.Part.Bytes x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) x
    ok (terms.Part.Bytes x1)
  | terms.Part.Values x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) x
    ok (terms.Part.Values x1)
  | terms.Part.Wide x i =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) x
    ok (terms.Part.Wide x1 i)
  | terms.Part.Primes x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) x
    ok (terms.Part.Primes x1)
  | terms.Part.Short x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) x
    ok (terms.Part.Short x1)
  | terms.Part.Large x =>
    let x1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) x
    ok (terms.Part.Large x1)

/-- Trait implementation: [seed_engine::terms::{impl core::ops::drop::Drop for seed_engine::terms::Part}]
    Source: 'seed-engine/src/terms.rs' -/
@[reducible]
def _root_.seed_engine.terms.Part.Insts.CoreOpsDropDrop : core.ops.drop.Drop terms.Part := {
  drop := terms.Part.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::terms::RUN]
    Source: 'seed-engine/src/terms.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.terms.RUN : Std.Usize := 32#usize

/-- [seed_engine::terms::add_plain]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_plain_loop.body
  (x : Slice Std.U64) (h : Std.U32) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← h >>> c
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 ← c * w
      let i3 ← c + 1#usize
      let i4 ← i3 * w
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) x
          { start := i2, «end» := i4 }
      let out1 ← terms.xor_into out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::terms::add_plain]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_plain_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) (h : Std.U32) (w : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.add_plain_loop.body x h w iter1 out1)
    (iter, out)

/-- [seed_engine::terms::add_plain]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_plain
  (out : Slice Std.U64) (x : Slice Std.U64) (h : Std.U32) (m : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let w := Slice.len out
  terms.add_plain_loop { start := 0#usize, «end» := m } out x h w

/-- [seed_engine::terms::add_product]: loop body 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_product_loop0_loop0_loop0.body
  (y : Slice Std.U64) (h : Std.U32) (w : Std.Usize) («from» : Std.Usize)
  (len : Std.Usize) (a : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i ← a + b
    let i1 ← h >>> i
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut sum)
      let i3 ← b * w
      let i4 ← i3 + «from»
      let i5 ← b * w
      let i6 ← i5 + «from»
      let i7 ← i6 + len
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) y
          { start := i4, «end» := i7 }
      let s2 ← terms.xor_into s s1
      let sum1 := to_slice_mut_back s2
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [seed_engine::terms::add_product]: loop 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_product_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U64) (h : Std.U32)
  (w : Std.Usize) («from» : Std.Usize) (len : Std.Usize) (a : Std.Usize)
  (sum : Array Std.U64 32#usize) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, sum1) => terms.add_product_loop0_loop0_loop0.body y h w «from»
      len a iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::add_product]: loop body 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_product_loop0_loop0_loop1.body
  (sum : Array Std.U64 32#usize) (plane : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize plane i
    let i2 ← Array.index_usize sum i
    let i3 ← lift (i1 &&& i2)
    let i4 ← Slice.index_usize into i
    let i5 ← lift (i4 ^^^ i3)
    let s ← Slice.update into i i5
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_product]: loop 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_product_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 32#usize)
  (plane : Slice Std.U64) (into : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => terms.add_product_loop0_loop0_loop1.body sum plane
      iter1 into1)
    (iter, into)

/-- [seed_engine::terms::add_product]: loop body 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_product_loop0_loop0.body
  (x : Slice Std.U64) (y : Slice Std.U64) (h : Std.U32) (m : Std.Usize)
  (w : Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let sum := Array.repeat 32#usize 0#u64
    let sum1 ←
      terms.add_product_loop0_loop0_loop0 { start := 0#usize, «end» := m } y h
        w «from» len a sum
    let i ← a * w
    let i1 ← i + «from»
    let i2 ← a * w
    let i3 ← i2 + «from»
    let i4 ← i3 + len
    let plane ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i1, «end» := i4 }
    let i5 ← «from» + len
    let (into, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
        { start := «from», «end» := i5 }
    let into1 ←
      terms.add_product_loop0_loop0_loop1 { start := 0#usize, «end» := len }
        sum1 plane into
    let out1 := index_mut_back into1
    ok (cont (iter1, out1))

/-- [seed_engine::terms::add_product]: loop 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_product_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) (y : Slice Std.U64) (h : Std.U32) (m : Std.Usize)
  (w : Std.Usize) («from» : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.add_product_loop0_loop0.body x y h m w «from»
      len iter1 out1)
    (iter, out)

/-- [seed_engine::terms::add_product]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_product_loop0.body
  (x : Slice Std.U64) (y : Slice Std.U64) (h : Std.U32) (m : Std.Usize)
  (w : Std.Usize) (out : Slice Std.U64) («from» : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.Usize) (Slice Std.U64))
  := do
  if «from» < w
  then
    let i ← w - «from»
    let len ← if i < terms.RUN
              then w - «from»
              else ok terms.RUN
    let out1 ←
      terms.add_product_loop0_loop0 { start := 0#usize, «end» := m } out x y h
        m w «from» len
    let from1 ← «from» + len
    ok (cont (out1, from1))
  else ok (done out)

/-- [seed_engine::terms::add_product]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_product_loop0
  (out : Slice Std.U64) (x : Slice Std.U64) (y : Slice Std.U64) (h : Std.U32)
  (m : Std.Usize) (w : Std.Usize) («from» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (out1, from1) => terms.add_product_loop0.body x y h m w out1 from1)
    (out, «from»)

/-- [seed_engine::terms::add_product]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_product
  (out : Slice Std.U64) (x : Slice Std.U64) (y : Slice Std.U64) (h : Std.U32)
  (m : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let w := Slice.len out
  terms.add_product_loop0 out x y h m w 0#usize

/-- [seed_engine::terms::bits]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.bits_loop.body
  (store1 : store.Store) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (m : Std.Usize) (h : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let d ← store.Store.point store1 a
    let s1 ← store.Data.words d
    let d1 ← store.Store.point store1 b
    let s2 ← store.Data.words d1
    let s3 ← terms.add_product s s1 s2 h m
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::bits]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.bits_loop
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (m : Std.Usize)
  (h : Std.U32) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.bits_loop.body store1 v m h iter1 out1)
    (iter, out)

/-- [seed_engine::terms::bits]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.bits
  (store1 : store.Store) (step : program.Step) (form : program.Form)
  (m : Std.Usize) (h : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← core.num.Usize.div_ceil step.count 64#usize
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out1 ←
    match step.dot with
    | none => ok out
    | some d =>
      do
      let s ← lift (Array.to_slice (Array.make 1#usize [ h ]))
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let s2 ← terms.dot.bits store1 d m s s1
      ok (deref_mut_back s2)
  let i1 := alloc.vec.Vec.len form.products
  let out2 ←
    terms.bits_loop { start := 0#usize, «end» := i1 } store1 form.products m h
      out1
  let out3 ←
    match form.linear with
    | none => ok out2
    | some a =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out2)
      let d ← store.Store.point store1 a
      let s1 ← store.Data.words d
      let s2 ← terms.add_plain s s1 h m
      ok (deref_mut_back s2)
  let out4 ←
    match step.mask with
    | none => ok out3
    | some mask =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out3)
      let d ← store.Store.point store1 mask
      let s1 ← store.Data.words d
      let s2 ← terms.add_plain s s1 h m
      ok (deref_mut_back s2)
  let i2 := alloc.vec.Vec.len out4
  let i3 ← 8#usize * i2
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i3
  let s := alloc.vec.Vec.deref out4
  let bytes1 ← wire.put_bits bytes s step.count
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) out4
  ok bytes1

/-- [seed_engine::terms::evaluate]: loop body 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop0_loop0.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (core.num.U32.wrapping_mul i1 i2)
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i5 ← lift (core.num.U32.wrapping_add i3 i4)
    let i6 ← fp.reduce i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i6
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop0_loop0.body a b iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop0.body
  (store1 : store.Store) (count : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d ← store.Store.point store1 w
    let a ← store.Data.residues d
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d1 ← store.Store.point store1 w1
    let b ← store.Data.residues d1
    let out1 ←
      terms.evaluate_loop0_loop0 { start := 0#usize, «end» := count } out a b
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop0
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (count : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop0.body store1 count v iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]: loop body 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop1_loop0.body
  (a : Slice fp.P) (b : Slice fp.P) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P))
    (alloc.vec.Vec fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) out i
    let p1 ← Slice.index_usize a i
    let p2 ← Slice.index_usize b i
    let p3 ← fp.P.times p1 p2
    let p4 ← fp.P.plus p p3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.P) out
        i
    let out1 := index_mut_back p4
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.P)
  (a : Slice fp.P) (b : Slice fp.P) :
  Result (alloc.vec.Vec fp.P)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop1_loop0.body a b iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]: loop body 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop1.body
  (store1 : store.Store) (count : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fp.P))
    (alloc.vec.Vec fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d ← store.Store.point store1 w
    let a ← store.Data.p d
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d1 ← store.Store.point store1 w1
    let b ← store.Data.p d1
    let out1 ←
      terms.evaluate_loop1_loop0 { start := 0#usize, «end» := count } out a b
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop1
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (count : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (out : alloc.vec.Vec fp.P) :
  Result (alloc.vec.Vec fp.P)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop1.body store1 count v iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]: loop body 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop2_loop0.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize a i
    let i3 ← Slice.index_usize b i
    let i4 ← mldsa.ring.mul i2 i3
    let i5 ← mldsa.ring.add i1 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop2_loop0.body a b iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]: loop body 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop2.body
  (store1 : store.Store) (count : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d ← store.Store.point store1 w
    let a ← store.Data.residues d
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d1 ← store.Store.point store1 w1
    let b ← store.Data.residues d1
    let out1 ←
      terms.evaluate_loop2_loop0 { start := 0#usize, «end» := count } out a b
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop2
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (count : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop2.body store1 count v iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]: loop body 7:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop3_loop0.body
  (a : Slice k.K) (b : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) out i
    let k2 ← Slice.index_usize a i
    let k3 ← Slice.index_usize b i
    let k4 ← k.K.times k2 k3
    let k5 ← k.K.plus k1 k4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) out i
    let out1 := index_mut_back k5
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 7:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec k.K)
  (a : Slice k.K) (b : Slice k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop3_loop0.body a b iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]: loop body 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop3.body
  (store1 : store.Store) (count : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K))
    (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d ← store.Store.point store1 w
    let a ← store.Data.k d
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d1 ← store.Store.point store1 w1
    let b ← store.Data.k d1
    let out1 ←
      terms.evaluate_loop3_loop0 { start := 0#usize, «end» := count } out a b
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop3
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (count : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (out : alloc.vec.Vec k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop3.body store1 count v iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]: loop body 9:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop4_loop0.body
  (a : Slice fq.F) (b : Slice fq.F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) out i
    let f1 ← Slice.index_usize a i
    let f2 ← Slice.index_usize b i
    let f3 ← fq.F.times f1 f2
    let f4 ← fq.F.plus f f3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) out
        i
    let out1 := index_mut_back f4
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 9:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop4_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F)
  (a : Slice fq.F) (b : Slice fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop4_loop0.body a b iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]: loop body 8:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.evaluate_loop4.body
  (store1 : store.Store) (count : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d ← store.Store.point store1 w
    let a ← store.Data.f d
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d1 ← store.Store.point store1 w1
    let b ← store.Data.f d1
    let out1 ←
      terms.evaluate_loop4_loop0 { start := 0#usize, «end» := count } out a b
    ok (cont (iter1, out1))

/-- [seed_engine::terms::evaluate]: loop 8:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.evaluate_loop4
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (count : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (out : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, out1) => terms.evaluate_loop4.body store1 count v iter1 out1)
    (iter, out)

/-- [seed_engine::terms::evaluate]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.evaluate
  (store1 : store.Store) (ring : program.Ring) (count : Std.Usize)
  (form : program.Form) :
  Result store.Data
  := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Short
  if b
  then
    let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
    let out1 ←
      match form.linear with
      | none => ok out
      | some a =>
        do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
        let d ← store.Store.point store1 a
        let s1 ← store.Data.residues d
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
        ok (deref_mut_back s2)
    let i := alloc.vec.Vec.len form.products
    let out2 ←
      terms.evaluate_loop0 { start := 0#usize, «end» := i } store1 count
        form.products out1
    ok (store.Data.Residues out2)
  else
    let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.P26
    if b1
    then
      let out ← alloc.vec.from_elem fp.P.Insts.CoreCloneClone fp.P.ZERO count
      let out1 ←
        match form.linear with
        | none => ok out
        | some a =>
          do
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
          let d ← store.Store.point store1 a
          let s1 ← store.Data.p d
          let s2 ←
            core.slice.Slice.copy_from_slice fp.P.Insts.CoreMarkerCopy s s1
          ok (deref_mut_back s2)
      let i := alloc.vec.Vec.len form.products
      let out2 ←
        terms.evaluate_loop1 { start := 0#usize, «end» := i } store1 count
          form.products out1
      ok (store.Data.P out2)
    else
      let b2 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Residue
      if b2
      then
        let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
        let out1 ←
          match form.linear with
          | none => ok out
          | some a =>
            do
            let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
            let d ← store.Store.point store1 a
            let s1 ← store.Data.residues d
            let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
            ok (deref_mut_back s2)
        let i := alloc.vec.Vec.len form.products
        let out2 ←
          terms.evaluate_loop2 { start := 0#usize, «end» := i } store1 count
            form.products out1
        ok (store.Data.Residues out2)
      else
        let b3 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.K
        if b3
        then
          let out ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ZERO count
          let out1 ←
            match form.linear with
            | none => ok out
            | some a =>
              do
              let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
              let d ← store.Store.point store1 a
              let s1 ← store.Data.k d
              let s2 ←
                core.slice.Slice.copy_from_slice k.K.Insts.CoreMarkerCopy s s1
              ok (deref_mut_back s2)
          let i := alloc.vec.Vec.len form.products
          let out2 ←
            terms.evaluate_loop3 { start := 0#usize, «end» := i } store1 count
              form.products out1
          ok (store.Data.K out2)
        else
          let out ←
            alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO count
          let out1 ←
            match form.linear with
            | none => ok out
            | some a =>
              do
              let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
              let d ← store.Store.point store1 a
              let s1 ← store.Data.f d
              let s2 ←
                core.slice.Slice.copy_from_slice fq.F.Insts.CoreMarkerCopy s s1
              ok (deref_mut_back s2)
          let i := alloc.vec.Vec.len form.products
          let out2 ←
            terms.evaluate_loop4 { start := 0#usize, «end» := i } store1 count
              form.products out1
          ok (store.Data.F out2)

/-- [seed_engine::terms::add_short]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_short_loop.body
  (y : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← fp.add i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_short]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_short_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (y : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => terms.add_short_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::add_short]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_short
  (x : Slice Std.U32) (y : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len x
  terms.add_short_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::points_of]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.points_of
  (store1 : store.Store) (step : program.Step) : Result store.Data := do
  match step.form with
  | none => ok store.Data.None
  | some form =>
    let out ← terms.evaluate store1 step.ring step.count form
    match step.dot with
    | none => ok out
    | some d =>
      match out with
      | store.Data.None => ok store.Data.None
      | store.Data.Words _ => ok out
      | store.Data.Residues x =>
        let o ← core.option.Option.as_ref step.inner
        let sums ← terms.dot.shorts store1 d o
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
        let s1 := alloc.vec.Vec.deref sums
        let s2 ← terms.add_short s s1
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) sums
        let x1 := deref_mut_back s2
        ok (store.Data.Residues x1)
      | store.Data.K _ => ok out
      | store.Data.F _ => ok out
      | store.Data.Wide _ => ok out
      | store.Data.L _ => ok out
      | store.Data.Six _ => ok out
      | store.Data.P _ => ok out
      | store.Data.Large _ => ok out

/-- [seed_engine::terms::weigh_short]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_short_loop0.body
  (x : store.Data) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ← store.Data.p x
    let p ← Slice.index_usize s i
    let s1 ← lift (Array.to_slice p)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s1
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh_short]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_short_loop0
  (iter : core.ops.range.Range Std.Usize) (x : store.Data)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_short_loop0.body x iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh_short]: loop body 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_short_loop1.body
  (mask : store.Data) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let s ← store.Data.residues mask
    let i2 ← Slice.index_usize s i
    let i3 ← fp.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh_short]: loop 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_short_loop1
  (iter : core.ops.range.Range Std.Usize) (mask : store.Data)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_short_loop1.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh_short]: loop body 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_short_loop2.body
  (mask : store.Data) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let s ← store.Data.p mask
    let i2 ← i / fp.DEGREE
    let i3 ← i % fp.DEGREE
    let p ← Slice.index_usize s i2
    let i4 ← Array.index_usize p i3
    let i5 ← fp.sub i1 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh_short]: loop 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_short_loop2
  (iter : core.ops.range.Range Std.Usize) (mask : store.Data)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_short_loop2.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh_short]: loop body 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_short_loop3.body
  (weight : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← fp.mul i1 weight
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh_short]: loop 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_short_loop3
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_short_loop3.body weight iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh_short]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.weigh_short
  (x : store.Data) (mask : store.Data) (weight : Std.U32) :
  Result terms.Part
  := do
  let s ← store.Data.residues x
  let i := Slice.len s
  let s1 ← store.Data.p x
  let i1 := Slice.len s1
  let i2 ← fp.DEGREE * i1
  let i3 ← i + i2
  let out := alloc.vec.Vec.with_capacity Std.U32 i3
  let s2 ← store.Data.residues x
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s2
  let s3 ← store.Data.p x
  let i4 := Slice.len s3
  let out2 ← terms.weigh_short_loop0 { start := 0#usize, «end» := i4 } x out1
  let s4 ← store.Data.residues mask
  let i5 := Slice.len s4
  let out3 ←
    terms.weigh_short_loop1 { start := 0#usize, «end» := i5 } mask out2
  let s5 ← store.Data.p mask
  let i6 := Slice.len s5
  let i7 ← fp.DEGREE * i6
  let out4 ←
    terms.weigh_short_loop2 { start := 0#usize, «end» := i7 } mask out3
  let i8 := alloc.vec.Vec.len out4
  let out5 ←
    terms.weigh_short_loop3 { start := 0#usize, «end» := i8 } weight out4
  ok (terms.Part.Short out5)

/-- [seed_engine::terms::weigh]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop0.body
  (mask : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize mask i
    let i3 ← mldsa.ring.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (mask : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop0.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop1.body
  (residue : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← mldsa.ring.mul i1 residue
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop1
  (iter : core.ops.range.Range Std.Usize) (residue : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop1.body residue iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop2.body
  (mask : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize mask i
    let i3 ← mldsa.ring.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop2
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (mask : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop2.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop3.body
  (residue : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← mldsa.ring.mul i1 residue
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop3
  (iter : core.ops.range.Range Std.Usize) (residue : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop3.body residue iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop4.body
  (mask : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize mask i
    let i3 ← mldsa.ring.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop4
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (mask : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop4.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop5.body
  (residue : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← mldsa.ring.mul i1 residue
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop5
  (iter : core.ops.range.Range Std.Usize) (residue : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop5.body residue iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop6.body
  (x : alloc.vec.Vec k.K) (small1 : k.K) (mask : Slice k.K)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← core.slice.Slice.is_empty mask
    let value ←
      if b
      then alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) x i
      else
        do
        let k1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) x i
        let k2 ← Slice.index_usize mask i
        k.K.plus k1 k2
    let k1 ← k.K.times value small1
    let out1 ← k.K.encode k1 out
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop6
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec k.K)
  (small1 : k.K) (out : alloc.vec.Vec Std.U8) (mask : Slice k.K) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop6.body x small1 mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 7:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop7.body
  (x : alloc.vec.Vec fq.F) (residue : Std.U32) (mask : Slice fq.F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← core.slice.Slice.is_empty mask
    let value ←
      if b
      then alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) x i
      else
        do
        let f ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) x i
        let f1 ← Slice.index_usize mask i
        fq.F.minus f f1
    let f ← fq.F.scale value residue
    let s ← lift (Array.to_slice f)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 7:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop7
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec fq.F)
  (residue : Std.U32) (out : alloc.vec.Vec Std.U32) (mask : Slice fq.F) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop7.body x residue mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 8:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop8.body
  (mask : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize mask i
    let i3 ← mldsa.ring.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 8:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop8
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (mask : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop8.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 9:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop9.body
  (residue : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← mldsa.ring.mul i1 residue
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 9:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop9
  (iter : core.ops.range.Range Std.Usize) (residue : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop9.body residue iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 10:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop10.body
  (mask : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize mask i
    let i3 ← mldsa.ring.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 10:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop10
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (mask : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop10.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 11:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop11.body
  (residue : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← mldsa.ring.mul i1 residue
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 11:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop11
  (iter : core.ops.range.Range Std.Usize) (residue : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop11.body residue iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 12:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop12.body
  (mask : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize mask i
    let i3 ← mldsa.ring.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 12:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop12
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (mask : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop12.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 13:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop13.body
  (residue : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← mldsa.ring.mul i1 residue
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 13:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop13
  (iter : core.ops.range.Range Std.Usize) (residue : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop13.body residue iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 14:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop14.body
  (mask : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize mask i
    let i3 ← mldsa.ring.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 14:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop14
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (mask : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop14.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 15:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop15.body
  (residue : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← mldsa.ring.mul i1 residue
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 15:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop15
  (iter : core.ops.range.Range Std.Usize) (residue : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop15.body residue iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 16:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop16.body
  (mask : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← Slice.index_usize mask i
    let i3 ← mldsa.ring.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 16:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop16
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (mask : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop16.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]: loop body 17:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_loop17.body
  (residue : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← mldsa.ring.mul i1 residue
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh]: loop 17:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_loop17
  (iter : core.ops.range.Range Std.Usize) (residue : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_loop17.body residue iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.weigh
  (x : store.Data) (mask : store.Data) (small1 : k.K) (residue : Std.U32) :
  Result terms.Part
  := do
  match x with
  | store.Data.None =>
    let s ← store.Data.residues store.Data.None
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let mask1 ← store.Data.residues mask
    let i := Slice.len mask1
    let out1 ← terms.weigh_loop0 { start := 0#usize, «end» := i } out mask1
    let i1 := alloc.vec.Vec.len out1
    let out2 ← terms.weigh_loop1 { start := 0#usize, «end» := i1 } residue out1
    ok (terms.Part.Values out2)
  | store.Data.Words _ =>
    let s ← store.Data.residues x
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let mask1 ← store.Data.residues mask
    let i := Slice.len mask1
    let out1 ← terms.weigh_loop2 { start := 0#usize, «end» := i } out mask1
    let i1 := alloc.vec.Vec.len out1
    let out2 ← terms.weigh_loop3 { start := 0#usize, «end» := i1 } residue out1
    ok (terms.Part.Values out2)
  | store.Data.Residues _ =>
    let s ← store.Data.residues x
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let mask1 ← store.Data.residues mask
    let i := Slice.len mask1
    let out1 ← terms.weigh_loop4 { start := 0#usize, «end» := i } out mask1
    let i1 := alloc.vec.Vec.len out1
    let out2 ← terms.weigh_loop5 { start := 0#usize, «end» := i1 } residue out1
    ok (terms.Part.Values out2)
  | store.Data.K x1 =>
    let i := alloc.vec.Vec.len x1
    let i1 ← 32#usize * i
    let out := alloc.vec.Vec.with_capacity Std.U8 i1
    let mask1 ← store.Data.k mask
    let i2 := alloc.vec.Vec.len x1
    let out1 ←
      terms.weigh_loop6 { start := 0#usize, «end» := i2 } x1 small1 out mask1
    ok (terms.Part.Bytes out1)
  | store.Data.F x1 =>
    let i := alloc.vec.Vec.len x1
    let i1 ← fq.DEGREE * i
    let out := alloc.vec.Vec.with_capacity Std.U32 i1
    let mask1 ← store.Data.f mask
    let i2 := alloc.vec.Vec.len x1
    let out1 ←
      terms.weigh_loop7 { start := 0#usize, «end» := i2 } x1 residue out mask1
    ok (terms.Part.Values out1)
  | store.Data.Wide _ =>
    let s ← store.Data.residues x
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let mask1 ← store.Data.residues mask
    let i := Slice.len mask1
    let out1 ← terms.weigh_loop8 { start := 0#usize, «end» := i } out mask1
    let i1 := alloc.vec.Vec.len out1
    let out2 ← terms.weigh_loop9 { start := 0#usize, «end» := i1 } residue out1
    ok (terms.Part.Values out2)
  | store.Data.L _ =>
    let s ← store.Data.residues x
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let mask1 ← store.Data.residues mask
    let i := Slice.len mask1
    let out1 ← terms.weigh_loop10 { start := 0#usize, «end» := i } out mask1
    let i1 := alloc.vec.Vec.len out1
    let out2 ←
      terms.weigh_loop11 { start := 0#usize, «end» := i1 } residue out1
    ok (terms.Part.Values out2)
  | store.Data.Six _ =>
    let s ← store.Data.residues x
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let mask1 ← store.Data.residues mask
    let i := Slice.len mask1
    let out1 ← terms.weigh_loop12 { start := 0#usize, «end» := i } out mask1
    let i1 := alloc.vec.Vec.len out1
    let out2 ←
      terms.weigh_loop13 { start := 0#usize, «end» := i1 } residue out1
    ok (terms.Part.Values out2)
  | store.Data.P _ =>
    let s ← store.Data.residues x
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let mask1 ← store.Data.residues mask
    let i := Slice.len mask1
    let out1 ← terms.weigh_loop14 { start := 0#usize, «end» := i } out mask1
    let i1 := alloc.vec.Vec.len out1
    let out2 ←
      terms.weigh_loop15 { start := 0#usize, «end» := i1 } residue out1
    ok (terms.Part.Values out2)
  | store.Data.Large _ =>
    let s ← store.Data.residues x
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let mask1 ← store.Data.residues mask
    let i := Slice.len mask1
    let out1 ← terms.weigh_loop16 { start := 0#usize, «end» := i } out mask1
    let i1 := alloc.vec.Vec.len out1
    let out2 ←
      terms.weigh_loop17 { start := 0#usize, «end» := i1 } residue out1
    ok (terms.Part.Values out2)

/-- [seed_engine::terms::weighed]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.weighed
  (ring : program.Ring) (x : store.Data) (mask : store.Data) (w : terms.Weight)
  :
  Result terms.Part
  := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Short
  if b
  then terms.weigh_short x mask w.short
  else
    let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.P26
    if b1
    then terms.weigh_short x mask w.short
    else terms.weigh x mask w.k w.residue

/-- [seed_engine::terms::{impl core::clone::Clone for seed_engine::terms::Weight}::clone]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.Weight.Insts.CoreCloneClone.clone
  (self : terms.Weight) : Result terms.Weight := do
  ok self

/-- Trait implementation: [seed_engine::terms::{impl core::clone::Clone for seed_engine::terms::Weight}]
    Source: 'seed-engine/src/terms.rs' -/
@[reducible]
def _root_.seed_engine.terms.Weight.Insts.CoreCloneClone : core.clone.Clone terms.Weight := {
  clone := terms.Weight.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::terms::{impl core::marker::Copy for seed_engine::terms::Weight}]
    Source: 'seed-engine/src/terms.rs' -/
@[reducible]
def _root_.seed_engine.terms.Weight.Insts.CoreMarkerCopy : core.marker.Copy terms.Weight := {
  cloneInst := terms.Weight.Insts.CoreCloneClone
}

/-- [seed_engine::terms::{seed_engine::terms::Weight}::new]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.Weight.new_loop.body
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (row : Std.U32) (power : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U8)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some k1 =>
    let i2 ← lift (UScalar.cast .U32 power)
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← i3 <<< k1
    let row1 ← lift (row ||| i4)
    let power1 ← small.Small.double { m := i, low := i1 } power
    ok (cont (iter1, row1, power1))

/-- [seed_engine::terms::{seed_engine::terms::Weight}::new]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.Weight.new_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (row : Std.U32) (power : Std.U8) :
  Result Std.U32
  := do
  loop
    (fun (iter1, row1, power1) => terms.Weight.new_loop.body i i1 iter1 row1
      power1)
    (iter, row, power)

/-- [seed_engine::terms::{seed_engine::terms::Weight}::new]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.Weight.new
  (terms1 : keys.Terms) (panel : Std.U32) (me : Std.Usize) (slot : Std.Usize) :
  Result terms.Weight
  := do
  let e ← keys.Terms.small terms1
  let i ← keys.Terms.slot terms1 slot
  let weight ← small.Small.lagrange_at e panel me i
  let i1 ← 2#usize * e.m
  let i2 ← i1 - 1#usize
  let row ←
    terms.Weight.new_loop { start := 0#usize, «end» := i2 } e.m e.low 0#u32
      weight
  let residue ← fq.lagrange_at panel me slot
  let short ← fp.lagrange_at panel me slot
  let i3 ← keys.Terms.slot terms1 slot
  let ring ← gr.lagrange e panel me i3
  let prime1 ← prime.lagrange panel me
  let k1 ← k.K.embed e weight
  let a := Array.repeat 3#usize 0#u64
  ok
    {
      panel,
      slot,
      m := e.m,
      row,
      k := k1,
      residue,
      ring,
      prime := prime1,
      short,
      _fill := a
    }

/-- [seed_engine::terms::put_star]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.put_star
  (e : small.Small) (store1 : store.Store)
  (star : Option (program.Wire × program.Wire)) (n : Std.Usize)
  (out : Slice Std.U64) :
  Result (store.Store × (Slice Std.U64))
  := do
  match star with
  | none => ok (store1, out)
  | some p =>
    let (x, s) := p
    let d ← store.Store.point store1 x
    let s1 ← store.Data.wide d
    let d1 ← store.Store.point store1 s
    let s2 ← store.Data.wide d1
    let points ← lam.star e s1 s2 n
    let s3 := alloc.vec.Vec.deref points
    let out1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 out s3
    let v ← alloc.vec.Vec.push store1.stars (p, store.Data.Wide points)
    ok ({ store1 with stars := v }, out1)

/-- [seed_engine::terms::add_ring_products]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_ring_products_loop.body
  (e : small.Small) (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d ← store.Store.point store1 w
    let x ← store.Data.wide d
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d1 ← store.Store.point store1 w1
    let y ← store.Data.wide d1
    let out1 ← lam.add_product e out x y n
    ok (cont (iter1, out1))

/-- [seed_engine::terms::add_ring_products]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_ring_products_loop
  (iter : core.ops.range.Range Std.Usize) (e : small.Small)
  (store1 : store.Store) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (n : Std.Usize) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.add_ring_products_loop.body e store1 v n iter1
      out1)
    (iter, out)

/-- [seed_engine::terms::add_ring_products]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_ring_products
  (e : small.Small) (store1 : store.Store) (form : program.Form)
  (n : Std.Usize) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := alloc.vec.Vec.len form.products
  terms.add_ring_products_loop { start := 0#usize, «end» := i } e store1
    form.products n out

/-- [seed_engine::terms::add_ring_wire]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_ring_wire_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_ring_wire]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_ring_wire_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.add_ring_wire_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::terms::add_ring_wire]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_ring_wire
  (store1 : store.Store) (wire1 : Option program.Wire) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  match wire1 with
  | none => ok out
  | some a =>
    let d ← store.Store.point store1 a
    let x ← store.Data.wide d
    let i := Slice.len out
    terms.add_ring_wire_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::terms::sub_ring_wire]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.sub_ring_wire_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize x i
    let i3 ← lift (core.num.U64.wrapping_sub i1 i2)
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::sub_ring_wire]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.sub_ring_wire_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.sub_ring_wire_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::terms::sub_ring_wire]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.sub_ring_wire
  (store1 : store.Store) (wire1 : Option program.Wire) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  match wire1 with
  | none => ok out
  | some a =>
    let d ← store.Store.point store1 a
    let x ← store.Data.wide d
    let i := Slice.len out
    terms.sub_ring_wire_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::terms::put_ring_form]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.put_ring_form
  (e : small.Small) (store1 : store.Store) (form : Option program.Form)
  (n : Std.Usize) (out : Slice Std.U64) :
  Result (store.Store × (Slice Std.U64))
  := do
  match form with
  | none => ok (store1, out)
  | some form1 =>
    let (store2, out1) ← terms.put_star e store1 form1.star n out
    let out2 ← terms.add_ring_products e store2 form1 n out1
    let out3 ← terms.add_ring_wire store2 form1.linear out2
    ok (store2, out3)

/-- [seed_engine::terms::ring_form]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.ring_form
  (e : small.Small) (store1 : store.Store) (step : program.Step)
  (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × store.Store)
  := do
  let i ← e.m * step.count
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (store2, s1) ← terms.put_ring_form e store1 step.form n s
  let out1 := deref_mut_back s1
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out1)
  let s3 ← terms.sub_ring_wire store2 step.mask s2
  let out2 := deref_mut_back1 s3
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut out2)
  let s5 ← lifts.cut s4 n
  let out3 := deref_mut_back2 s5
  ok (out3, store2)

/-- [seed_engine::terms::weigh_l]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.weigh_l_loop.body
  (x : Slice lam.Lam) (mask : Slice lam.Lam) (weight : lam.Lam) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← core.slice.Slice.is_empty mask
    let value ←
      if b
      then Slice.index_usize x i
      else
        do
        let l ← Slice.index_usize x i
        let l1 ← Slice.index_usize mask i
        lam.Lam.minus l l1 n
    let l ← lam.Lam.times value weight n
    let s ← lift (Array.to_slice l)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (cont (iter1, out1))

/-- [seed_engine::terms::weigh_l]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.weigh_l_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice lam.Lam)
  (mask : Slice lam.Lam) (weight : lam.Lam) (n : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.weigh_l_loop.body x mask weight n iter1 out1)
    (iter, out)

/-- [seed_engine::terms::weigh_l]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.weigh_l
  (x : Slice lam.Lam) (mask : Slice lam.Lam) (weight : lam.Lam) (n : Std.Usize)
  :
  Result terms.Part
  := do
  let i := Slice.len x
  let i1 ← 256#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 := Slice.len x
  let out1 ←
    terms.weigh_l_loop { start := 0#usize, «end» := i2 } x mask weight n out
  ok (terms.Part.Wide out1 n)

/-- [seed_engine::terms::primes]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.primes_loop0.body
  (weight : Std.U64) (x : Slice prime.Six) (mask : Slice prime.Six)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← core.slice.Slice.is_empty mask
    let value ←
      if b
      then Slice.index_usize x i
      else
        do
        let s ← Slice.index_usize x i
        let s1 ← Slice.index_usize mask i
        prime.Six.minus s s1
    let s ← prime.Six.scale value weight
    let s1 ← lift (Array.to_slice s)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1
    ok (cont (iter1, out1))

/-- [seed_engine::terms::primes]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.primes_loop0
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U64)
  (x : Slice prime.Six) (mask : Slice prime.Six) (out : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.primes_loop0.body weight x mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::primes]: loop body 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.primes_loop1_loop0.body
  (a : Slice Std.U64) (b : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i2 ← Slice.index_usize a i
    let i3 ← Slice.index_usize b i
    let i4 ← prime.mul i2 i3
    let i5 ← prime.add i1 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [seed_engine::terms::primes]: loop 2:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.primes_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (a : Slice Std.U64) (b : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.primes_loop1_loop0.body a b iter1 out1)
    (iter, out)

/-- [seed_engine::terms::primes]: loop body 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.primes_loop1.body
  (store1 : store.Store) (i : Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d ← store.Store.point store1 w
    let a ← store.Data.wide d
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let d1 ← store.Store.point store1 w1
    let b ← store.Data.wide d1
    let out1 ←
      terms.primes_loop1_loop0 { start := 0#usize, «end» := i } out a b
    ok (cont (iter1, out1))

/-- [seed_engine::terms::primes]: loop 1:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.primes_loop1
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (i : Std.Usize) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.primes_loop1.body store1 i v iter1 out1)
    (iter, out)

/-- [seed_engine::terms::primes]: loop body 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.primes_loop2.body
  (mask : store.Data) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let s ← store.Data.wide mask
    let i2 ← Slice.index_usize s i
    let i3 ← prime.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::primes]: loop 3:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.primes_loop2
  (iter : core.ops.range.Range Std.Usize) (mask : store.Data)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.primes_loop2.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::primes]: loop body 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.primes_loop3.body
  (weight : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i2 ← prime.mul i1 weight
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::primes]: loop 4:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.primes_loop3
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.primes_loop3.body weight iter1 out1)
    (iter, out)

/-- [seed_engine::terms::primes]: loop body 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.primes_loop4.body
  (store1 : store.Store) (a : program.Wire)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let d ← store.Store.point store1 a
    let s ← store.Data.wide d
    let i2 ← Slice.index_usize s i
    let i3 ← prime.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::primes]: loop 5:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.primes_loop4
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (a : program.Wire) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.primes_loop4.body store1 a iter1 out1)
    (iter, out)

/-- [seed_engine::terms::primes]: loop body 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.primes_loop5.body
  (mask : store.Data) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let s ← store.Data.wide mask
    let i2 ← Slice.index_usize s i
    let i3 ← prime.sub i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::primes]: loop 6:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.primes_loop5
  (iter : core.ops.range.Range Std.Usize) (mask : store.Data)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.primes_loop5.body mask iter1 out1)
    (iter, out)

/-- [seed_engine::terms::primes]: loop body 7:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.primes_loop6.body
  (weight : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i2 ← prime.mul i1 weight
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::primes]: loop 7:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.primes_loop6
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.primes_loop6.body weight iter1 out1)
    (iter, out)

/-- [seed_engine::terms::primes]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.primes
  (store1 : store.Store) (step : program.Step) (handed : store.Data)
  (mask : store.Data) (weight : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match step.form with
  | none =>
    let x ← store.Data.six handed
    let mask1 ← store.Data.six mask
    let i ← 6#usize * step.count
    let out := alloc.vec.Vec.with_capacity Std.U64 i
    let i1 := Slice.len x
    terms.primes_loop0 { start := 0#usize, «end» := i1 } weight x mask1 out
  | some form =>
    let out ←
      match form.star with
      | none => alloc.vec.from_elem core.clone.CloneU64 0#u64 step.count
      | some p =>
        do
        let (x, s) := p
        let d ← store.Store.point store1 x
        let s1 ← store.Data.wide d
        let d1 ← store.Store.point store1 s
        let s2 ← store.Data.wide d1
        prime.star s1 s2 step.count
    let i := alloc.vec.Vec.len form.products
    let out1 ←
      terms.primes_loop1 { start := 0#usize, «end» := i } store1 step.count
        form.products out
    match form.linear with
    | none =>
      let s ← store.Data.wide mask
      let i1 := Slice.len s
      let out2 ← terms.primes_loop2 { start := 0#usize, «end» := i1 } mask out1
      terms.primes_loop3 { start := 0#usize, «end» := step.count } weight out2
    | some a =>
      let out2 ←
        terms.primes_loop4 { start := 0#usize, «end» := step.count } store1 a
          out1
      let s ← store.Data.wide mask
      let i1 := Slice.len s
      let out3 ← terms.primes_loop5 { start := 0#usize, «end» := i1 } mask out2
      terms.primes_loop6 { start := 0#usize, «end» := step.count } weight out3

/-- [seed_engine::terms::term]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.term
  (store1 : store.Store) (step : program.Step) (handed : store.Data)
  (w : terms.Weight) :
  Result terms.Part
  := do
  let (o, mask) ←
    match step.mask with
    | none => ok (none, store.Data.None)
    | some mask1 =>
      do
      let mask2 ← store.Store.point store1 mask1
      ok (step.mask, mask2)
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.P
  if b
  then
    let v ← terms.primes store1 { step with mask := o } handed mask w.prime
    ok (terms.Part.Primes v)
  else
    let b1 ←
      program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Six
    if b1
    then
      let v ← terms.primes store1 { step with mask := o } handed mask w.prime
      ok (terms.Part.Primes v)
    else
      match step.form with
      | none => terms.weighed step.ring handed mask w
      | some form =>
        let b2 ←
          program.Ring.Insts.CoreCmpPartialEqRing.eq step.ring program.Ring.Bit
        if b2
        then
          let v ← terms.bits store1 { step with mask := o } form w.m w.row
          ok (terms.Part.Bytes v)
        else
          let d ← terms.points_of store1 { step with mask := o }
          terms.weighed step.ring d mask w

/-- [seed_engine::terms::further]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.further
  (store1 : store.Store) (step : program.Step) (part : program.Wire)
  (w : terms.Weight) :
  Result terms.Part
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default program.Ring.Insts.CoreCmpPartialEqRing
      step.ring program.Ring.Bit
  if b
  then
    let d ← store.Store.point store1 part
    terms.weighed step.ring d store.Data.None w
  else
    let i ← core.num.Usize.div_ceil step.count 64#usize
    let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let i1 ← step.count / 8#usize
    let i2 ← i1 + 8#usize
    let out := alloc.vec.Vec.with_capacity Std.U8 i2
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let d ← store.Store.point store1 part
    let s1 ← store.Data.words d
    let s2 ← terms.add_plain s s1 w.row w.m
    let sum1 := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref sum1
    let out1 ← wire.put_bits out s3 step.count
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) sum1
    ok (terms.Part.Bytes out1)

/-- [seed_engine::terms::list]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.list
  (values : store.Data) (mask : store.Data) (count : Std.Usize) :
  Result terms.Part
  := do
  match values with
  | store.Data.None => terms.weigh store.Data.None mask k.K.ONE 1#u32
  | store.Data.Words x =>
    let words ← alloc.vec.CloneVec.clone core.clone.CloneU64 x
    let i := alloc.vec.Vec.len x
    let i1 ← 8#usize * i
    let out := alloc.vec.Vec.with_capacity Std.U8 i1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut words)
    let s1 ← store.Data.words mask
    let s2 ← terms.xor_into s s1
    let words1 := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref words1
    let out1 ← wire.put_bits out s3 count
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) words1
    ok (terms.Part.Bytes out1)
  | store.Data.Residues _ => terms.weigh values mask k.K.ONE 1#u32
  | store.Data.K _ => terms.weigh values mask k.K.ONE 1#u32
  | store.Data.F _ => terms.weigh values mask k.K.ONE 1#u32
  | store.Data.Wide _ => terms.weigh values mask k.K.ONE 1#u32
  | store.Data.L _ => terms.weigh values mask k.K.ONE 1#u32
  | store.Data.Six _ => terms.weigh values mask k.K.ONE 1#u32
  | store.Data.P _ => terms.weigh values mask k.K.ONE 1#u32
  | store.Data.Large _ => terms.weigh values mask k.K.ONE 1#u32

/-- [seed_engine::terms::add_q]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_q_loop.body
  (y : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← mldsa.ring.add i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_q]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_q_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (y : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => terms.add_q_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::add_q]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_q
  (x : Slice Std.U32) (y : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len x
  terms.add_q_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::add_primes]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_primes_loop.body
  (y : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← prime.add i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_primes]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_primes_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => terms.add_primes_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::add_primes]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_primes
  (x : Slice Std.U64) (y : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  terms.add_primes_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::add_numbers]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_numbers_loop.body
  (y : Slice Std.U64) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let i4 ← gr.mask n
    let i5 ← lift (i3 &&& i4)
    let s ← Slice.update x i i5
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_numbers]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_numbers_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) (n : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => terms.add_numbers_loop.body y n iter1 x1)
    (iter, x)

/-- [seed_engine::terms::add_numbers]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_numbers
  (x : Slice Std.U64) (y : Slice Std.U64) (n : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len y
  terms.add_numbers_loop { start := 0#usize, «end» := i } x y n

/-- [seed_engine::terms::add_k]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_k_loop.body
  (y : Slice k.K) (iter : core.ops.range.Range Std.Usize) (x : Slice k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice k.K)) (Slice
    k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let k1 ← Slice.index_usize x i
    let k2 ← Slice.index_usize y i
    let k3 ← k.K.plus k1 k2
    let s ← Slice.update x i k3
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_k]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_k_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice k.K) (y : Slice k.K) :
  Result (Slice k.K)
  := do
  loop
    (fun (iter1, x1) => terms.add_k_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::add_k]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_k (x : Slice k.K) (y : Slice k.K) : Result (Slice k.K) := do
  let i := Slice.len x
  terms.add_k_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::add_f]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_f_loop.body
  (y : Slice fq.F) (iter : core.ops.range.Range Std.Usize) (x : Slice fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fq.F)) (Slice
    fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let f ← Slice.index_usize x i
    let f1 ← Slice.index_usize y i
    let f2 ← fq.F.plus f f1
    let s ← Slice.update x i f2
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_f]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_f_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fq.F) (y : Slice fq.F) :
  Result (Slice fq.F)
  := do
  loop
    (fun (iter1, x1) => terms.add_f_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::add_f]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_f (x : Slice fq.F) (y : Slice fq.F) : Result (Slice fq.F) := do
  let i := Slice.len x
  terms.add_f_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::add_p]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_p_loop.body
  (y : Slice fp.P) (iter : core.ops.range.Range Std.Usize) (x : Slice fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fp.P)) (Slice
    fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let p ← Slice.index_usize x i
    let p1 ← Slice.index_usize y i
    let p2 ← fp.P.plus p p1
    let s ← Slice.update x i p2
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_p]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_p_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fp.P) (y : Slice fp.P) :
  Result (Slice fp.P)
  := do
  loop
    (fun (iter1, x1) => terms.add_p_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::add_p]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_p (x : Slice fp.P) (y : Slice fp.P) : Result (Slice fp.P) := do
  let i := Slice.len x
  terms.add_p_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::add_six]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_six_loop.body
  (y : Slice prime.Six) (iter : core.ops.range.Range Std.Usize)
  (x : Slice prime.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice prime.Six))
    (Slice prime.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let s ← Slice.index_usize x i
    let s1 ← Slice.index_usize y i
    let s2 ← prime.Six.plus s s1
    let s3 ← Slice.update x i s2
    ok (cont (iter1, s3))

/-- [seed_engine::terms::add_six]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_six_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice prime.Six)
  (y : Slice prime.Six) :
  Result (Slice prime.Six)
  := do
  loop
    (fun (iter1, x1) => terms.add_six_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::add_six]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_six
  (x : Slice prime.Six) (y : Slice prime.Six) : Result (Slice prime.Six) := do
  let i := Slice.len x
  terms.add_six_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::add_l]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.add_l_loop.body
  (y : Slice lam.Lam) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let l ← Slice.index_usize x i
    let l1 ← Slice.index_usize y i
    let l2 ← lam.Lam.plus l l1 n
    let s ← Slice.update x i l2
    ok (cont (iter1, s))

/-- [seed_engine::terms::add_l]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.add_l_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice lam.Lam)
  (y : Slice lam.Lam) (n : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, x1) => terms.add_l_loop.body y n iter1 x1)
    (iter, x)

/-- [seed_engine::terms::add_l]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.add_l
  (x : Slice lam.Lam) (y : Slice lam.Lam) (n : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  let i := Slice.len x
  terms.add_l_loop { start := 0#usize, «end» := i } x y n

/-- [seed_engine::terms::shift]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.shift
  (points : store.Data) (reply : store.Data) (ring : program.Ring) :
  Result store.Data
  := do
  let n ←
    match ring with
    | program.Ring.Bit => ok 0#usize
    | program.Ring.Residue => ok 0#usize
    | program.Ring.K => ok 0#usize
    | program.Ring.F => ok 0#usize
    | program.Ring.Z n1 => ok n1
    | program.Ring.L n1 => ok n1
    | program.Ring.P => ok 0#usize
    | program.Ring.Six => ok 0#usize
    | program.Ring.Short => ok 0#usize
    | program.Ring.P26 => ok 0#usize
    | program.Ring.Large => ok 0#usize
    | program.Ring.Large6 => ok 0#usize
  match points with
  | store.Data.None => ok store.Data.None
  | store.Data.Words x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.words reply
    let s2 ← terms.xor_into s s1
    let x1 := deref_mut_back s2
    ok (store.Data.Words x1)
  | store.Data.Residues x =>
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Short
    if b
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
      let s1 ← store.Data.residues reply
      let s2 ← terms.add_short s s1
      let x1 := deref_mut_back s2
      ok (store.Data.Residues x1)
    else
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
      let s1 ← store.Data.residues reply
      let s2 ← terms.add_q s s1
      let x1 := deref_mut_back s2
      ok (store.Data.Residues x1)
  | store.Data.K x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.k reply
    let s2 ← terms.add_k s s1
    let x1 := deref_mut_back s2
    ok (store.Data.K x1)
  | store.Data.F x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.f reply
    let s2 ← terms.add_f s s1
    let x1 := deref_mut_back s2
    ok (store.Data.F x1)
  | store.Data.Wide x =>
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.P
    if b
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
      let s1 ← store.Data.wide reply
      let s2 ← terms.add_primes s s1
      let x1 := deref_mut_back s2
      ok (store.Data.Wide x1)
    else
      let b1 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Large
      if b1
      then
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
        let s1 ← store.Data.wide reply
        let s2 ← terms.large.add_residues s s1
        let x1 := deref_mut_back s2
        ok (store.Data.Wide x1)
      else
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
        let s1 ← store.Data.wide reply
        let s2 ← terms.add_numbers s s1 n
        let x1 := deref_mut_back s2
        ok (store.Data.Wide x1)
  | store.Data.L x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.l reply
    let s2 ← terms.add_l s s1 n
    let x1 := deref_mut_back s2
    ok (store.Data.L x1)
  | store.Data.Six x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.six reply
    let s2 ← terms.add_six s s1
    let x1 := deref_mut_back s2
    ok (store.Data.Six x1)
  | store.Data.P x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.p reply
    let s2 ← terms.add_p s s1
    let x1 := deref_mut_back s2
    ok (store.Data.P x1)
  | store.Data.Large x =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← store.Data.large reply
    let s2 ← terms.large.add_elements s s1
    let x1 := deref_mut_back s2
    ok (store.Data.Large x1)

/-- [seed_engine::terms::blinded_k]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.blinded_k_loop.body
  (blinds : Slice k.K) (tested : Slice k.K)
  (iter : core.ops.range.Range Std.Usize) (sum : k.Wide) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.Wide) k.Wide)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let k1 ← Slice.index_usize blinds i
    let k2 ← Slice.index_usize tested i
    let sum1 ← k.Wide.add_product sum k1 k2
    ok (cont (iter1, sum1))

/-- [seed_engine::terms::blinded_k]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.blinded_k_loop
  (iter : core.ops.range.Range Std.Usize) (blinds : Slice k.K)
  (tested : Slice k.K) (sum : k.Wide) :
  Result k.Wide
  := do
  loop
    (fun (iter1, sum1) => terms.blinded_k_loop.body blinds tested iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::blinded_k]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.blinded_k
  (blinds : Slice k.K) (tested : Slice k.K) : Result k.K := do
  let sum ← k.Wide.Insts.CoreDefaultDefault.default
  let i := Slice.len tested
  let sum1 ←
    terms.blinded_k_loop { start := 0#usize, «end» := i } blinds tested sum
  k.Wide.reduce sum1

/-- [seed_engine::terms::blinded_f]: loop body 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.blinded_f_loop.body
  (blinds : Slice fq.F) (tested : Slice fq.F)
  (iter : core.ops.range.Range Std.Usize) (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ← Slice.index_usize blinds i
    let f1 ← Slice.index_usize tested i
    let f2 ← fq.F.times f f1
    let sum1 ← fq.F.plus sum f2
    ok (cont (iter1, sum1))

/-- [seed_engine::terms::blinded_f]: loop 0:
    Source: 'seed-engine/src/terms.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.blinded_f_loop
  (iter : core.ops.range.Range Std.Usize) (blinds : Slice fq.F)
  (tested : Slice fq.F) (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, sum1) => terms.blinded_f_loop.body blinds tested iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::blinded_f]:
    Source: 'seed-engine/src/terms.rs' -/
def _root_.seed_engine.terms.blinded_f
  (blinds : Slice fq.F) (tested : Slice fq.F) : Result fq.F := do
  let i := Slice.len tested
  terms.blinded_f_loop { start := 0#usize, «end» := i } blinds tested fq.F.ZERO

end seed_engine
