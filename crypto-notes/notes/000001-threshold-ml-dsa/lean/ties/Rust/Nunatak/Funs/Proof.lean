-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
import Rust.Nunatak.Funs.Params
import Rust.Nunatak.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::proof::prepend]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.prepend
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (first : F) (rest : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len rest
  let i1 ← i + 1#usize
  let out := alloc.vec.Vec.with_capacity F i1
  let out1 ← alloc.vec.Vec.push out first
  alloc.vec.Vec.extend_from_slice fieldFieldInst.coremarkerCopyInst.cloneInst
    out1 rest

/-- [nunatak::proof::complete]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.complete_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (received : Slice F) (iter : core.ops.range.Range Std.Usize)
  (derived : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done derived)
  | some k =>
    let t ← Slice.index_usize received k
    let derived1 ← fieldFieldInst.sub derived t
    ok (cont (iter1, derived1))

/-- [nunatak::proof::complete]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.complete_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (received : Slice F)
  (derived : F) :
  Result F
  := do
  loop
    (fun (iter1, derived1) => proof.complete_loop0.body fieldFieldInst received
      iter1 derived1)
    (iter, derived)

/-- [nunatak::proof::complete]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.complete_loop1.body
  {F : Type} (received : Slice F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let t ← Slice.index_usize received k
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [nunatak::proof::complete]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.complete_loop1
  {F : Type} (iter : core.ops.range.Range Std.Usize) (received : Slice F)
  (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.complete_loop1.body received iter1 out1)
    (iter, out)

/-- [nunatak::proof::complete]: loop body 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.complete_loop2.body
  {F : Type} (received : Slice F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let t ← Slice.index_usize received k
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [nunatak::proof::complete]: loop 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.complete_loop2
  {F : Type} (iter : core.ops.range.Range Std.Usize) (received : Slice F)
  (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.complete_loop2.body received iter1 out1)
    (iter, out)

/-- [nunatak::proof::complete]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.complete
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (received : Slice F) («at» : Std.Usize) (first : Std.Usize)
  (eta : F) :
  Result (alloc.vec.Vec F)
  := do
  let derived ←
    proof.complete_loop0 fieldFieldInst { start := first, «end» := «at» }
      received eta
  let i := Slice.len received
  let i1 ← i + 1#usize
  let out := alloc.vec.Vec.with_capacity F i1
  let out1 ←
    proof.complete_loop1 { start := 0#usize, «end» := «at» } received out
  let out2 ← alloc.vec.Vec.push out1 derived
  let i2 := Slice.len received
  proof.complete_loop2 { start := «at», «end» := i2 } received out2

/-- [nunatak::proof::PSI_NODES]
    Source: 'nunatak/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.proof.PSI_NODES : Result Std.Usize := do
  let i ← 2#usize * params.LANES
  i - 1#usize

/-- [nunatak::proof::{nunatak::proof::Side<F, Clause0_Base>}::completed]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Side.completed
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Side F Clause0_Base) (received : Slice F)
  (zero : F) :
  Result ((alloc.vec.Vec F) × (proof.Side F Clause0_Base))
  := do
  if self.done = 0#usize
  then
    let i ← proof.PSI_NODES
    let s := alloc.vec.Vec.with_capacity F i
    let s1 := alloc.vec.Vec.deref self.vector
    let s2 ←
      alloc.vec.Vec.extend_from_slice
        fieldFieldInst.coremarkerCopyInst.cloneInst s s1
    let s3 ←
      alloc.vec.Vec.extend_from_slice
        fieldFieldInst.coremarkerCopyInst.cloneInst s2 received
    let v ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fieldFieldInst.zeroizeDefaultIsZeroesInst) self.vector
    ok (s3, { self with vector := v })
  else
    let i ← self.done - 1#usize
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.blocks i
    let i1 ← self.done + 1#usize
    if i1 < params.LEVELS
    then
      let i2 ← l - 1#usize
      let s ← proof.complete fieldFieldInst received i2 0#usize self.eta
      ok (s, self)
    else
      let s := alloc.vec.Vec.deref self.vector
      let v ← proof.prepend fieldFieldInst zero s
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) self.vector
      let s1 ← proof.complete fieldFieldInst received l 1#usize self.eta
      ok (s1, { self with vector := v })

/-- [nunatak::proof::{nunatak::proof::Side<F, Clause0_Base>}::close]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Side.close
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Side F Clause0_Base) (received : Slice F)
  (zero : F) :
  Result (proof.Side F Clause0_Base)
  := do
  let (next, self1) ← proof.Side.completed fieldFieldInst self received zero
  let t ←
    zeroize.Zeroize.Blanket.zeroize fieldFieldInst.zeroizeDefaultIsZeroesInst
      self1.eta
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) self1.shares
  let i ← self1.done + 1#usize
  ok { self1 with shares := next, eta := t, done := i }

/-- [nunatak::proof::zeros]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.zeros_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let t ← fieldFieldInst.zero
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [nunatak::proof::zeros]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.zeros_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F)
  :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.zeros_loop.body fieldFieldInst iter1 out1)
    (iter, out)

/-- [nunatak::proof::zeros]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.zeros
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (n : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let out := alloc.vec.Vec.with_capacity F n
  proof.zeros_loop fieldFieldInst { start := 0#usize, «end» := n } out

/-- [nunatak::proof::fold_lanes]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.fold_lanes_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let t ← fieldFieldInst.zero
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) w i
    let w1 := index_mut_back t
    ok (cont (iter1, w1))

/-- [nunatak::proof::fold_lanes]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.fold_lanes_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, w1) => proof.fold_lanes_loop0_loop0.body fieldFieldInst iter1
      w1)
    (iter, w)

/-- [nunatak::proof::fold_lanes]: loop body 3:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.fold_lanes_loop0_loop1_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (v : Slice Clause0_Base) (c : Slice F) (k : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) w i
    let t1 ← Slice.index_usize c k
    let i1 ← «at» + i
    let t2 ← Slice.index_usize v i1
    let t3 ← fieldFieldInst.scale t1 t2
    let t4 ← fieldFieldInst.add t t3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) w i
    let w1 := index_mut_back t4
    ok (cont (iter1, w1))

/-- [nunatak::proof::fold_lanes]: loop 3:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.fold_lanes_loop0_loop1_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (v : Slice Clause0_Base) (c : Slice F) (w : alloc.vec.Vec F) (k : Std.Usize)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, w1) => proof.fold_lanes_loop0_loop1_loop0.body fieldFieldInst
      v c k «at» iter1 w1)
    (iter, w)

/-- [nunatak::proof::fold_lanes]: loop body 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.fold_lanes_loop0_loop1.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (v : Slice Clause0_Base) (c : Slice F) (stride : Std.Usize)
  (b : Std.Usize) (y : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let i ← y * stride
    let i1 ← k * b
    let «at» ← i + i1
    let w1 ←
      proof.fold_lanes_loop0_loop1_loop0 fieldFieldInst
        { start := 0#usize, «end» := b } v c w k «at»
    ok (cont (iter1, w1))

/-- [nunatak::proof::fold_lanes]: loop 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.fold_lanes_loop0_loop1
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (v : Slice Clause0_Base) (c : Slice F) (stride : Std.Usize) (b : Std.Usize)
  (w : alloc.vec.Vec F) (y : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, w1) => proof.fold_lanes_loop0_loop1.body fieldFieldInst v c
      stride b y iter1 w1)
    (iter, w)

/-- [nunatak::proof::fold_lanes]: loop body 4:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.fold_lanes_loop0_loop2.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (lanes : Slice F) (w : alloc.vec.Vec F) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) out i
    let t1 ← Slice.index_usize lanes y
    let t2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) w i
    let t3 ← fieldFieldInst.mul t1 t2
    let t4 ← fieldFieldInst.add t t3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) out i
    let out1 := index_mut_back t4
    ok (cont (iter1, out1))

/-- [nunatak::proof::fold_lanes]: loop 4:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.fold_lanes_loop0_loop2
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (lanes : Slice F)
  (out : alloc.vec.Vec F) (w : alloc.vec.Vec F) (y : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.fold_lanes_loop0_loop2.body fieldFieldInst
      lanes w y iter1 out1)
    (iter, out)

/-- [nunatak::proof::fold_lanes]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.fold_lanes_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (v : Slice Clause0_Base) (lanes : Slice F) (c : Slice F)
  (stride : Std.Usize) (l : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F)
  (w : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    (alloc.vec.Vec F)) ((alloc.vec.Vec F) × (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, w))
  | some y =>
    let w1 ←
      proof.fold_lanes_loop0_loop0 fieldFieldInst
        { start := 0#usize, «end» := b } w
    let w2 ←
      proof.fold_lanes_loop0_loop1 fieldFieldInst
        { start := 0#usize, «end» := l } v c stride b w1 y
    let out1 ←
      proof.fold_lanes_loop0_loop2 fieldFieldInst
        { start := 0#usize, «end» := b } lanes out w2 y
    ok (cont (iter1, out1, w2))

/-- [nunatak::proof::fold_lanes]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.fold_lanes_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (v : Slice Clause0_Base) (lanes : Slice F) (c : Slice F) (stride : Std.Usize)
  (l : Std.Usize) (b : Std.Usize) (out : alloc.vec.Vec F) (w : alloc.vec.Vec F)
  :
  Result ((alloc.vec.Vec F) × (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1, w1) => proof.fold_lanes_loop0.body fieldFieldInst v
      lanes c stride l b iter1 out1 w1)
    (iter, out, w)

/-- [nunatak::proof::fold_lanes]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.fold_lanes
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (v : Slice Clause0_Base) (lanes : Slice F) (c : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len v
  let stride ← i / params.LANES
  let l := Slice.len c
  let b ← stride / l
  let out ← proof.zeros fieldFieldInst b
  let w ← proof.zeros fieldFieldInst b
  let (out1, w1) ←
    proof.fold_lanes_loop0 fieldFieldInst
      { start := 0#usize, «end» := params.LANES } v lanes c stride l b out w
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) w1
  ok out1

/-- [nunatak::proof::fold]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.fold_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (vector : Slice F) (lag : Slice F) (b : Std.Usize)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) out i
    let t1 ← Slice.index_usize lag k
    let i1 ← k * b
    let i2 ← i1 + i
    let t2 ← Slice.index_usize vector i2
    let t3 ← fieldFieldInst.mul t1 t2
    let t4 ← fieldFieldInst.add t t3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) out i
    let out1 := index_mut_back t4
    ok (cont (iter1, out1))

/-- [nunatak::proof::fold]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.fold_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (vector : Slice F)
  (lag : Slice F) (b : Std.Usize) (out : alloc.vec.Vec F) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.fold_loop0_loop0.body fieldFieldInst vector lag
      b k iter1 out1)
    (iter, out)

/-- [nunatak::proof::fold]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.fold_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (vector : Slice F) (lag : Slice F) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let out1 ←
      proof.fold_loop0_loop0 fieldFieldInst { start := 0#usize, «end» := b }
        vector lag b out k
    ok (cont (iter1, out1))

/-- [nunatak::proof::fold]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.fold_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (vector : Slice F)
  (lag : Slice F) (b : Std.Usize) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.fold_loop0.body fieldFieldInst vector lag b
      iter1 out1)
    (iter, out)

/-- [nunatak::proof::fold]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.fold
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (vector : Slice F) (lag : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let l := Slice.len lag
  let i := Slice.len vector
  let b ← i / l
  let out ← proof.zeros fieldFieldInst b
  proof.fold_loop0 fieldFieldInst { start := 0#usize, «end» := l } vector lag b
    out

/-- [nunatak::proof::invert_all]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.invert_all_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (v : Slice F) (iter : core.ops.range.Range Std.Usize)
  (before : alloc.vec.Vec F) (acc : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    F) ((alloc.vec.Vec F) × F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (before, acc))
  | some k =>
    let before1 ← alloc.vec.Vec.push before acc
    let t ← Slice.index_usize v k
    let acc1 ← fieldFieldInst.mul acc t
    ok (cont (iter1, before1, acc1))

/-- [nunatak::proof::invert_all]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.invert_all_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (v : Slice F)
  (before : alloc.vec.Vec F) (acc : F) :
  Result ((alloc.vec.Vec F) × F)
  := do
  loop
    (fun (iter1, before1, acc1) => proof.invert_all_loop0.body fieldFieldInst v
      iter1 before1 acc1)
    (iter, before, acc)

/-- [nunatak::proof::invert_all]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.invert_all_loop1.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (n : Std.Usize) (before : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize) (v : Slice F) (inv : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F) × F) (Slice
    F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← n - 1#usize
    let k ← i1 - i
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) before k
    let t1 ← fieldFieldInst.mul inv t
    let t2 ← Slice.index_usize v k
    let inv1 ← fieldFieldInst.mul inv t2
    let s ← Slice.update v k t1
    ok (cont (iter1, s, inv1))

/-- [nunatak::proof::invert_all]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.invert_all_loop1
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (v : Slice F)
  (n : Std.Usize) (before : alloc.vec.Vec F) (inv : F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, v1, inv1) => proof.invert_all_loop1.body fieldFieldInst n
      before iter1 v1 inv1)
    (iter, v, inv)

/-- [nunatak::proof::invert_all]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.invert_all
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (v : Slice F) :
  Result (Slice F)
  := do
  let n := Slice.len v
  let before := alloc.vec.Vec.with_capacity F n
  let acc ← fieldFieldInst.one
  let (before1, acc1) ←
    proof.invert_all_loop0 fieldFieldInst { start := 0#usize, «end» := n } v
      before acc
  let inv ← fieldFieldInst.inv acc1
  proof.invert_all_loop1 fieldFieldInst { start := 0#usize, «end» := n } v n
    before1 inv

/-- [nunatak::proof::basis]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.basis_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (lo : Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (d : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some m =>
    if m != k
    then
      let i ← lift (UScalar.cast .U32 k)
      let i1 ← lo + i
      let t ← fieldFieldInst.node i1
      let i2 ← lift (UScalar.cast .U32 m)
      let i3 ← lo + i2
      let t1 ← fieldFieldInst.node i3
      let t2 ← fieldFieldInst.sub t t1
      let d1 ← fieldFieldInst.mul d t2
      ok (cont (iter1, d1))
    else ok (cont (iter1, d))

/-- [nunatak::proof::basis]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.basis_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (lo : Std.U32)
  (k : Std.Usize) (d : F) :
  Result F
  := do
  loop
    (fun (iter1, d1) => proof.basis_loop0_loop0.body fieldFieldInst lo k iter1
      d1)
    (iter, d)

/-- [nunatak::proof::basis]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.basis_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (lo : Std.U32) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (den : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done den)
  | some k =>
    let d ← fieldFieldInst.one
    let d1 ←
      proof.basis_loop0_loop0 fieldFieldInst { start := 0#usize, «end» := n }
        lo k d
    let den1 ← alloc.vec.Vec.push den d1
    ok (cont (iter1, den1))

/-- [nunatak::proof::basis]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.basis_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (lo : Std.U32)
  (n : Std.Usize) (den : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, den1) => proof.basis_loop0.body fieldFieldInst lo n iter1
      den1)
    (iter, den)

/-- [nunatak::proof::basis]: loop body 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.basis_loop1.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (lo : Std.U32) (z : F) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (after : alloc.vec.Vec F) (acc : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    F) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done after)
  | some i =>
    let i1 ← n - 1#usize
    let k ← i1 - i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) after k
    let i2 ← lift (UScalar.cast .U32 k)
    let i3 ← lo + i2
    let t ← fieldFieldInst.node i3
    let t1 ← fieldFieldInst.sub z t
    let acc1 ← fieldFieldInst.mul acc t1
    let after1 := index_mut_back acc
    ok (cont (iter1, after1, acc1))

/-- [nunatak::proof::basis]: loop 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.basis_loop1
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (lo : Std.U32) 
  (z : F) (n : Std.Usize) (after : alloc.vec.Vec F) (acc : F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, after1, acc1) => proof.basis_loop1.body fieldFieldInst lo z n
      iter1 after1 acc1)
    (iter, after, acc)

/-- [nunatak::proof::basis]: loop body 3:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.basis_loop2.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (lo : Std.U32) (z : F) (den : alloc.vec.Vec F)
  (after : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize) (acc : F)
  (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F × (alloc.vec.Vec
    F)) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) after k
    let t1 ← fieldFieldInst.mul acc t
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) den k
    let t3 ← fieldFieldInst.mul t1 t2
    let out1 ← alloc.vec.Vec.push out t3
    let i ← lift (UScalar.cast .U32 k)
    let i1 ← lo + i
    let t4 ← fieldFieldInst.node i1
    let t5 ← fieldFieldInst.sub z t4
    let acc1 ← fieldFieldInst.mul acc t5
    ok (cont (iter1, acc1, out1))

/-- [nunatak::proof::basis]: loop 3:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.basis_loop2
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (lo : Std.U32) 
  (z : F) (den : alloc.vec.Vec F) (after : alloc.vec.Vec F) (acc : F)
  (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, acc1, out1) => proof.basis_loop2.body fieldFieldInst lo z den
      after iter1 acc1 out1)
    (iter, acc, out)

/-- [nunatak::proof::basis]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.basis
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (lo : Std.U32) (hi : Std.U32) (z : F) :
  Result (alloc.vec.Vec F)
  := do
  let i ← hi - lo
  let i1 ← i + 1#u32
  let n ← lift (UScalar.cast .Usize i1)
  let den := alloc.vec.Vec.with_capacity F n
  let den1 ←
    proof.basis_loop0 fieldFieldInst { start := 0#usize, «end» := n } lo n den
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut den1)
  let s1 ← proof.invert_all fieldFieldInst s
  let after ← proof.zeros fieldFieldInst n
  let acc ← fieldFieldInst.one
  let den2 := deref_mut_back s1
  let after1 ←
    proof.basis_loop1 fieldFieldInst { start := 0#usize, «end» := n } lo z n
      after acc
  let out := alloc.vec.Vec.with_capacity F n
  let acc1 ← fieldFieldInst.one
  let out1 ←
    proof.basis_loop2 fieldFieldInst { start := 0#usize, «end» := n } lo z den2
      after1 acc1 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) after1
  ok out1

/-- [nunatak::proof::{nunatak::proof::Side<F, Clause0_Base>}::folded]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Side.folded
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Side F Clause0_Base) (rho : F) :
  Result ((alloc.vec.Vec F) × (proof.Side F Clause0_Base))
  := do
  let i ← self.done - 2#usize
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.blocks i
  let i2 ← lift (UScalar.cast .U32 i1)
  let c ← proof.basis fieldFieldInst 1#u32 i2 rho
  if self.done = 2#usize
  then
    if self.weighted
    then
      let s := alloc.vec.Vec.deref self.vector
      let s1 := alloc.vec.Vec.deref c
      let v ← proof.fold fieldFieldInst s s1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) c
      ok (v, self)
    else
      let s := alloc.vec.Vec.deref self.table
      let s1 := alloc.vec.Vec.deref self.lanes
      let s2 := alloc.vec.Vec.deref c
      let v ← proof.fold_lanes fieldFieldInst s s1 s2
      let v1 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
          fieldFieldInst.ScalarInst.zeroizeZeroizeInst self.table
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) c
      ok (v, { self with table := v1 })
  else
    let s := alloc.vec.Vec.deref self.vector
    let s1 := alloc.vec.Vec.deref c
    let v ← proof.fold fieldFieldInst s s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fieldFieldInst.zeroizeDefaultIsZeroesInst) c
    ok (v, self)

/-- [nunatak::proof::weigh]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.weigh_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (omega : Slice F) (j : Std.Usize)
  (iter : core.ops.range.Range Std.U32) (vector : Slice F) (slot : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (Slice F) × Std.Usize)
    ((Slice F) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (vector, slot))
  | some _ =>
    let t ← Slice.index_usize vector slot
    let t1 ← Slice.index_usize omega j
    let t2 ← fieldFieldInst.mul t t1
    let s ← Slice.update vector slot t2
    let slot1 ← slot + 1#usize
    ok (cont (iter1, s, slot1))

/-- [nunatak::proof::weigh]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.weigh_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.U32) (vector : Slice F)
  (omega : Slice F) (slot : Std.Usize) (j : Std.Usize) :
  Result ((Slice F) × Std.Usize)
  := do
  loop
    (fun (iter1, vector1, slot1) => proof.weigh_loop0_loop0.body fieldFieldInst
      omega j iter1 vector1 slot1)
    (iter, vector, slot)

/-- [nunatak::proof::weigh]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.weigh_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (products : Slice Std.U32) (omega : Slice F)
  (iter : core.ops.range.Range Std.Usize) (vector : Slice F) (slot : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F) ×
    Std.Usize) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vector)
  | some j =>
    let i ← Slice.index_usize products j
    let (vector1, slot1) ←
      proof.weigh_loop0_loop0 fieldFieldInst { start := 0#u32, «end» := i }
        vector omega slot j
    ok (cont (iter1, vector1, slot1))

/-- [nunatak::proof::weigh]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.weigh_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (vector : Slice F)
  (products : Slice Std.U32) (omega : Slice F) (slot : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, vector1, slot1) => proof.weigh_loop0.body fieldFieldInst
      products omega iter1 vector1 slot1)
    (iter, vector, slot)

/-- [nunatak::proof::weigh]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.weigh
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (vector : Slice F) (products : Slice Std.U32) (omega : Slice F)
  :
  Result (Slice F)
  := do
  let i := Slice.len products
  proof.weigh_loop0 fieldFieldInst { start := 0#usize, «end» := i } vector
    products omega 0#usize

/-- [nunatak::proof::at_lanes]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.at_lanes_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (table : Slice Clause0_Base) (lag : Slice F) (n : Std.Usize)
  (slot : Std.Usize) (iter : core.ops.range.Range Std.Usize) (s : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some x =>
    let t ← Slice.index_usize lag x
    let i ← x * n
    let i1 ← i + slot
    let t1 ← Slice.index_usize table i1
    let t2 ← fieldFieldInst.scale t t1
    let s1 ← fieldFieldInst.add s t2
    ok (cont (iter1, s1))

/-- [nunatak::proof::at_lanes]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.at_lanes_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (table : Slice Clause0_Base) (lag : Slice F) (n : Std.Usize)
  (slot : Std.Usize) (s : F) :
  Result F
  := do
  loop
    (fun (iter1, s1) => proof.at_lanes_loop0_loop0.body fieldFieldInst table
      lag n slot iter1 s1)
    (iter, s)

/-- [nunatak::proof::at_lanes]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.at_lanes_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (table : Slice Clause0_Base) (lag : Slice F) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some slot =>
    let s ← fieldFieldInst.zero
    let s1 ←
      proof.at_lanes_loop0_loop0 fieldFieldInst
        { start := 0#usize, «end» := params.LANES } table lag n slot s
    let out1 ← alloc.vec.Vec.push out s1
    ok (cont (iter1, out1))

/-- [nunatak::proof::at_lanes]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.at_lanes_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (table : Slice Clause0_Base) (lag : Slice F) (n : Std.Usize)
  (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.at_lanes_loop0.body fieldFieldInst table lag n
      iter1 out1)
    (iter, out)

/-- [nunatak::proof::at_lanes]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.at_lanes
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (table : Slice Clause0_Base) (lag : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len table
  let n ← i / params.LANES
  let out := alloc.vec.Vec.with_capacity F n
  proof.at_lanes_loop0 fieldFieldInst { start := 0#usize, «end» := n } table
    lag n out

/-- [nunatak::proof::pad]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.pad_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (n : Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow (alloc.vec.Vec F) (alloc.vec.Vec F))
  := do
  let i := alloc.vec.Vec.len out
  if i < n
  then
    let t ← fieldFieldInst.zero
    let out1 ← alloc.vec.Vec.push out t
    ok (cont out1)
  else ok (done out)

/-- [nunatak::proof::pad]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.pad_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (n : Std.Usize) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun out1 => proof.pad_loop.body fieldFieldInst n out1)
    out

/-- [nunatak::proof::pad]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.pad
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (v : alloc.vec.Vec F) (n : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let out := alloc.vec.Vec.with_capacity F n
  let s := alloc.vec.Vec.deref v
  let out1 ←
    alloc.vec.Vec.extend_from_slice fieldFieldInst.coremarkerCopyInst.cloneInst
      out s
  let out2 ← proof.pad_loop fieldFieldInst n out1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) v
  ok out2

/-- [nunatak::proof::padded]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.padded (len : Std.Usize) (l : Std.Usize) : Result Std.Usize := do
  let len1 ← if len = 0#usize
             then ok 1#usize
             else ok len
  let i ← core.num.Usize.div_ceil len1 l
  l * i

/-- [nunatak::proof::{nunatak::proof::Side<F, Clause0_Base>}::advance]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Side.advance
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Side F Clause0_Base) (rho : F) :
  Result (proof.Side F Clause0_Base)
  := do
  if self.done = 1#usize
  then
    let i ← lift (UScalar.cast .U32 params.LANES)
    let v ← proof.basis fieldFieldInst 1#u32 i rho
    if self.weighted
    then
      let s := alloc.vec.Vec.deref self.table
      let s1 := alloc.vec.Vec.deref v
      let v1 ← proof.at_lanes fieldFieldInst s s1
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
      let s3 := alloc.vec.Vec.deref self.products
      let s4 := alloc.vec.Vec.deref self.omega
      let s5 ← proof.weigh fieldFieldInst s2 s3 s4
      let v2 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
          fieldFieldInst.ScalarInst.zeroizeZeroizeInst self.table
      let v3 := deref_mut_back s5
      ok { self with table := v2, lanes := v, vector := v3 }
    else ok { self with lanes := v }
  else
    let (next, self1) ← proof.Side.folded fieldFieldInst self rho
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fieldFieldInst.zeroizeDefaultIsZeroesInst) self1.vector
    let i := alloc.vec.Vec.len next
    let i1 ← self1.done - 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self1.blocks i1
    let len ← proof.padded i i2
    let next1 ← proof.pad fieldFieldInst next len
    ok { self1 with vector := next1 }

/-- [nunatak::proof::dot]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.dot_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (lag : Slice F) (values : Slice F)
  (iter : core.ops.range.Range Std.Usize) (s : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k =>
    let t ← Slice.index_usize lag k
    let t1 ← Slice.index_usize values k
    let t2 ← fieldFieldInst.mul t t1
    let s1 ← fieldFieldInst.add s t2
    ok (cont (iter1, s1))

/-- [nunatak::proof::dot]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.dot_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (lag : Slice F)
  (values : Slice F) (s : F) :
  Result F
  := do
  loop
    (fun (iter1, s1) => proof.dot_loop.body fieldFieldInst lag values iter1 s1)
    (iter, s)

/-- [nunatak::proof::dot]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.dot
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (lag : Slice F) (values : Slice F) :
  Result F
  := do
  let s ← fieldFieldInst.zero
  let i := Slice.len values
  proof.dot_loop fieldFieldInst { start := 0#usize, «end» := i } lag values s

/-- [nunatak::proof::evaluate]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.evaluate
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (lo : Std.U32) (values : Slice F) (z : F) :
  Result F
  := do
  let i := Slice.len values
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← lo + i1
  let i3 ← i2 - 1#u32
  let lag ← proof.basis fieldFieldInst lo i3 z
  let s := alloc.vec.Vec.deref lag
  let value ← proof.dot fieldFieldInst s values
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) lag
  ok value

/-- [nunatak::proof::{nunatak::proof::Side<F, Clause0_Base>}::claim]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Side.claim
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Side F Clause0_Base) (rho : F) :
  Result F
  := do
  let lo ← if self.done = params.LEVELS
           then ok 0#u32
           else ok 1#u32
  let s := alloc.vec.Vec.deref self.shares
  proof.evaluate fieldFieldInst lo s rho

/-- [nunatak::proof::lane_sums]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.lane_sums_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (linear : Slice Clause0_Base) (omega : Slice F) (r : Std.Usize)
  (x : Std.Usize) (iter : core.ops.range.Range Std.Usize) (s : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some j =>
    let t ← Slice.index_usize omega j
    let i ← x * r
    let i1 ← i + j
    let t1 ← Slice.index_usize linear i1
    let t2 ← fieldFieldInst.scale t t1
    let s1 ← fieldFieldInst.add s t2
    ok (cont (iter1, s1))

/-- [nunatak::proof::lane_sums]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.lane_sums_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (linear : Slice Clause0_Base) (omega : Slice F) (r : Std.Usize)
  (x : Std.Usize) (s : F) :
  Result F
  := do
  loop
    (fun (iter1, s1) => proof.lane_sums_loop0_loop0.body fieldFieldInst linear
      omega r x iter1 s1)
    (iter, s)

/-- [nunatak::proof::lane_sums]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.lane_sums_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (linear : Slice Clause0_Base) (omega : Slice F) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let s ← fieldFieldInst.zero
    let s1 ←
      proof.lane_sums_loop0_loop0 fieldFieldInst
        { start := 0#usize, «end» := r } linear omega r x s
    let t ← fieldFieldInst.neg s1
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [nunatak::proof::lane_sums]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.lane_sums_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (linear : Slice Clause0_Base) (omega : Slice F) (r : Std.Usize)
  (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.lane_sums_loop0.body fieldFieldInst linear
      omega r iter1 out1)
    (iter, out)

/-- [nunatak::proof::lane_sums]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.lane_sums
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (linear : Slice Clause0_Base) (omega : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let r := Slice.len omega
  let out := alloc.vec.Vec.with_capacity F params.LANES
  proof.lane_sums_loop0 fieldFieldInst
    { start := 0#usize, «end» := params.LANES } linear omega r out

/-- [nunatak::proof::checked]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.checked
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (rho : F) :
  Result (core.result.Result F Abort)
  := do
  let b ← fieldFieldInst.is_node rho
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then ok (core.result.Result.Err Abort.Malformed)
  else ok (core.result.Result.Ok rho)

/-- [nunatak::proof::point_of]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.point_of
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (coin : proof.Coin F) :
  Result (core.result.Result F Abort)
  := do
  match coin with
  | proof.Coin.Weights _ => ok (core.result.Result.Err Abort.Order)
  | proof.Coin.Oracle _ _ => ok (core.result.Result.Err Abort.Order)
  | proof.Coin.Point rho => proof.checked fieldFieldInst rho

/-- [nunatak::proof::weights_of]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.weights_of
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (coin : proof.Coin F) (relations : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec F) Abort)
  := do
  match coin with
  | proof.Coin.Weights seed =>
    let v ← fieldFieldInst.weights seed relations
    ok (core.result.Result.Ok v)
  | proof.Coin.Oracle sid first =>
    let v ← fieldFieldInst.oracle_weights sid first relations
    ok (core.result.Result.Ok v)
  | proof.Coin.Point _ => ok (core.result.Result.Err Abort.Order)

/-- [nunatak::proof::reaches]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.reaches_loop.body
  (l : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some _ =>
    if p < m
    then let p1 ← p * l
         ok (cont (iter1, p1))
    else ok (cont (iter1, p))

/-- [nunatak::proof::reaches]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.reaches_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize) (m : Std.Usize)
  (p : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, p1) => proof.reaches_loop.body l m iter1 p1)
    (iter, p)

/-- [nunatak::proof::reaches]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.reaches
  (l : Std.Usize) (r : Std.Usize) (m : Std.Usize) : Result Bool := do
  let p ← proof.reaches_loop { start := 0#usize, «end» := r } l m 1#usize
  ok (p >= m)

/-- [nunatak::proof::plan]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.plan_loop0_loop0.body
  (m : Std.Usize) (left : Std.Usize) (l : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let b ← proof.reaches l left m
  if b
  then ok (done l)
  else let l1 ← l + 1#usize
       ok (cont l1)

/-- [nunatak::proof::plan]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.plan_loop0_loop0
  (m : Std.Usize) (left : Std.Usize) (l : Std.Usize) : Result Std.Usize := do
  loop
    (fun l1 => proof.plan_loop0_loop0.body m left l1)
    l

/-- [nunatak::proof::plan]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.plan_loop0.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (m : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← params.LEVELS - 1#usize
    let left ← i1 - i
    let l ← proof.plan_loop0_loop0 m left 1#usize
    let out1 ← alloc.vec.Vec.push out l
    let m1 ← core.num.Usize.div_ceil m l
    ok (cont (iter1, out1, m1))

/-- [nunatak::proof::plan]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.plan_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (m : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1, m1) => proof.plan_loop0.body iter1 out1 m1)
    (iter, out, m)

/-- [nunatak::proof::plan]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.plan (slots : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let i ← params.LEVELS - 1#usize
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let m ← if slots = 0#usize
          then ok 1#usize
          else ok slots
  let i1 ← params.LEVELS - 1#usize
  proof.plan_loop0 { start := 0#usize, «end» := i1 } out m

/-- [nunatak::proof::sent]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.sent_loop.body
  (plan : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        plan i
    let i2 ← 2#usize * i1
    let i3 ← i2 - 2#usize
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [nunatak::proof::sent]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.sent_loop
  (iter : core.ops.range.Range Std.Usize) (plan : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => proof.sent_loop.body plan iter1 out1)
    (iter, out)

/-- [nunatak::proof::sent]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.sent (slots : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  let plan ← proof.plan slots
  let out := alloc.vec.Vec.with_capacity Std.Usize params.LEVELS
  let i ← params.LANES - 1#usize
  let out1 ← alloc.vec.Vec.push out i
  let i1 ← params.LEVELS - 2#usize
  let out2 ← proof.sent_loop { start := 0#usize, «end» := i1 } plan out1
  let i2 ← params.LEVELS - 2#usize
  let i3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) plan
      i2
  let i4 ← 2#usize * i3
  alloc.vec.Vec.push out2 i4

/-- [nunatak::proof::{nunatak::proof::Side<F, Clause0_Base>}::open]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Side.open
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Side F Clause0_Base) (coin : proof.Coin F) :
  Result ((core.result.Result Std.Usize Abort) × (proof.Side F Clause0_Base))
  := do
  if self.done >= params.LEVELS
  then ok (core.result.Result.Err Abort.Order, self)
  else
    if self.done = 0#usize
    then
      let i := alloc.vec.Vec.len self.products
      let r ← proof.weights_of fieldFieldInst coin i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref self.linear
        let s1 := alloc.vec.Vec.deref val
        let v ← proof.lane_sums fieldFieldInst s s1
        let v1 ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
            fieldFieldInst.ScalarInst.zeroizeZeroizeInst self.linear
        let v2 ← proof.sent self.slots
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v2 self.done
        ok (core.result.Result.Ok i1,
          { self with linear := v1, omega := val, vector := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame Abort) residual
        ok (r1, self)
    else
      let r ← proof.point_of fieldFieldInst coin
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let t ← proof.Side.claim fieldFieldInst self val
        let self1 ←
          proof.Side.advance fieldFieldInst { self with eta := t } val
        let v ← proof.sent self1.slots
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v self1.done
        ok (core.result.Result.Ok i, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame Abort) residual
        ok (r1, self)

/-- [nunatak::proof::fresh]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.fresh
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (last : Bool) (stream : mldsa.keccak.Stream) :
  Result (F × mldsa.keccak.Stream)
  := do
  if last
  then fieldFieldInst.draw stream
  else let t ← fieldFieldInst.zero
       ok (t, stream)

/-- [nunatak::proof::drawn]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.drawn_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (with_p : mldsa.keccak.Stream) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec F)) ((alloc.vec.Vec F) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, with_p))
  | some _ =>
    let (t, with_p1) ← fieldFieldInst.draw with_p
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, with_p1, out1))

/-- [nunatak::proof::drawn]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.drawn_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (with_p : mldsa.keccak.Stream) (out : alloc.vec.Vec F) :
  Result ((alloc.vec.Vec F) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, with_p1, out1) => proof.drawn_loop.body fieldFieldInst iter1
      with_p1 out1)
    (iter, with_p, out)

/-- [nunatak::proof::drawn]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.drawn
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (count : Std.Usize) (with_p : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec F) × mldsa.keccak.Stream)
  := do
  let out := alloc.vec.Vec.with_capacity F count
  proof.drawn_loop fieldFieldInst { start := 0#usize, «end» := count } with_p
    out

/-- [nunatak::proof::{nunatak::proof::First<F, Clause0_Base>}::step]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.First.step
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.First F Clause0_Base) (coin : proof.Coin F)
  (with_p : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × (proof.First F Clause0_Base) ×
    mldsa.keccak.Stream)
  := do
  let (r, s) ← proof.Side.open fieldFieldInst self.side coin
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← s.done + 1#usize
    let (zero, with_p1) ← proof.fresh fieldFieldInst (i = params.LEVELS) with_p
    let (received, with_p2) ← proof.drawn fieldFieldInst val with_p1
    let s1 := alloc.vec.Vec.deref received
    let s2 ← proof.Side.close fieldFieldInst s s1 zero
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fieldFieldInst.zeroizeDefaultIsZeroesInst) received
    ok (core.result.Result.Ok (), { side := s2 }, with_p2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, { side := s }, with_p)

/-- [nunatak::proof::ENDED]
    Source: 'nunatak/src/proof.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.proof.ENDED : Result Std.Usize := params.LEVELS + 1#usize

/-- [nunatak::proof::{nunatak::proof::First<F, Clause0_Base>}::level]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.First.level
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.First F Clause0_Base) (coin : proof.Coin F)
  (with_p : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × (proof.First F Clause0_Base) ×
    mldsa.keccak.Stream)
  := do
  let (r, self1, with_p1) ← proof.First.step fieldFieldInst self coin with_p
  match r with
  | core.result.Result.Ok _ => ok (core.result.Result.Ok (), self1, with_p1)
  | core.result.Result.Err _ =>
    let i ← proof.ENDED
    ok (r, { side := { self1.side with done := i } }, with_p1)

/-- [nunatak::proof::{impl core::ops::drop::Drop for nunatak::proof::Side<F, Clause0_Base>}::drop]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Side.Insts.CoreOpsDropDrop.drop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Side F Clause0_Base) :
  Result (proof.Side F Clause0_Base)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      fieldFieldInst.ScalarInst.zeroizeZeroizeInst self.table
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      fieldFieldInst.ScalarInst.zeroizeZeroizeInst self.linear
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) self.omega
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) self.lanes
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) self.vector
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) self.shares
  let t ←
    zeroize.Zeroize.Blanket.zeroize fieldFieldInst.zeroizeDefaultIsZeroesInst
      self.eta
  ok
    {
      self
        with
        table := v,
        linear := v1,
        omega := v2,
        lanes := v3,
        vector := v4,
        shares := v5,
        eta := t
    }

/-- [nunatak::proof::{nunatak::proof::Shape}::slots]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.Shape.slots_loop.body
  (v : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v j
    let i1 ← lift (UScalar.cast .Usize i)
    let n1 ← n + i1
    ok (cont (iter1, n1))

/-- [nunatak::proof::{nunatak::proof::Shape}::slots]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.Shape.slots_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (n : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, n1) => proof.Shape.slots_loop.body v iter1 n1)
    (iter, n)

/-- [nunatak::proof::{nunatak::proof::Shape}::slots]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Shape.slots (self : proof.Shape) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.products
  proof.Shape.slots_loop { start := 0#usize, «end» := i } self.products 0#usize

/-- [nunatak::proof::share]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.share_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (values : Slice F) (skip : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (with_v1 : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U8) (buf : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) (mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (with_v1, out, buf))
  | some k =>
    if k != skip
    then
      let t ← Slice.index_usize values k
      let (t1, with_v11) ← fieldFieldInst.draw with_v1
      let t2 ← fieldFieldInst.sub t t1
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut buf)
      let s1 ← fieldFieldInst.to_bytes t2 s
      let buf1 := deref_mut_back s1
      let s2 := alloc.vec.Vec.deref buf1
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
      ok (cont (iter1, with_v11, out1, buf1))
    else ok (cont (iter1, with_v1, out, buf))

/-- [nunatak::proof::share]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.share_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (skip : Std.Usize) (with_v1 : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U8) (buf : alloc.vec.Vec Std.U8) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, with_v11, out1, buf1) => proof.share_loop.body fieldFieldInst
      values skip iter1 with_v11 out1 buf1)
    (iter, with_v1, out, buf)

/-- [nunatak::proof::share]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.share
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (values : Slice F) (skip : Std.Usize)
  (with_v1 : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.U8) × mldsa.keccak.Stream)
  := do
  let i := Slice.len values
  let i1 ← fieldFieldInst.BYTES
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 ← fieldFieldInst.BYTES
  let buf ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let i4 := Slice.len values
  let (with_v11, out1, buf1) ←
    proof.share_loop fieldFieldInst { start := 0#usize, «end» := i4 } values
      skip with_v1 out buf
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) buf1
  ok (out1, with_v11)

/-- [nunatak::proof::last_values]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.last_values_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (vs : Slice F) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j <= l
    then
      let t ← Slice.index_usize us j
      let t1 ← Slice.index_usize vs j
      let t2 ← fieldFieldInst.mul t t1
      let out1 ← alloc.vec.Vec.push out t2
      ok (cont (iter1, out1))
    else
      let i ← lift (UScalar.cast .U32 l)
      let i1 ← lift (UScalar.cast .U32 j)
      let t ← fieldFieldInst.node i1
      let lag ← proof.basis fieldFieldInst 0#u32 i t
      let s := alloc.vec.Vec.deref lag
      let t1 ← proof.dot fieldFieldInst s us
      let s1 := alloc.vec.Vec.deref lag
      let t2 ← proof.dot fieldFieldInst s1 vs
      let t3 ← fieldFieldInst.mul t1 t2
      let out1 ← alloc.vec.Vec.push out t3
      ok (cont (iter1, out1))

/-- [nunatak::proof::last_values]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.last_values_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (vs : Slice F) (l : Std.Usize) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.last_values_loop.body fieldFieldInst us vs l
      iter1 out1)
    (iter, out)

/-- [nunatak::proof::last_values]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.last_values
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (vs : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len us
  let l ← i - 1#usize
  let i1 ← 2#usize * l
  let i2 ← i1 + 1#usize
  let out := alloc.vec.Vec.with_capacity F i2
  let i3 ← 2#usize * l
  let i4 ← i3 + 1#usize
  proof.last_values_loop fieldFieldInst { start := 0#usize, «end» := i4 } us vs
    l out

/-- [nunatak::proof::combine]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.combine_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (s : Slice F) (c : Slice F) (l : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some k2 =>
    let t ← Slice.index_usize c k2
    let i ← k * l
    let i1 ← i + k2
    let t1 ← Slice.index_usize s i1
    let t2 ← fieldFieldInst.mul t t1
    let row1 ← fieldFieldInst.add row t2
    ok (cont (iter1, row1))

/-- [nunatak::proof::combine]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.combine_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (s : Slice F)
  (c : Slice F) (l : Std.Usize) (k : Std.Usize) (row : F) :
  Result F
  := do
  loop
    (fun (iter1, row1) => proof.combine_loop0_loop0.body fieldFieldInst s c l k
      iter1 row1)
    (iter, row)

/-- [nunatak::proof::combine]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.combine_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (d : Slice F) (s : Slice F) (c : Slice F) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (g : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some k =>
    let t ← Slice.index_usize c k
    let t1 ← Slice.index_usize c k
    let t2 ← fieldFieldInst.mul t t1
    let t3 ← Slice.index_usize d k
    let t4 ← fieldFieldInst.mul t2 t3
    let g1 ← fieldFieldInst.add g t4
    let row ← fieldFieldInst.zero
    let i ← k + 1#usize
    let row1 ←
      proof.combine_loop0_loop0 fieldFieldInst { start := i, «end» := l } s c l
        k row
    let t5 ← Slice.index_usize c k
    let t6 ← fieldFieldInst.mul t5 row1
    let g2 ← fieldFieldInst.add g1 t6
    ok (cont (iter1, g2))

/-- [nunatak::proof::combine]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.combine_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (d : Slice F)
  (s : Slice F) (c : Slice F) (l : Std.Usize) (g : F) :
  Result F
  := do
  loop
    (fun (iter1, g1) => proof.combine_loop0.body fieldFieldInst d s c l iter1
      g1)
    (iter, g)

/-- [nunatak::proof::combine]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.combine
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (d : Slice F) (s : Slice F) (c : Slice F) :
  Result F
  := do
  let l := Slice.len d
  let g ← fieldFieldInst.zero
  proof.combine_loop0 fieldFieldInst { start := 0#usize, «end» := l } d s c l g

/-- [nunatak::proof::node_values]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.node_values_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (d : Slice F) (s : Slice F) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j <= l
    then
      let i ← j - 1#usize
      let t ← Slice.index_usize d i
      let out1 ← alloc.vec.Vec.push out t
      ok (cont (iter1, out1))
    else
      let i ← lift (UScalar.cast .U32 l)
      let i1 ← lift (UScalar.cast .U32 j)
      let t ← fieldFieldInst.node i1
      let v ← proof.basis fieldFieldInst 1#u32 i t
      let s1 := alloc.vec.Vec.deref v
      let t1 ← proof.combine fieldFieldInst d s s1
      let out1 ← alloc.vec.Vec.push out t1
      ok (cont (iter1, out1))

/-- [nunatak::proof::node_values]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.node_values_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (d : Slice F)
  (s : Slice F) (l : Std.Usize) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.node_values_loop.body fieldFieldInst d s l
      iter1 out1)
    (iter, out)

/-- [nunatak::proof::node_values]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.node_values
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (d : Slice F) (s : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let l := Slice.len d
  let i ← 2#usize * l
  let i1 ← i - 1#usize
  let out := alloc.vec.Vec.with_capacity F i1
  let i2 ← 2#usize * l
  proof.node_values_loop fieldFieldInst { start := 1#usize, «end» := i2 } d s l
    out

/-- [nunatak::proof::pair_lanes]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.pair_lanes_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) (at1 : Std.Usize)
  (at2 : Std.Usize) (row : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (acc : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← at1 + i
    let t ← Slice.index_usize us i1
    let i2 ← at2 + i
    let t1 ← Slice.index_usize us i2
    let t2 ← fieldFieldInst.add t t1
    let i3 ← row + at1
    let i4 ← i3 + i
    let t3 ← Slice.index_usize v i4
    let i5 ← row + at2
    let i6 ← i5 + i
    let t4 ← Slice.index_usize v i6
    let t5 ← fieldFieldInst.ScalarInst.add t3 t4
    let t6 ← fieldFieldInst.scale t2 t5
    let acc1 ← fieldFieldInst.add acc t6
    ok (cont (iter1, acc1))

/-- [nunatak::proof::pair_lanes]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.pair_lanes_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (v : Slice Clause0_Base) (at1 : Std.Usize) (at2 : Std.Usize)
  (row : Std.Usize) (acc : F) :
  Result F
  := do
  loop
    (fun (iter1, acc1) => proof.pair_lanes_loop0_loop0.body fieldFieldInst us v
      at1 at2 row iter1 acc1)
    (iter, acc)

/-- [nunatak::proof::pair_lanes]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.pair_lanes_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) (lanes : Slice F)
  (at1 : Std.Usize) (at2 : Std.Usize) (len : Std.Usize) (stride : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (total : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some y =>
    let row ← y * stride
    let acc ← fieldFieldInst.zero
    let acc1 ←
      proof.pair_lanes_loop0_loop0 fieldFieldInst
        { start := 0#usize, «end» := len } us v at1 at2 row acc
    let t ← Slice.index_usize lanes y
    let t1 ← fieldFieldInst.mul t acc1
    let total1 ← fieldFieldInst.add total t1
    ok (cont (iter1, total1))

/-- [nunatak::proof::pair_lanes]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.pair_lanes_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (v : Slice Clause0_Base) (lanes : Slice F) (at1 : Std.Usize)
  (at2 : Std.Usize) (len : Std.Usize) (stride : Std.Usize) (total : F) :
  Result F
  := do
  loop
    (fun (iter1, total1) => proof.pair_lanes_loop0.body fieldFieldInst us v
      lanes at1 at2 len stride iter1 total1)
    (iter, total)

/-- [nunatak::proof::pair_lanes]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.pair_lanes
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) (lanes : Slice F)
  (at1 : Std.Usize) (at2 : Std.Usize) (len : Std.Usize) :
  Result F
  := do
  let stride := Slice.len us
  let total ← fieldFieldInst.zero
  proof.pair_lanes_loop0 fieldFieldInst
    { start := 0#usize, «end» := params.LANES } us v lanes at1 at2 len stride
    total

/-- [nunatak::proof::diagonal_lanes]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.diagonal_lanes_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) («at» : Std.Usize)
  (row : Std.Usize) (iter : core.ops.range.Range Std.Usize) (acc : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← «at» + i
    let t ← Slice.index_usize us i1
    let i2 ← row + «at»
    let i3 ← i2 + i
    let t1 ← Slice.index_usize v i3
    let t2 ← fieldFieldInst.scale t t1
    let acc1 ← fieldFieldInst.add acc t2
    ok (cont (iter1, acc1))

/-- [nunatak::proof::diagonal_lanes]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.diagonal_lanes_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (v : Slice Clause0_Base) («at» : Std.Usize) (row : Std.Usize) (acc : F) :
  Result F
  := do
  loop
    (fun (iter1, acc1) => proof.diagonal_lanes_loop0_loop0.body fieldFieldInst
      us v «at» row iter1 acc1)
    (iter, acc)

/-- [nunatak::proof::diagonal_lanes]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.diagonal_lanes_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) (lanes : Slice F)
  («at» : Std.Usize) (len : Std.Usize) (stride : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (total : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some y =>
    let row ← y * stride
    let acc ← fieldFieldInst.zero
    let acc1 ←
      proof.diagonal_lanes_loop0_loop0 fieldFieldInst
        { start := 0#usize, «end» := len } us v «at» row acc
    let t ← Slice.index_usize lanes y
    let t1 ← fieldFieldInst.mul t acc1
    let total1 ← fieldFieldInst.add total t1
    ok (cont (iter1, total1))

/-- [nunatak::proof::diagonal_lanes]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.diagonal_lanes_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (v : Slice Clause0_Base) (lanes : Slice F) («at» : Std.Usize)
  (len : Std.Usize) (stride : Std.Usize) (total : F) :
  Result F
  := do
  loop
    (fun (iter1, total1) => proof.diagonal_lanes_loop0.body fieldFieldInst us v
      lanes «at» len stride iter1 total1)
    (iter, total)

/-- [nunatak::proof::diagonal_lanes]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.diagonal_lanes
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) (lanes : Slice F)
  («at» : Std.Usize) (len : Std.Usize) :
  Result F
  := do
  let stride := Slice.len us
  let total ← fieldFieldInst.zero
  proof.diagonal_lanes_loop0 fieldFieldInst
    { start := 0#usize, «end» := params.LANES } us v lanes «at» len stride
    total

/-- [nunatak::proof::middle_lanes]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.middle_lanes_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) (lanes : Slice F)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : alloc.vec.Vec F)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some k =>
    let i ← k * b
    let t ← proof.diagonal_lanes fieldFieldInst us v lanes i b
    let d1 ← alloc.vec.Vec.push d t
    ok (cont (iter1, d1))

/-- [nunatak::proof::middle_lanes]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.middle_lanes_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (v : Slice Clause0_Base) (lanes : Slice F) (b : Std.Usize)
  (d : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, d1) => proof.middle_lanes_loop0.body fieldFieldInst us v lanes
      b iter1 d1)
    (iter, d)

/-- [nunatak::proof::middle_lanes]: loop body 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.middle_lanes_loop1_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) (lanes : Slice F)
  (l : Std.Usize) (b : Std.Usize) (d : alloc.vec.Vec F) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k2 =>
    let i ← k * b
    let i1 ← k2 * b
    let t ← proof.pair_lanes fieldFieldInst us v lanes i i1 b
    let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) d k
    let t2 ← fieldFieldInst.sub t t1
    let t3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) d k2
    let t4 ← fieldFieldInst.sub t2 t3
    let i2 ← k * l
    let i3 ← i2 + k2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) s i3
    let s1 := index_mut_back t4
    ok (cont (iter1, s1))

/-- [nunatak::proof::middle_lanes]: loop 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.middle_lanes_loop1_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (v : Slice Clause0_Base) (lanes : Slice F) (l : Std.Usize) (b : Std.Usize)
  (d : alloc.vec.Vec F) (s : alloc.vec.Vec F) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, s1) => proof.middle_lanes_loop1_loop0.body fieldFieldInst us v
      lanes l b d k iter1 s1)
    (iter, s)

/-- [nunatak::proof::middle_lanes]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.middle_lanes_loop1.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) (lanes : Slice F)
  (l : Std.Usize) (b : Std.Usize) (d : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k =>
    let i ← k + 1#usize
    let s1 ←
      proof.middle_lanes_loop1_loop0 fieldFieldInst { start := i, «end» := l }
        us v lanes l b d s k
    ok (cont (iter1, s1))

/-- [nunatak::proof::middle_lanes]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.middle_lanes_loop1
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (v : Slice Clause0_Base) (lanes : Slice F) (l : Std.Usize) (b : Std.Usize)
  (d : alloc.vec.Vec F) (s : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, s1) => proof.middle_lanes_loop1.body fieldFieldInst us v lanes
      l b d iter1 s1)
    (iter, s)

/-- [nunatak::proof::middle_lanes]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.middle_lanes
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (v : Slice Clause0_Base) (lanes : Slice F)
  (l : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len us
  let b ← i / l
  let d := alloc.vec.Vec.with_capacity F l
  let d1 ←
    proof.middle_lanes_loop0 fieldFieldInst { start := 0#usize, «end» := l } us
      v lanes b d
  let i1 ← l * l
  let s ← proof.zeros fieldFieldInst i1
  let s1 ←
    proof.middle_lanes_loop1 fieldFieldInst { start := 0#usize, «end» := l } us
      v lanes l b d1 s
  let s2 := alloc.vec.Vec.deref d1
  let s3 := alloc.vec.Vec.deref s1
  let out ← proof.node_values fieldFieldInst s2 s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) d1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) s1
  ok out

/-- [nunatak::proof::inner_of_sums]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.inner_of_sums_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (a : Slice F) (b : Slice F) (at1 : Std.Usize) (at2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← at1 + i
    let t ← Slice.index_usize a i1
    let i2 ← at2 + i
    let t1 ← Slice.index_usize a i2
    let t2 ← fieldFieldInst.add t t1
    let i3 ← at1 + i
    let t3 ← Slice.index_usize b i3
    let i4 ← at2 + i
    let t4 ← Slice.index_usize b i4
    let t5 ← fieldFieldInst.add t3 t4
    let t6 ← fieldFieldInst.mul t2 t5
    let s1 ← fieldFieldInst.add s t6
    ok (cont (iter1, s1))

/-- [nunatak::proof::inner_of_sums]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.inner_of_sums_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (a : Slice F)
  (b : Slice F) (at1 : Std.Usize) (at2 : Std.Usize) (s : F) :
  Result F
  := do
  loop
    (fun (iter1, s1) => proof.inner_of_sums_loop.body fieldFieldInst a b at1
      at2 iter1 s1)
    (iter, s)

/-- [nunatak::proof::inner_of_sums]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.inner_of_sums
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (a : Slice F) (b : Slice F) (at1 : Std.Usize) (at2 : Std.Usize)
  (len : Std.Usize) :
  Result F
  := do
  let s ← fieldFieldInst.zero
  proof.inner_of_sums_loop fieldFieldInst { start := 0#usize, «end» := len } a
    b at1 at2 s

/-- [nunatak::proof::inner]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.inner_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (a : Slice F) (b : Slice F) (at1 : Std.Usize) (at2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← at1 + i
    let t ← Slice.index_usize a i1
    let i2 ← at2 + i
    let t1 ← Slice.index_usize b i2
    let t2 ← fieldFieldInst.mul t t1
    let s1 ← fieldFieldInst.add s t2
    ok (cont (iter1, s1))

/-- [nunatak::proof::inner]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.inner_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (a : Slice F)
  (b : Slice F) (at1 : Std.Usize) (at2 : Std.Usize) (s : F) :
  Result F
  := do
  loop
    (fun (iter1, s1) => proof.inner_loop.body fieldFieldInst a b at1 at2 iter1
      s1)
    (iter, s)

/-- [nunatak::proof::inner]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.inner
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (a : Slice F) (b : Slice F) (at1 : Std.Usize) (at2 : Std.Usize)
  (len : Std.Usize) :
  Result F
  := do
  let s ← fieldFieldInst.zero
  proof.inner_loop fieldFieldInst { start := 0#usize, «end» := len } a b at1
    at2 s

/-- [nunatak::proof::middle_values]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.middle_values_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (vs : Slice F) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (d : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some k =>
    let i ← k * b
    let i1 ← k * b
    let t ← proof.inner fieldFieldInst us vs i i1 b
    let d1 ← alloc.vec.Vec.push d t
    ok (cont (iter1, d1))

/-- [nunatak::proof::middle_values]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.middle_values_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (vs : Slice F) (b : Std.Usize) (d : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, d1) => proof.middle_values_loop0.body fieldFieldInst us vs b
      iter1 d1)
    (iter, d)

/-- [nunatak::proof::middle_values]: loop body 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.middle_values_loop1_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (vs : Slice F) (l : Std.Usize) (b : Std.Usize)
  (d : alloc.vec.Vec F) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k2 =>
    let i ← k * b
    let i1 ← k2 * b
    let t ← proof.inner_of_sums fieldFieldInst us vs i i1 b
    let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) d k
    let t2 ← fieldFieldInst.sub t t1
    let t3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) d k2
    let t4 ← fieldFieldInst.sub t2 t3
    let i2 ← k * l
    let i3 ← i2 + k2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) s i3
    let s1 := index_mut_back t4
    ok (cont (iter1, s1))

/-- [nunatak::proof::middle_values]: loop 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.middle_values_loop1_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (vs : Slice F) (l : Std.Usize) (b : Std.Usize) (d : alloc.vec.Vec F)
  (s : alloc.vec.Vec F) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, s1) => proof.middle_values_loop1_loop0.body fieldFieldInst us
      vs l b d k iter1 s1)
    (iter, s)

/-- [nunatak::proof::middle_values]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.middle_values_loop1.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (vs : Slice F) (l : Std.Usize) (b : Std.Usize)
  (d : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (s : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some k =>
    let i ← k + 1#usize
    let s1 ←
      proof.middle_values_loop1_loop0 fieldFieldInst { start := i, «end» := l }
        us vs l b d s k
    ok (cont (iter1, s1))

/-- [nunatak::proof::middle_values]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.middle_values_loop1
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (us : Slice F)
  (vs : Slice F) (l : Std.Usize) (b : Std.Usize) (d : alloc.vec.Vec F)
  (s : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, s1) => proof.middle_values_loop1.body fieldFieldInst us vs l b
      d iter1 s1)
    (iter, s)

/-- [nunatak::proof::middle_values]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.middle_values
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (us : Slice F) (vs : Slice F) (l : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len us
  let b ← i / l
  let d := alloc.vec.Vec.with_capacity F l
  let d1 ←
    proof.middle_values_loop0 fieldFieldInst { start := 0#usize, «end» := l }
      us vs b d
  let i1 ← l * l
  let s ← proof.zeros fieldFieldInst i1
  let s1 ←
    proof.middle_values_loop1 fieldFieldInst { start := 0#usize, «end» := l }
      us vs l b d1 s
  let s2 := alloc.vec.Vec.deref d1
  let s3 := alloc.vec.Vec.deref s1
  let out ← proof.node_values fieldFieldInst s2 s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) d1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) s1
  ok out

/-- [nunatak::proof::{nunatak::proof::Prover<F, Clause0_Base>}::later]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Prover.later
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Prover F Clause0_Base)
  (with_v1 : mldsa.keccak.Stream) (with_v2 : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.U8) × (proof.Prover F Clause0_Base) ×
    mldsa.keccak.Stream × mldsa.keccak.Stream)
  := do
  let i ← self.done - 1#usize
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.blocks i
  if self.done = 1#usize
  then
    let s := alloc.vec.Vec.deref self.us
    let s1 := alloc.vec.Vec.deref self.v
    let s2 := alloc.vec.Vec.deref self.lanes
    let values ← proof.middle_lanes fieldFieldInst s s1 s2 l
    let s3 := alloc.vec.Vec.deref values
    let i1 ← l - 1#usize
    let (message, with_v11) ← proof.share fieldFieldInst s3 i1 with_v1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fieldFieldInst.zeroizeDefaultIsZeroesInst) values
    ok (message, self, with_v11, with_v2)
  else
    let i1 ← self.done + 1#usize
    if i1 < params.LEVELS
    then
      let i2 := alloc.vec.Vec.len self.us
      let len ← proof.padded i2 l
      let v ← proof.pad fieldFieldInst self.us len
      let v1 ← proof.pad fieldFieldInst self.vs len
      let s := alloc.vec.Vec.deref v
      let s1 := alloc.vec.Vec.deref v1
      let values ← proof.middle_values fieldFieldInst s s1 l
      let s2 := alloc.vec.Vec.deref values
      let i3 ← l - 1#usize
      let (message, with_v11) ← proof.share fieldFieldInst s2 i3 with_v1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) values
      ok (message, { self with us := v, vs := v1 }, with_v11, with_v2)
    else
      let v ← proof.pad fieldFieldInst self.us l
      let v1 ← proof.pad fieldFieldInst self.vs l
      let (t, with_v11) ← fieldFieldInst.draw with_v1
      let s := alloc.vec.Vec.deref v
      let us ← proof.prepend fieldFieldInst t s
      let (t1, with_v21) ← fieldFieldInst.draw with_v2
      let s1 := alloc.vec.Vec.deref v1
      let vs ← proof.prepend fieldFieldInst t1 s1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) v
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) v1
      let s2 := alloc.vec.Vec.deref us
      let s3 := alloc.vec.Vec.deref vs
      let values ← proof.last_values fieldFieldInst s2 s3
      let s4 := alloc.vec.Vec.deref values
      let (message, with_v12) ← proof.share fieldFieldInst s4 l with_v11
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) values
      ok (message, { self with us, vs }, with_v12, with_v21)

/-- [nunatak::proof::{nunatak::proof::Prover<F, Clause0_Base>}::folded_v]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Prover.folded_v
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Prover F Clause0_Base) (c : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  if self.done = 2#usize
  then
    let s := alloc.vec.Vec.deref self.v
    let s1 := alloc.vec.Vec.deref self.lanes
    proof.fold_lanes fieldFieldInst s s1 c
  else let s := alloc.vec.Vec.deref self.vs
       proof.fold fieldFieldInst s c

/-- [nunatak::proof::{nunatak::proof::Prover<F, Clause0_Base>}::fold]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Prover.fold
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Prover F Clause0_Base) (rho : F) :
  Result (proof.Prover F Clause0_Base)
  := do
  if self.done = 1#usize
  then
    let i ← lift (UScalar.cast .U32 params.LANES)
    let v ← proof.basis fieldFieldInst 1#u32 i rho
    let s := alloc.vec.Vec.deref self.u
    let s1 := alloc.vec.Vec.deref v
    let v1 ← proof.at_lanes fieldFieldInst s s1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
    let s3 := alloc.vec.Vec.deref self.products
    let s4 := alloc.vec.Vec.deref self.omega
    let s5 ← proof.weigh fieldFieldInst s2 s3 s4
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        fieldFieldInst.ScalarInst.zeroizeZeroizeInst self.u
    let v3 := deref_mut_back s5
    ok { self with u := v2, lanes := v, us := v3 }
  else
    let i ← self.done - 2#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.blocks i
    let i2 ← lift (UScalar.cast .U32 i1)
    let c ← proof.basis fieldFieldInst 1#u32 i2 rho
    let s := alloc.vec.Vec.deref self.us
    let s1 := alloc.vec.Vec.deref c
    let us ← proof.fold fieldFieldInst s s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fieldFieldInst.zeroizeDefaultIsZeroesInst) self.us
    let s2 := alloc.vec.Vec.deref c
    let vs ← proof.Prover.folded_v fieldFieldInst { self with us } s2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fieldFieldInst.zeroizeDefaultIsZeroesInst) c
    let v ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        fieldFieldInst.ScalarInst.zeroizeZeroizeInst self.v
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        fieldFieldInst.zeroizeDefaultIsZeroesInst) self.vs
    ok { self with v, us, vs }

/-- [nunatak::proof::psi_at]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.psi_at_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (c : Slice F) (lag : Slice F) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some y =>
    let t ← Slice.index_usize lag y
    let i ← x * params.LANES
    let i1 ← i + y
    let t1 ← Slice.index_usize c i1
    let t2 ← fieldFieldInst.mul t t1
    let row1 ← fieldFieldInst.add row t2
    ok (cont (iter1, row1))

/-- [nunatak::proof::psi_at]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.psi_at_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (c : Slice F)
  (lag : Slice F) (x : Std.Usize) (row : F) :
  Result F
  := do
  loop
    (fun (iter1, row1) => proof.psi_at_loop0_loop0.body fieldFieldInst c lag x
      iter1 row1)
    (iter, row)

/-- [nunatak::proof::psi_at]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.psi_at_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (c : Slice F) (lag : Slice F)
  (iter : core.ops.range.Range Std.Usize) (s : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some x =>
    let row ← fieldFieldInst.zero
    let row1 ←
      proof.psi_at_loop0_loop0 fieldFieldInst
        { start := 0#usize, «end» := params.LANES } c lag x row
    let t ← Slice.index_usize lag x
    let t1 ← fieldFieldInst.mul t row1
    let s1 ← fieldFieldInst.add s t1
    ok (cont (iter1, s1))

/-- [nunatak::proof::psi_at]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.psi_at_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (c : Slice F)
  (lag : Slice F) (s : F) :
  Result F
  := do
  loop
    (fun (iter1, s1) => proof.psi_at_loop0.body fieldFieldInst c lag iter1 s1)
    (iter, s)

/-- [nunatak::proof::psi_at]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.psi_at
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (c : Slice F) (lag : Slice F) :
  Result F
  := do
  let s ← fieldFieldInst.zero
  proof.psi_at_loop0 fieldFieldInst { start := 0#usize, «end» := params.LANES }
    c lag s

/-- [nunatak::proof::psi_values]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.psi_values_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (c : Slice F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some z =>
    let i ← lift (UScalar.cast .U32 params.LANES)
    let i1 ← lift (UScalar.cast .U32 z)
    let t ← fieldFieldInst.node i1
    let v ← proof.basis fieldFieldInst 1#u32 i t
    let s := alloc.vec.Vec.deref v
    let t1 ← proof.psi_at fieldFieldInst c s
    let out1 ← alloc.vec.Vec.push out t1
    ok (cont (iter1, out1))

/-- [nunatak::proof::psi_values]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.psi_values_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (c : Slice F)
  (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => proof.psi_values_loop.body fieldFieldInst c iter1
      out1)
    (iter, out)

/-- [nunatak::proof::psi_values]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.psi_values
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (c : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i ← params.LANES - 1#usize
  let out := alloc.vec.Vec.with_capacity F i
  let i1 ← params.LANES + 1#usize
  let i2 ← proof.PSI_NODES
  let i3 ← i2 + 1#usize
  proof.psi_values_loop fieldFieldInst { start := i1, «end» := i3 } c out

/-- [nunatak::proof::add_outer]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.add_outer_loop0.body
  {B : Type} (u : Slice B) (v : Slice B) (stride : Std.Usize)
  (slot : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (us : Array B 16#usize) (vs : Array B 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array B 16#usize) ×
    (Array B 16#usize)) ((Array B 16#usize) × (Array B 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (us, vs))
  | some x =>
    let i ← x * stride
    let i1 ← i + slot
    let t ← Slice.index_usize u i1
    let a ← Array.update us x t
    let i2 ← x * stride
    let i3 ← i2 + slot
    let t1 ← Slice.index_usize v i3
    let a1 ← Array.update vs x t1
    ok (cont (iter1, a, a1))

/-- [nunatak::proof::add_outer]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.add_outer_loop0
  {B : Type} (iter : core.ops.range.Range Std.Usize) (u : Slice B)
  (v : Slice B) (stride : Std.Usize) (slot : Std.Usize) (us : Array B 16#usize)
  (vs : Array B 16#usize) :
  Result ((Array B 16#usize) × (Array B 16#usize))
  := do
  loop
    (fun (iter1, us1, vs1) => proof.add_outer_loop0.body u v stride slot iter1
      us1 vs1)
    (iter, us, vs)

/-- [nunatak::proof::add_outer]: loop body 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.add_outer_loop1_loop0.body
  {B : Type} (fieldScalarInst : field.Scalar B) (us : Array B 16#usize)
  (vs : Array B 16#usize) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (m : Slice B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice B)) (Slice B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some y =>
    let i ← x * params.LANES
    let i1 ← i + y
    let t ← Slice.index_usize m i1
    let t1 ← Array.index_usize us x
    let t2 ← Array.index_usize vs y
    let t3 ← fieldScalarInst.mul t1 t2
    let t4 ← fieldScalarInst.add t t3
    let i2 ← x * params.LANES
    let i3 ← i2 + y
    let s ← Slice.update m i3 t4
    ok (cont (iter1, s))

/-- [nunatak::proof::add_outer]: loop 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.add_outer_loop1_loop0
  {B : Type} (fieldScalarInst : field.Scalar B)
  (iter : core.ops.range.Range Std.Usize) (m : Slice B) (us : Array B 16#usize)
  (vs : Array B 16#usize) (x : Std.Usize) :
  Result (Slice B)
  := do
  loop
    (fun (iter1, m1) => proof.add_outer_loop1_loop0.body fieldScalarInst us vs
      x iter1 m1)
    (iter, m)

/-- [nunatak::proof::add_outer]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.add_outer_loop1.body
  {B : Type} (fieldScalarInst : field.Scalar B) (us : Array B 16#usize)
  (vs : Array B 16#usize) (iter : core.ops.range.Range Std.Usize) (m : Slice B)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice B)) (Slice B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some x =>
    let m1 ←
      proof.add_outer_loop1_loop0 fieldScalarInst
        { start := 0#usize, «end» := params.LANES } m us vs x
    ok (cont (iter1, m1))

/-- [nunatak::proof::add_outer]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.add_outer_loop1
  {B : Type} (fieldScalarInst : field.Scalar B)
  (iter : core.ops.range.Range Std.Usize) (m : Slice B) (us : Array B 16#usize)
  (vs : Array B 16#usize) :
  Result (Slice B)
  := do
  loop
    (fun (iter1, m1) => proof.add_outer_loop1.body fieldScalarInst us vs iter1
      m1)
    (iter, m)

/-- [nunatak::proof::add_outer]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.add_outer
  {B : Type} (fieldScalarInst : field.Scalar B) (m : Slice B) (u : Slice B)
  (v : Slice B) (stride : Std.Usize) (slot : Std.Usize) :
  Result (Slice B)
  := do
  let t ← fieldScalarInst.zero
  let us := Array.repeat 16#usize t
  let t1 ← fieldScalarInst.zero
  let vs := Array.repeat 16#usize t1
  let (us1, vs1) ←
    proof.add_outer_loop0 { start := 0#usize, «end» := params.LANES } u v
      stride slot us vs
  let m1 ←
    proof.add_outer_loop1 fieldScalarInst
      { start := 0#usize, «end» := params.LANES } m us1 vs1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize fieldScalarInst.zeroizeZeroizeInst us1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize fieldScalarInst.zeroizeZeroizeInst vs1
  ok m1

/-- [nunatak::proof::relation_outer]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.relation_outer_loop0.body
  {B : Type} (fieldScalarInst : field.Scalar B)
  (iter : core.ops.range.Range Std.Usize) (m : Slice B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice B)) (Slice B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some k =>
    let t ← fieldScalarInst.zero
    let s ← Slice.update m k t
    ok (cont (iter1, s))

/-- [nunatak::proof::relation_outer]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.relation_outer_loop0
  {B : Type} (fieldScalarInst : field.Scalar B)
  (iter : core.ops.range.Range Std.Usize) (m : Slice B) :
  Result (Slice B)
  := do
  loop
    (fun (iter1, m1) => proof.relation_outer_loop0.body fieldScalarInst iter1
      m1)
    (iter, m)

/-- [nunatak::proof::relation_outer]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.relation_outer_loop1.body
  {B : Type} (fieldScalarInst : field.Scalar B) (u : Slice B) (v : Slice B)
  (stride : Std.Usize) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (m : Slice B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice B)) (Slice B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some t =>
    let i ← slot + t
    let m1 ← proof.add_outer fieldScalarInst m u v stride i
    ok (cont (iter1, m1))

/-- [nunatak::proof::relation_outer]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.relation_outer_loop1
  {B : Type} (fieldScalarInst : field.Scalar B)
  (iter : core.ops.range.Range Std.Usize) (m : Slice B) (u : Slice B)
  (v : Slice B) (stride : Std.Usize) (slot : Std.Usize) :
  Result (Slice B)
  := do
  loop
    (fun (iter1, m1) => proof.relation_outer_loop1.body fieldScalarInst u v
      stride slot iter1 m1)
    (iter, m)

/-- [nunatak::proof::relation_outer]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.relation_outer
  {B : Type} (fieldScalarInst : field.Scalar B) (m : Slice B) (u : Slice B)
  (v : Slice B) (stride : Std.Usize) (slot : Std.Usize) (count : Std.Usize) :
  Result (Slice B)
  := do
  let i ← params.LANES * params.LANES
  let m1 ←
    proof.relation_outer_loop0 fieldScalarInst { start := 0#usize, «end» := i }
      m
  proof.relation_outer_loop1 fieldScalarInst
    { start := 0#usize, «end» := count } m1 u v stride slot

/-- [nunatak::proof::cross]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.cross_loop0_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (omega : Slice F) (m : Array Clause0_Base 256#usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (c : alloc.vec.Vec F)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some k =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) c k
    let t1 ← Slice.index_usize omega j
    let t2 ← Array.index_usize m k
    let t3 ← fieldFieldInst.scale t1 t2
    let t4 ← fieldFieldInst.add t t3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) c k
    let c1 := index_mut_back t4
    ok (cont (iter1, c1))

/-- [nunatak::proof::cross]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.cross_loop0_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (omega : Slice F)
  (c : alloc.vec.Vec F) (m : Array Clause0_Base 256#usize) (j : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, c1) => proof.cross_loop0_loop0.body fieldFieldInst omega m j
      iter1 c1)
    (iter, c)

/-- [nunatak::proof::cross]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.cross_loop0.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (products : Slice Std.U32) (u : Slice Clause0_Base)
  (v : Slice Clause0_Base) (omega : Slice F) (stride : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : alloc.vec.Vec F)
  (m : Array Clause0_Base 256#usize) (slot : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    (Array Clause0_Base 256#usize) × Std.Usize) ((alloc.vec.Vec F) × (Array
    Clause0_Base 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, m))
  | some j =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut m)
    let i ← Slice.index_usize products j
    let i1 ← lift (UScalar.cast .Usize i)
    let s1 ←
      proof.relation_outer fieldFieldInst.ScalarInst s u v stride slot i1
    let i2 ← Slice.index_usize products j
    let i3 ← lift (UScalar.cast .Usize i2)
    let slot1 ← slot + i3
    let i4 ← params.LANES * params.LANES
    let m1 := to_slice_mut_back s1
    let c1 ←
      proof.cross_loop0_loop0 fieldFieldInst { start := 0#usize, «end» := i4 }
        omega c m1 j
    ok (cont (iter1, c1, m1, slot1))

/-- [nunatak::proof::cross]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.cross_loop0
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize)
  (products : Slice Std.U32) (u : Slice Clause0_Base) (v : Slice Clause0_Base)
  (omega : Slice F) (stride : Std.Usize) (c : alloc.vec.Vec F)
  (m : Array Clause0_Base 256#usize) (slot : Std.Usize) :
  Result ((alloc.vec.Vec F) × (Array Clause0_Base 256#usize))
  := do
  loop
    (fun (iter1, c1, m1, slot1) => proof.cross_loop0.body fieldFieldInst
      products u v omega stride iter1 c1 m1 slot1)
    (iter, c, m, slot)

/-- [nunatak::proof::cross]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.cross
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (products : Slice Std.U32) (u : Slice Clause0_Base)
  (v : Slice Clause0_Base) (omega : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len u
  let stride ← i / params.LANES
  let i1 ← params.LANES * params.LANES
  let c ← proof.zeros fieldFieldInst i1
  let t ← fieldFieldInst.ScalarInst.zero
  let m := Array.repeat 256#usize t
  let i2 := Slice.len products
  let (c1, m1) ←
    proof.cross_loop0 fieldFieldInst { start := 0#usize, «end» := i2 } products
      u v omega stride c m 0#usize
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize
      fieldFieldInst.ScalarInst.zeroizeZeroizeInst m1
  ok c1

/-- [nunatak::proof::{nunatak::proof::Prover<F, Clause0_Base>}::message]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Prover.message
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Prover F Clause0_Base) (coin : proof.Coin F)
  (with_v1 : mldsa.keccak.Stream) (with_v2 : mldsa.keccak.Stream) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × (proof.Prover F
    Clause0_Base) × mldsa.keccak.Stream × mldsa.keccak.Stream)
  := do
  if self.done = 0#usize
  then
    let i := alloc.vec.Vec.len self.products
    let r ← proof.weights_of fieldFieldInst coin i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref self.products
      let s1 := alloc.vec.Vec.deref self.u
      let s2 := alloc.vec.Vec.deref self.v
      let s3 := alloc.vec.Vec.deref val
      let c ← proof.cross fieldFieldInst s s1 s2 s3
      let s4 := alloc.vec.Vec.deref c
      let psi ← proof.psi_values fieldFieldInst s4
      let s5 := alloc.vec.Vec.deref psi
      let (message, with_v11) ←
        proof.share fieldFieldInst s5 params.LANES with_v1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) psi
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) c
      ok (core.result.Result.Ok message, { self with omega := val }, with_v11,
        with_v2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, self, with_v1, with_v2)
  else
    let r ← proof.point_of fieldFieldInst coin
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let self1 ← proof.Prover.fold fieldFieldInst self val
      let (v, self2, with_v11, with_v21) ←
        proof.Prover.later fieldFieldInst self1 with_v1 with_v2
      ok (core.result.Result.Ok v, self2, with_v11, with_v21)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r1, self, with_v1, with_v2)

/-- [nunatak::proof::{nunatak::proof::Prover<F, Clause0_Base>}::level]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Prover.level
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Prover F Clause0_Base) (coin : proof.Coin F)
  (with_v1 : mldsa.keccak.Stream) (with_v2 : mldsa.keccak.Stream) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × (proof.Prover F
    Clause0_Base) × mldsa.keccak.Stream × mldsa.keccak.Stream)
  := do
  if self.done >= params.LEVELS
  then ok (core.result.Result.Err Abort.Order, self, with_v1, with_v2)
  else
    let (r, self1, with_v11, with_v21) ←
      proof.Prover.message fieldFieldInst self coin with_v1 with_v2
    match r with
    | core.result.Result.Ok _ =>
      let i ← self1.done + 1#usize
      ok (r, { self1 with done := i }, with_v11, with_v21)
    | core.result.Result.Err _ =>
      let i ← proof.ENDED
      ok (r, { self1 with done := i }, with_v11, with_v21)

/-- [nunatak::proof::{impl core::ops::drop::Drop for nunatak::proof::Prover<F, Clause0_Base>}::drop]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Prover.Insts.CoreOpsDropDrop.drop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Prover F Clause0_Base) :
  Result (proof.Prover F Clause0_Base)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      fieldFieldInst.ScalarInst.zeroizeZeroizeInst self.u
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      fieldFieldInst.ScalarInst.zeroizeZeroizeInst self.v
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) self.omega
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) self.lanes
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) self.us
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      fieldFieldInst.zeroizeDefaultIsZeroesInst) self.vs
  ok
    { self with u := v, v := v1, omega := v2, lanes := v3, us := v4, vs := v5 }

/-- [nunatak::proof::{nunatak::proof::Side<F, Clause0_Base>}::finish]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Side.finish
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Side F Clause0_Base) (rho : F) :
  Result (core.result.Result (F × F) Abort)
  := do
  if self.done != params.LEVELS
  then ok (core.result.Result.Err Abort.Order)
  else
    let r ← proof.checked fieldFieldInst rho
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref self.vector
      let t ← proof.evaluate fieldFieldInst 0#u32 s val
      let t1 ← proof.Side.claim fieldFieldInst self val
      ok (core.result.Result.Ok (t, t1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (F × F) (core.convert.FromSame Abort) residual

/-- [nunatak::proof::{nunatak::proof::First<F, Clause0_Base>}::finish]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.First.finish
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.First F Clause0_Base) (rho : F) :
  Result (core.result.Result (F × F) Abort)
  := do
  proof.Side.finish fieldFieldInst self.side rho

/-- [nunatak::proof::widen]: loop body 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.widen_loop0_loop0.body
  {B : Type} (table : Slice B) (n : Std.Usize) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec B))
    (alloc.vec.Vec B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← x * n
    let i1 ← i + s
    let t ← Slice.index_usize table i1
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [nunatak::proof::widen]: loop 1:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.widen_loop0_loop0
  {B : Type} (iter : core.ops.range.Range Std.Usize) (table : Slice B)
  (n : Std.Usize) (out : alloc.vec.Vec B) (x : Std.Usize) :
  Result (alloc.vec.Vec B)
  := do
  loop
    (fun (iter1, out1) => proof.widen_loop0_loop0.body table n x iter1 out1)
    (iter, out)

/-- [nunatak::proof::widen]: loop body 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.widen_loop0_loop1.body
  {B : Type} (fieldScalarInst : field.Scalar B)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec B))
    (alloc.vec.Vec B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let t ← fieldScalarInst.zero
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [nunatak::proof::widen]: loop 2:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.widen_loop0_loop1
  {B : Type} (fieldScalarInst : field.Scalar B)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec B) :
  Result (alloc.vec.Vec B)
  := do
  loop
    (fun (iter1, out1) => proof.widen_loop0_loop1.body fieldScalarInst iter1
      out1)
    (iter, out)

/-- [nunatak::proof::widen]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.widen_loop0.body
  {B : Type} (fieldScalarInst : field.Scalar B) (table : Slice B)
  (n : Std.Usize) (stride : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec B) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec B))
    (alloc.vec.Vec B))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let out1 ←
      proof.widen_loop0_loop0 { start := 0#usize, «end» := n } table n out x
    let out2 ←
      proof.widen_loop0_loop1 fieldScalarInst { start := n, «end» := stride }
        out1
    ok (cont (iter1, out2))

/-- [nunatak::proof::widen]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.widen_loop0
  {B : Type} (fieldScalarInst : field.Scalar B)
  (iter : core.ops.range.Range Std.Usize) (table : Slice B) (n : Std.Usize)
  (stride : Std.Usize) (out : alloc.vec.Vec B) :
  Result (alloc.vec.Vec B)
  := do
  loop
    (fun (iter1, out1) => proof.widen_loop0.body fieldScalarInst table n stride
      iter1 out1)
    (iter, out)

/-- [nunatak::proof::widen]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.widen
  {B : Type} (fieldScalarInst : field.Scalar B) (table : Slice B)
  (n : Std.Usize) (stride : Std.Usize) :
  Result (alloc.vec.Vec B)
  := do
  let i ← params.LANES * stride
  let out := alloc.vec.Vec.with_capacity B i
  proof.widen_loop0 fieldScalarInst { start := 0#usize, «end» := params.LANES }
    table n stride out

/-- [nunatak::proof::{nunatak::proof::Shape}::relations]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Shape.relations (self : proof.Shape) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.products)

/-- [nunatak::proof::{nunatak::proof::Side<F, Clause0_Base>}::new]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Side.new
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (shape : proof.Shape) (table : Slice Clause0_Base)
  (linear : Slice Clause0_Base) (weighted : Bool) :
  Result (core.result.Result (proof.Side F Clause0_Base) Abort)
  := do
  let slots ← proof.Shape.slots shape
  let i := Slice.len table
  let i1 ← params.LANES * slots
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len linear
    let i3 ← proof.Shape.relations shape
    let i4 ← params.LANES * i3
    if i2 != i4
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s := alloc.vec.Vec.deref shape.products
      let products ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      let plan ← proof.plan slots
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          plan 0#usize
      let i6 ← proof.padded slots i5
      let table1 ← proof.widen fieldFieldInst.ScalarInst table slots i6
      let linear1 ←
        alloc.slice.Slice.to_vec
          fieldFieldInst.ScalarInst.coremarkerCopyInst.cloneInst linear
      let eta ← fieldFieldInst.zero
      ok (core.result.Result.Ok
        {
          products,
          slots,
          table := table1,
          linear := linear1,
          weighted,
          omega := (alloc.vec.Vec.new F),
          lanes := (alloc.vec.Vec.new F),
          vector := (alloc.vec.Vec.new F),
          shares := (alloc.vec.Vec.new F),
          eta,
          blocks := plan,
          done := 0#usize
        })

/-- [nunatak::proof::{nunatak::proof::First<F, Clause0_Base>}::new]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.First.new
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (shape : proof.Shape) (u : Slice Clause0_Base)
  (l1 : Slice Clause0_Base) :
  Result (core.result.Result (proof.First F Clause0_Base) Abort)
  := do
  let r ← proof.Side.new fieldFieldInst shape u l1 true
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok { side := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (proof.First F Clause0_Base) (core.convert.FromSame Abort) residual

/-- [nunatak::proof::{nunatak::proof::Prover<F, Clause0_Base>}::new]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Prover.new
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (shape : proof.Shape) (u : Slice Clause0_Base)
  (v : Slice Clause0_Base) :
  Result (core.result.Result (proof.Prover F Clause0_Base) Abort)
  := do
  let n ← proof.Shape.slots shape
  let i := Slice.len u
  let i1 ← params.LANES * n
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len v
    let i3 ← params.LANES * n
    if i2 != i3
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s := alloc.vec.Vec.deref shape.products
      let products ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      let plan ← proof.plan n
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          plan 0#usize
      let stride ← proof.padded n i4
      let u1 ← proof.widen fieldFieldInst.ScalarInst u n stride
      let v1 ← proof.widen fieldFieldInst.ScalarInst v n stride
      ok (core.result.Result.Ok
        {
          products,
          u := u1,
          v := v1,
          omega := (alloc.vec.Vec.new F),
          lanes := (alloc.vec.Vec.new F),
          us := (alloc.vec.Vec.new F),
          vs := (alloc.vec.Vec.new F),
          blocks := plan,
          done := 0#usize
        })

/-- [nunatak::proof::{nunatak::proof::Second<F, Clause0_Base>}::finish]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Second.finish
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Second F Clause0_Base) (rho : F) :
  Result (core.result.Result (F × F) Abort)
  := do
  proof.Side.finish fieldFieldInst self.side rho

/-- [nunatak::proof::{nunatak::proof::Second<F, Clause0_Base>}::new]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Second.new
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (shape : proof.Shape) (v : Slice Clause0_Base)
  (l2 : Slice Clause0_Base) :
  Result (core.result.Result (proof.Second F Clause0_Base) Abort)
  := do
  let r ← proof.Side.new fieldFieldInst shape v l2 false
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok { side := val })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (proof.Second F Clause0_Base) (core.convert.FromSame Abort) residual

/-- [nunatak::proof::{nunatak::proof::Second<F, Clause0_Base>}::take]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Second.take
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Second F Clause0_Base) (coin : proof.Coin F)
  (received : Slice F) (with_p : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × (proof.Second F Clause0_Base) ×
    mldsa.keccak.Stream)
  := do
  let (r, s) ← proof.Side.open fieldFieldInst self.side coin
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← s.done + 1#usize
    let (zero, with_p1) ← proof.fresh fieldFieldInst (i = params.LEVELS) with_p
    let s1 ← proof.Side.close fieldFieldInst s received zero
    ok (core.result.Result.Ok (), { side := s1 }, with_p1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, { side := s }, with_p)

/-- [nunatak::proof::read]: loop body 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop_body]
def _root_.nunatak.proof.read_loop.body
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (sent : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec F) (bad : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    Bool) ((alloc.vec.Vec F) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, bad))
  | some k =>
    let i ← fieldFieldInst.BYTES
    let i1 ← k * i
    let i2 ← k + 1#usize
    let i3 ← fieldFieldInst.BYTES
    let i4 ← i2 * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sent { start := i1, «end» := i4 }
    let o1 ← fieldFieldInst.from_bytes s
    match o1 with
    | none => ok (cont (iter1, out, true))
    | some x =>
      let out1 ← alloc.vec.Vec.push out x
      ok (cont (iter1, out1, bad))

/-- [nunatak::proof::read]: loop 0:
    Source: 'nunatak/src/proof.rs' -/
@[rust_loop]
def _root_.nunatak.proof.read_loop
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (iter : core.ops.range.Range Std.Usize) (sent : Slice Std.U8)
  (out : alloc.vec.Vec F) (bad : Bool) :
  Result ((alloc.vec.Vec F) × Bool)
  := do
  loop
    (fun (iter1, out1, bad1) => proof.read_loop.body fieldFieldInst sent iter1
      out1 bad1)
    (iter, out, bad)

/-- [nunatak::proof::read]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.read
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (sent : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec F) Abort)
  := do
  let i := Slice.len sent
  let i1 ← fieldFieldInst.BYTES
  let i2 ← count * i1
  if i != i2
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let out := alloc.vec.Vec.with_capacity F count
    let (out1, bad) ←
      proof.read_loop fieldFieldInst { start := 0#usize, «end» := count } sent
        out false
    if bad
    then
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) out1
      ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Ok out1)

/-- [nunatak::proof::{nunatak::proof::Second<F, Clause0_Base>}::step]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Second.step
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Second F Clause0_Base) (coin : proof.Coin F)
  (message : Slice Std.U8) (with_p : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × (proof.Second F Clause0_Base) ×
    mldsa.keccak.Stream)
  := do
  if self.side.done >= params.LEVELS
  then ok (core.result.Result.Err Abort.Order, self, with_p)
  else
    let v ← proof.sent self.side.slots
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        self.side.done
    let r ← proof.read fieldFieldInst message i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (result, self1, with_p1) ←
        proof.Second.take fieldFieldInst self coin s with_p
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          fieldFieldInst.zeroizeDefaultIsZeroesInst) val
      ok (result, self1, with_p1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let result ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (result, self, with_p)

/-- [nunatak::proof::{nunatak::proof::Second<F, Clause0_Base>}::level]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Second.level
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (self : proof.Second F Clause0_Base) (coin : proof.Coin F)
  (message : Slice Std.U8) (with_p : mldsa.keccak.Stream) :
  Result ((core.result.Result Unit Abort) × (proof.Second F Clause0_Base) ×
    mldsa.keccak.Stream)
  := do
  let (r, self1, with_p1) ←
    proof.Second.step fieldFieldInst self coin message with_p
  match r with
  | core.result.Result.Ok _ => ok (core.result.Result.Ok (), self1, with_p1)
  | core.result.Result.Err _ =>
    let i ← proof.ENDED
    ok (r, { side := { self1.side with done := i } }, with_p1)

/-- [nunatak::proof::accept]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.accept
  {F : Type} {Clause0_Base : Type} (fieldFieldInst : field.Field F
  Clause0_Base) (u : F) (v : F) (z1 : F) (z2 : F) :
  Result (core.result.Result Unit Abort)
  := do
  let t ← fieldFieldInst.mul u v
  let t1 ← fieldFieldInst.sub t z1
  let t2 ← fieldFieldInst.sub t1 z2
  let b ← fieldFieldInst.is_zero t2
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.Proof)

/-- [nunatak::proof::{impl core::clone::Clone for nunatak::proof::Shape}::clone]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Shape.Insts.CoreCloneClone.clone
  (self : proof.Shape) : Result proof.Shape := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.products
  ok { products := v }

/-- Trait implementation: [nunatak::proof::{impl core::clone::Clone for nunatak::proof::Shape}]
    Source: 'nunatak/src/proof.rs' -/
@[reducible]
def _root_.nunatak.proof.Shape.Insts.CoreCloneClone : core.clone.Clone proof.Shape := {
  clone := proof.Shape.Insts.CoreCloneClone.clone
}

/-- [nunatak::proof::{impl core::fmt::Debug for nunatak::proof::Shape}::fmt]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Shape.Insts.CoreFmtDebug.fmt
  (self : proof.Shape) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU32))
      self.products
  core.fmt.Formatter.debug_struct_field1_finish f (Rust.toStr "Shape") (Rust.toStr
    "products") dyn

/-- Trait implementation: [nunatak::proof::{impl core::fmt::Debug for nunatak::proof::Shape}]
    Source: 'nunatak/src/proof.rs' -/
@[reducible]
def _root_.nunatak.proof.Shape.Insts.CoreFmtDebug : core.fmt.Debug proof.Shape := {
  fmt := proof.Shape.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nunatak::proof::{impl core::marker::StructuralPartialEq for nunatak::proof::Shape}]
    Source: 'nunatak/src/proof.rs' -/
@[reducible]
def _root_.nunatak.proof.Shape.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq proof.Shape := {
}

/-- [nunatak::proof::{impl core::cmp::PartialEq<nunatak::proof::Shape> for nunatak::proof::Shape}::eq]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Shape.Insts.CoreCmpPartialEqShape.eq
  (self : proof.Shape) (other : proof.Shape) : Result Bool := do
  alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 self.products
    other.products

/-- Trait implementation: [nunatak::proof::{impl core::cmp::PartialEq<nunatak::proof::Shape> for nunatak::proof::Shape}]
    Source: 'nunatak/src/proof.rs' -/
@[reducible]
impl_def proof.Shape.Insts.CoreCmpPartialEqShape : core.cmp.PartialEq
  proof.Shape proof.Shape := {
  eq := proof.Shape.Insts.CoreCmpPartialEqShape.eq
  ne := core.cmp.PartialEq.ne.trait_default
    proof.Shape.Insts.CoreCmpPartialEqShape
}

/-- [nunatak::proof::{impl core::cmp::Eq for nunatak::proof::Shape}::assert_fields_are_eq]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Shape.Insts.CoreCmpEq.assert_fields_are_eq
  (self : proof.Shape) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::proof::{impl core::cmp::Eq for nunatak::proof::Shape}]
    Source: 'nunatak/src/proof.rs' -/
@[reducible]
def _root_.nunatak.proof.Shape.Insts.CoreCmpEq : core.cmp.Eq proof.Shape := {
  partialEqInst := proof.Shape.Insts.CoreCmpPartialEqShape
  assert_fields_are_eq := proof.Shape.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak::proof::{impl core::clone::Clone for nunatak::proof::Coin<F>}::clone]:
    Source: 'nunatak/src/proof.rs' -/
def _root_.nunatak.proof.Coin.Insts.CoreCloneClone.clone
  {F : Type} (corecloneCloneInst : core.clone.Clone F) (self : proof.Coin F) :
  Result (proof.Coin F)
  := do
  match self with
  | proof.Coin.Weights __self_0 =>
    let a ← core.array.CloneArray.clone core.clone.CloneU8 __self_0
    ok (proof.Coin.Weights a)
  | proof.Coin.Oracle __self_0 __self_1 =>
    let a ← core.array.CloneArray.clone core.clone.CloneU8 __self_0
    let a1 ← core.array.CloneArray.clone core.clone.CloneU8 __self_1
    ok (proof.Coin.Oracle a a1)
  | proof.Coin.Point __self_0 =>
    let t ← corecloneCloneInst.clone __self_0
    ok (proof.Coin.Point t)

/-- Trait implementation: [nunatak::proof::{impl core::clone::Clone for nunatak::proof::Coin<F>}]
    Source: 'nunatak/src/proof.rs' -/
@[reducible]
def _root_.nunatak.proof.Coin.Insts.CoreCloneClone {F : Type} (corecloneCloneInst :
  core.clone.Clone F) : core.clone.Clone (proof.Coin F) := {
  clone := proof.Coin.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [nunatak::proof::{impl core::marker::Copy for nunatak::proof::Coin<F>}]
    Source: 'nunatak/src/proof.rs' -/
@[reducible]
def _root_.nunatak.proof.Coin.Insts.CoreMarkerCopy {F : Type} (coremarkerCopyInst :
  core.marker.Copy F) : core.marker.Copy (proof.Coin F) := {
  cloneInst := proof.Coin.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- Trait implementation: [nunatak::proof::{impl core::ops::drop::Drop for nunatak::proof::Prover<F, Clause0_Base>}]
    Source: 'nunatak/src/proof.rs' -/
@[reducible]
def _root_.nunatak.proof.Prover.Insts.CoreOpsDropDrop {F : Type} {Clause0_Base : Type}
  (fieldFieldInst : field.Field F Clause0_Base) : core.ops.drop.Drop
  (proof.Prover F Clause0_Base) := {
  drop := proof.Prover.Insts.CoreOpsDropDrop.drop fieldFieldInst
}

/-- Trait implementation: [nunatak::proof::{impl core::ops::drop::Drop for nunatak::proof::Side<F, Clause0_Base>}]
    Source: 'nunatak/src/proof.rs' -/
@[reducible]
def _root_.nunatak.proof.Side.Insts.CoreOpsDropDrop {F : Type} {Clause0_Base : Type}
  (fieldFieldInst : field.Field F Clause0_Base) : core.ops.drop.Drop
  (proof.Side F Clause0_Base) := {
  drop := proof.Side.Insts.CoreOpsDropDrop.drop fieldFieldInst
}

end nunatak
