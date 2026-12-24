import Refine.LargeEngine.Statement.Ring
import Rust.Std.Spec
/-! # The calls of the check rings modulo 2^32 and 2^64, written once for both words -/
set_option linter.unusedVariables false
noncomputable section
namespace Refine.LargeEngine.Power
open Aeneas Aeneas.Std Result ControlFlow Rust large_engine
open poly.eight (Lanes)
open core.ops.index (IndexMutSlice)
open core.slice.index (SliceIndexRangeToUsizeSlice SliceIndexRangeFromUsizeSlice SliceIndexRangeUsizeSlice SliceIndexUsizeSlice
  SliceIndexRangeFullSlice)

abbrev Ln (ty : UScalarTy) := Lanes (UScalar ty)
/-- What differs between the two instances. -/
structure Parts (Self : Type) (ty : UScalarTy) where
  H : base.Held Self (UScalar ty)
  I : poly.Word (UScalar ty)
  ring : base.Ring
  bits : Usize
  one : UScalar ty
  zero : Array (UScalar ty) 256#usize
  none : Array (Ln ty) 256#usize
variable {Self : Type} {ty : UScalarTy}

namespace Form
def run_at (P : Parts Self ty) (run1 : alloc.vec.Vec (Ln ty)) (i : Usize) (period : Usize) : Result (Array (Ln ty) 256#usize) := do
  let (s, index_mut_back) ← core.array.Array.index_mut (IndexMutSlice (SliceIndexRangeToUsizeSlice (Ln ty))) P.none ⟨period⟩
  let i1 ← i + period
  let s1 ← alloc.vec.Vec.index (SliceIndexRangeUsizeSlice (Ln ty)) run1 ⟨i, i1⟩
  let s2 ← core.slice.Slice.copy_from_slice (Lanes.Insts.CoreMarkerCopy P.I.coremarkerCopyInst) s s1
  ok (index_mut_back s2)
def add_run_loop0.body (P : Parts Self ty) (point : Array U64 8#usize) (iter : Span) (ws : Array (Ln ty) 8#usize) :
    Result (ControlFlow (Span × (Array (Ln ty) 8#usize)) (Array (Ln ty) 8#usize)) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done ws)
  | some c =>
    let i ← Array.index_usize point c
    let i1 ← P.I.of i
    let a := Array.repeat 8#usize i1
    let a1 ← Array.update ws c a
    ok (cont (iter1, a1))
def add_run_loop0 (P : Parts Self ty) (iter : Span) (point : Array U64 8#usize) (ws : Array (Ln ty) 8#usize) : Result (Array (Ln ty) 8#usize) := do
  loop (fun (iter1, by1) => add_run_loop0.body P point iter1 by1) (iter, ws)
def add_run_loop1.body (P : Parts Self ty) (run1 : alloc.vec.Vec (Ln ty)) (i : Usize) (period : Usize) (ws : Array (Ln ty) 8#usize) (iter : Span)
    (acc : Array (Ln ty) 256#usize) : Result (ControlFlow (Span × (Array (Ln ty) 256#usize)) (Array (Ln ty) 256#usize)) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done acc)
  | some t =>
    let l ← Array.index_usize acc t
    let s := alloc.vec.Vec.deref run1
    let i1 ← i + t
    let i2 ← 2#usize * period
    let l1 ← check.ring.add_turns P.I l s (i1, i2) ws
    let a ← Array.update acc t l1
    ok (cont (iter1, a))
def add_run_loop1 (P : Parts Self ty) (iter : Span) (acc : Array (Ln ty) 256#usize) (run1 : alloc.vec.Vec (Ln ty)) (i : Usize)
    (period : Usize) (ws : Array (Ln ty) 8#usize) : Result (Array (Ln ty) 256#usize) := do
  loop (fun (iter1, to1) => add_run_loop1.body P run1 i period ws iter1 to1) (iter, acc)
def add_run (P : Parts Self ty) (acc : Array (Ln ty) 256#usize) (run1 : alloc.vec.Vec (Ln ty)) (i : Usize) (period : Usize) (point : Array U64 8#usize) :
    Result (Array (Ln ty) 256#usize) := do
  let l ← Lanes.Insts.CoreDefaultDefault.default P.I.coredefaultDefaultInst
  let ws := Array.repeat 8#usize l
  let by1 ← add_run_loop0 P ⟨0#usize, 8#usize⟩ point ws
  add_run_loop1 P ⟨0#usize, period⟩ acc run1 i period by1
def run_loop.body (P : Parts Self ty) (x : base.Planes Self (UScalar ty)) (src : Usize) (period : Usize) (iter : Span) (out : alloc.vec.Vec (Ln ty)) :
    Result (ControlFlow (Span × (alloc.vec.Vec (Ln ty))) (alloc.vec.Vec (Ln ty))) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← base.Planes.plane P.H.BaseInst x c
    let i ← src + period
    let s2 ← core.slice.index.Slice.index (SliceIndexRangeUsizeSlice (UScalar ty)) s1 ⟨src, i⟩
    let s3 ← check.ring.lay_twice P.I s c s2
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))
def run_loop (P : Parts Self ty) (iter : Span) (x : base.Planes Self (UScalar ty)) (src : Usize) (period : Usize) (out : alloc.vec.Vec (Ln ty)) :
    Result (alloc.vec.Vec (Ln ty)) := do
  loop (fun (iter1, out1) => run_loop.body P x src period iter1 out1) (iter, out)
def run (P : Parts Self ty) (x : base.Planes Self (UScalar ty)) (src : Usize) (period : Usize) : Result (alloc.vec.Vec (Ln ty)) := do
  let i ← 16#usize * period
  let out := alloc.vec.Vec.with_capacity (Ln ty) i
  let i1 ← 2#usize * period
  let l ← Lanes.Insts.CoreDefaultDefault.default P.I.coredefaultDefaultInst
  let out1 ← alloc.vec.Vec.resize (Lanes.Insts.CoreCloneClone P.I.coremarkerCopyInst.cloneInst) out i1 l
  let out2 ← run_loop P ⟨0#usize, 8#usize⟩ x src period out1
  check.ring.turned P.I out2
def add_group_loop.body (P : Parts Self ty) (a : Array (UScalar ty) 256#usize) (x : alloc.vec.Vec (Ln ty)) (iter : Span) (acc : alloc.vec.Vec (Array (Ln ty) 512#usize)) :
    Result (ControlFlow (Span × (alloc.vec.Vec (Array (Ln ty) 512#usize))) (alloc.vec.Vec (Array (Ln ty) 512#usize))) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done acc)
  | some t =>
    let (a1, index_mut_back) ← alloc.vec.Vec.index_mut (SliceIndexUsizeSlice (Array (Ln ty) 512#usize)) acc 0#usize
    let i ← t + 256#usize
    let (s, index_mut_back1) ← core.array.Array.index_mut (IndexMutSlice (SliceIndexRangeUsizeSlice (Ln ty))) a1 ⟨t, i⟩
    let l ← alloc.vec.Vec.index (SliceIndexUsizeSlice (Ln ty)) x t
    let s1 ← check.ring.add_point P.I s a l
    let a2 := index_mut_back1 s1
    let to1 := index_mut_back a2
    ok (cont (iter1, to1))
def add_group_loop (P : Parts Self ty) (iter : Span) (acc : alloc.vec.Vec (Array (Ln ty) 512#usize)) (a : Array (UScalar ty) 256#usize) (x : alloc.vec.Vec (Ln ty)) :
    Result (alloc.vec.Vec (Array (Ln ty) 512#usize)) := do
  loop (fun (iter1, to1) => add_group_loop.body P a x iter1 to1) (iter, acc)
def add_group (P : Parts Self ty) (acc : alloc.vec.Vec (Array (Ln ty) 512#usize)) (a : Array (UScalar ty) 256#usize) (x : alloc.vec.Vec (Ln ty))
    (room : check.ring.Scratch (UScalar ty)) : Result ((alloc.vec.Vec (Array (Ln ty) 512#usize)) × (check.ring.Scratch (UScalar ty))) := do
  let i := alloc.vec.Vec.len x
  if i <= check.ring.SPARSE
  then
    let i1 := alloc.vec.Vec.len x
    let to1 ← add_group_loop P ⟨0#usize, i1⟩ acc a x
    ok (to1, room)
  else
    let a1 ← check.ring.copies P.I room.left a
    let i1 := alloc.vec.Vec.len x
    let (s, index_mut_back) ← core.array.Array.index_mut (IndexMutSlice (SliceIndexRangeToUsizeSlice (Ln ty))) room.right ⟨i1⟩
    let s1 := alloc.vec.Vec.deref x
    let s2 ← core.slice.Slice.copy_from_slice (Lanes.Insts.CoreMarkerCopy P.I.coremarkerCopyInst) s s1
    let a2 := index_mut_back s2
    let i2 := alloc.vec.Vec.len x
    let (s3, index_mut_back1) ← core.array.Array.index_mut (IndexMutSlice (SliceIndexRangeFromUsizeSlice (Ln ty))) a2 ⟨i2⟩
    let l ← Lanes.Insts.CoreDefaultDefault.default P.I.coredefaultDefaultInst
    let s4 ← core.slice.Slice.fill (Lanes.Insts.CoreCloneClone P.I.coremarkerCopyInst.cloneInst) s3 l
    let (a3, index_mut_back2) ← alloc.vec.Vec.index_mut (SliceIndexUsizeSlice (Array (Ln ty) 512#usize)) acc 0#usize
    let a4 := index_mut_back1 s4
    let (r, a5) ← poly.eight.Room.add P.I room.room a3 a1 a4
    let to1 := index_mut_back2 a5
    ok (to1, { room := r, left := a1, right := a4 })
def product_loop.body (P : Parts Self ty) (x : alloc.vec.Vec (Ln ty)) (y : alloc.vec.Vec (Ln ty)) (iter : Span) (out : alloc.vec.Vec (Ln ty)) : Result (ControlFlow (Span × (alloc.vec.Vec
    (Ln ty))) (alloc.vec.Vec (Ln ty))) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done out)
  | some t =>
    let s := alloc.vec.Vec.deref x
    let s1 := alloc.vec.Vec.deref y
    let l ← check.ring.point_product P.I s s1 t
    let (_, index_mut_back) ← alloc.vec.Vec.index_mut (SliceIndexUsizeSlice (Ln ty)) out t
    let out1 := index_mut_back l
    ok (cont (iter1, out1))
def product_loop (P : Parts Self ty) (iter : Span) (x : alloc.vec.Vec (Ln ty)) (y : alloc.vec.Vec (Ln ty)) (out : alloc.vec.Vec (Ln ty)) : Result (alloc.vec.Vec (Ln ty)) := do
  loop (fun (iter1, out1) => product_loop.body P x y iter1 out1) (iter, out)
def product (P : Parts Self ty) (x : alloc.vec.Vec (Ln ty)) (y : alloc.vec.Vec (Ln ty)) (out : alloc.vec.Vec (Ln ty)) : Result (alloc.vec.Vec (Ln ty)) := do
  let i := alloc.vec.Vec.len x
  product_loop P ⟨0#usize, i⟩ x y out
def turns (P : Parts Self ty) (x : alloc.vec.Vec (Ln ty)) : Result (alloc.vec.Vec (Ln ty)) := do
  let i := alloc.vec.Vec.len x
  let i1 ← 8#usize * i
  let out := alloc.vec.Vec.with_capacity (Ln ty) i1
  let s := alloc.vec.Vec.deref x
  let out1 ← alloc.vec.Vec.extend_from_slice (Lanes.Insts.CoreCloneClone P.I.coremarkerCopyInst.cloneInst) out s
  check.ring.turned P.I out1
def point_loop.body (P : Parts Self ty) (x : alloc.vec.Vec (Ln ty)) (t : Usize) (iter : Span) (out : Array U64 8#usize) :
    Result (ControlFlow (Span × (Array U64 8#usize)) (Array U64 8#usize)) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done out)
  | some c =>
    let l ← alloc.vec.Vec.index (SliceIndexUsizeSlice (Ln ty)) x t
    let i ← Array.index_usize l c
    let i1 ← P.I.wide i
    let a ← Array.update out c i1
    ok (cont (iter1, a))
def point_loop (P : Parts Self ty) (iter : Span) (x : alloc.vec.Vec (Ln ty)) (t : Usize) (out : Array U64 8#usize) : Result (Array U64 8#usize) := do
  loop (fun (iter1, out1) => point_loop.body P x t iter1 out1) (iter, out)
def point (P : Parts Self ty) (x : alloc.vec.Vec (Ln ty)) (t : Usize) : Result (Array U64 8#usize) := do
  let out := Array.repeat 8#usize 0#u64
  point_loop P ⟨0#usize, 8#usize⟩ x t out
def whole (P : Parts Self ty) (x : alloc.vec.Vec (Ln ty)) : Result (Array (Ln ty) 256#usize) := do
  let i := alloc.vec.Vec.len x
  let (s, index_mut_back) ← core.array.Array.index_mut (IndexMutSlice (SliceIndexRangeToUsizeSlice (Ln ty))) P.none ⟨i⟩
  let s1 := alloc.vec.Vec.deref x
  let s2 ← core.slice.Slice.copy_from_slice (Lanes.Insts.CoreMarkerCopy P.I.coremarkerCopyInst) s s1
  ok (index_mut_back s2)
def group_loop.body (P : Parts Self ty) (x : base.Planes Self (UScalar ty)) (src : Usize) (count : Usize) (first : Usize) (step : Usize) (iter : Span)
    (out : alloc.vec.Vec (Ln ty)) : Result (ControlFlow (Span × (alloc.vec.Vec (Ln ty))) (alloc.vec.Vec (Ln ty))) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done out)
  | some c =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← base.Planes.plane P.H.BaseInst x c
    let i ← src + count
    let s2 ← core.slice.index.Slice.index (SliceIndexRangeUsizeSlice (UScalar ty)) s1 ⟨src, i⟩
    let s3 ← check.ring.lay P.I s c s2 first step
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))
def group_loop (P : Parts Self ty) (iter : Span) (x : base.Planes Self (UScalar ty)) (src : Usize) (count : Usize) (first : Usize)
    (step : Usize) (out : alloc.vec.Vec (Ln ty)) : Result (alloc.vec.Vec (Ln ty)) := do
  loop (fun (iter1, out1) => group_loop.body P x src count first step iter1 out1) (iter, out)
def group (P : Parts Self ty) (x : base.Planes Self (UScalar ty)) (src : Usize) (count : Usize) (first : Usize) (step : Usize) (width : Usize) :
    Result (alloc.vec.Vec (Ln ty)) := do
  let l ← Lanes.Insts.CoreDefaultDefault.default P.I.coredefaultDefaultInst
  let out ← alloc.vec.from_elem (Lanes.Insts.CoreCloneClone P.I.coremarkerCopyInst.cloneInst) l width
  group_loop P ⟨0#usize, 8#usize⟩ x src count first step out
def add_outer (P : Parts Self ty) (acc : Array (Ln ty) 256#usize) (a : Array (UScalar ty) 256#usize) (point : Array U64 8#usize) :
    Result (Array (Ln ty) 256#usize) := do
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut acc)
  let l ← check.ring.lanes P.I point
  let s1 ← check.ring.add_point P.I s a l
  ok (to_slice_mut_back s1)
def total (P : Parts Self ty) (src : alloc.vec.Vec (Array (Ln ty) 512#usize)) : Result ((Array (UScalar ty) 256#usize) × (alloc.vec.Vec (Array (Ln ty) 512#usize))) := do
  let a ← alloc.vec.Vec.index (SliceIndexUsizeSlice (Array (Ln ty) 512#usize)) src 0#usize
  let out ← poly.eight.total P.I a
  let (a1, index_mut_back) ← alloc.vec.Vec.index_mut (SliceIndexUsizeSlice (Array (Ln ty) 512#usize)) src 0#usize
  let (s, index_mut_back1) ← core.array.Array.index_mut (IndexMutSlice (SliceIndexRangeFullSlice (Ln ty))) a1 ()
  let s1 ← Slice.Insts.ZeroizeZeroize.zeroize (Lanes.Insts.ZeroizeDefaultIsZeroes P.I) s
  let a2 := index_mut_back1 s1
  let from1 := index_mut_back a2
  ok (out, from1)
def take (P : Parts Self ty) (src : alloc.vec.Vec (Array (Ln ty) 512#usize)) : Result ((Array (Ln ty) 256#usize) × (alloc.vec.Vec (Array (Ln ty) 512#usize))) := do
  let a ← alloc.vec.Vec.index (SliceIndexUsizeSlice (Array (Ln ty) 512#usize)) src 0#usize
  let out ← poly.reduce (Lanes.Insts.Large_enginePolyWord P.I) a
  let (a1, index_mut_back) ← alloc.vec.Vec.index_mut (SliceIndexUsizeSlice (Array (Ln ty) 512#usize)) src 0#usize
  let (s, index_mut_back1) ← core.array.Array.index_mut (IndexMutSlice (SliceIndexRangeFullSlice (Ln ty))) a1 ()
  let s1 ← Slice.Insts.ZeroizeZeroize.zeroize (Lanes.Insts.ZeroizeDefaultIsZeroes P.I) s
  let a2 := index_mut_back1 s1
  let from1 := index_mut_back a2
  ok (out, from1)
def add_scaled_by (P : Parts Self ty) (acc : alloc.vec.Vec (Array (Ln ty) 512#usize)) (a : Array (UScalar ty) 256#usize) (b : Array (Ln ty) 256#usize)
    (room : check.ring.Scratch (UScalar ty)) : Result ((alloc.vec.Vec (Array (Ln ty) 512#usize)) × (check.ring.Scratch (UScalar ty))) := do
  let a1 ← check.ring.copies P.I room.left a
  let (a2, index_mut_back) ← alloc.vec.Vec.index_mut (SliceIndexUsizeSlice (Array (Ln ty) 512#usize)) acc 0#usize
  let (r, a3) ← poly.eight.Room.add P.I room.room a2 a1 b
  let to1 := index_mut_back a3
  ok (to1, { room with room := r, left := a1 })
def add_lanewise (P : Parts Self ty) (acc : alloc.vec.Vec (Array (Ln ty) 512#usize)) (a : Array (Ln ty) 256#usize) (b : Array (Ln ty) 256#usize)
    (room : check.ring.Scratch (UScalar ty)) : Result ((alloc.vec.Vec (Array (Ln ty) 512#usize)) × (check.ring.Scratch (UScalar ty))) := do
  let (a1, index_mut_back) ← alloc.vec.Vec.index_mut (SliceIndexUsizeSlice (Array (Ln ty) 512#usize)) acc 0#usize
  let (r, a2) ← poly.eight.Room.add P.I room.room a1 a b
  let to1 := index_mut_back a2
  ok (to1, { room with room := r })
def sum (P : Parts Self ty) : Result (alloc.vec.Vec (Array (Ln ty) 512#usize)) := do
  let l ← Lanes.Insts.CoreDefaultDefault.default P.I.coredefaultDefaultInst
  let a := Array.repeat 512#usize l
  alloc.vec.from_elem (core.clone.CloneArray 512#usize (Lanes.Insts.CoreCloneClone P.I.coremarkerCopyInst.cloneInst)) a 1#usize
def shift (P : Parts Self ty) (a : Array (Ln ty) 256#usize) (t : Usize) : Result (Array (Ln ty) 256#usize) := do
  let l ← Lanes.Insts.CoreDefaultDefault.default P.I.coredefaultDefaultInst
  let wide := Array.repeat 512#usize l
  let i ← t + 256#usize
  let (s, index_mut_back) ← core.array.Array.index_mut (IndexMutSlice (SliceIndexRangeUsizeSlice (Ln ty))) wide ⟨t, i⟩
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice (Lanes.Insts.CoreMarkerCopy P.I.coremarkerCopyInst) s s1
  let wide1 := index_mut_back s2
  poly.reduce (Lanes.Insts.Large_enginePolyWord P.I) wide1
def add_to_loop.body (P : Parts Self ty) (a : Array (Ln ty) 256#usize) (iter : Span) (acc : Array (Ln ty) 256#usize) :
    Result (ControlFlow (Span × (Array (Ln ty) 256#usize)) (Array (Ln ty) 256#usize)) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done acc)
  | some i =>
    let l ← Array.index_usize acc i
    let l1 ← Array.index_usize a i
    let l2 ← Lanes.Insts.Large_enginePolyWord.add P.I l l1
    let a1 ← Array.update acc i l2
    ok (cont (iter1, a1))
def add_to_loop (P : Parts Self ty) (iter : Span) (acc : Array (Ln ty) 256#usize) (a : Array (Ln ty) 256#usize) : Result (Array (Ln ty) 256#usize) := do
  loop (fun (iter1, to1) => add_to_loop.body P a iter1 to1) (iter, acc)
def add_to (P : Parts Self ty) (acc : Array (Ln ty) 256#usize) (a : Array (Ln ty) 256#usize) : Result (Array (Ln ty) 256#usize) := do
  add_to_loop P ⟨0#usize, 256#usize⟩ acc a
def set_lane (P : Parts Self ty) (acc : Array (Ln ty) 256#usize) (c : Usize) (a : Array (UScalar ty) 256#usize) : Result (Array (Ln ty) 256#usize) := do
  poly.eight.put P.I acc c a
def lane (P : Parts Self ty) (a : Array (Ln ty) 256#usize) (c : Usize) : Result (Array (UScalar ty) 256#usize) := do
  poly.eight.take P.I a c
def powers_loop.body (P : Parts Self ty) (each : alloc.vec.Vec (Array (UScalar ty) 256#usize)) (iter : Span) (out : Array (Ln ty) 256#usize) :
    Result (ControlFlow (Span × (Array (Ln ty) 256#usize)) (Array (Ln ty) 256#usize)) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ← alloc.vec.Vec.index (SliceIndexUsizeSlice (Array (UScalar ty) 256#usize)) each c
    let out1 ← poly.eight.put P.I out c a
    ok (cont (iter1, out1))
def powers_loop (P : Parts Self ty) (iter : Span) (each : alloc.vec.Vec (Array (UScalar ty) 256#usize)) (out : Array (Ln ty) 256#usize) :
    Result (Array (Ln ty) 256#usize) := do
  loop (fun (iter1, out1) => powers_loop.body P each iter1 out1) (iter, out)
def powers (P : Parts Self ty) : Result (Array (Ln ty) 256#usize) := do
  let s ← seed_engine.small.Small.of 16#usize
  let each ← poly.powers P.I s P.bits
  powers_loop P ⟨0#usize, 8#usize⟩ each P.none
def write (P : Parts Self ty) (plane : Slice (UScalar ty)) (pos : Usize) (a : Array (UScalar ty) 256#usize) : Result (Slice (UScalar ty)) := do
  let s ← lift (Array.to_slice a)
  P.H.BaseInst.add_lanes plane pos s 0#usize 256#usize
def read (P : Parts Self ty) (plane : Slice (UScalar ty)) (pos : Usize) : Result (Array (UScalar ty) 256#usize) := do
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut P.zero)
  let i ← pos + 256#usize
  let s1 ← core.slice.index.Slice.index (SliceIndexRangeUsizeSlice (UScalar ty)) plane ⟨pos, i⟩
  let s2 ← core.slice.Slice.copy_from_slice P.I.coremarkerCopyInst s s1
  ok (to_slice_mut_back s2)
def is_node (P : Parts Self ty) (a : Array (UScalar ty) 256#usize) : Result Bool := do
  let k ← poly.low P.I a
  checkBit.is_node k
def node_loop.body (P : Parts Self ty) (m : Usize) (iter : Span) (out : Array (UScalar ty) 256#usize) :
    Result (ControlFlow (Span × (Array (UScalar ty) 256#usize)) (Array (UScalar ty) 256#usize)) := do
  let (o, iter1) ← nextOf iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast ty m)
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& P.one)
    let a ← Array.update out i i3
    ok (cont (iter1, a))
def node_loop (P : Parts Self ty) (iter : Span) (m : Usize) (out : Array (UScalar ty) 256#usize) : Result (Array (UScalar ty) 256#usize) := do
  loop (fun (iter1, out1) => node_loop.body P m iter1 out1) (iter, out)
def node (P : Parts Self ty) (m : Usize) : Result (Array (UScalar ty) 256#usize) := do
  node_loop P ⟨0#usize, 4#usize⟩ m P.zero
def draw_one (P : Parts Self ty) (s : mldsa.keccak.Stream) : Result ((Array (UScalar ty) 256#usize) × mldsa.keccak.Stream) := do
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut P.zero)
  let i ← base.Ring.bits P.ring
  let (s2, s3) ← P.H.BaseInst.draw s s1 256#usize i
  let out := to_slice_mut_back s3
  ok (out, s2)
def invert (P : Parts Self ty) (a : Array (UScalar ty) 256#usize) : Result (Array (UScalar ty) 256#usize) := do
  poly.inverse P.I a P.bits
def add_value (P : Parts Self ty) (acc : Array (UScalar ty) 256#usize) (a : Array (UScalar ty) 256#usize) (s : U64) :
    Result (Array (UScalar ty) 256#usize) := do
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut acc)
  let i ← P.I.of s
  let s2 ← poly.add_scaled P.I s1 a i
  ok (to_slice_mut_back s2)
def times (P : Parts Self ty) (a : Array (UScalar ty) 256#usize) (b : Array (UScalar ty) 256#usize) : Result (Array (UScalar ty) 256#usize) := do
  poly.times P.I a b
def plus (P : Parts Self ty) (a : Array (UScalar ty) 256#usize) (b : Array (UScalar ty) 256#usize) : Result (Array (UScalar ty) 256#usize) := do
  poly.plus P.I a b
def room (P : Parts Self ty) : Result (check.ring.Scratch (UScalar ty)) := do
  let r ← poly.eight.Room.new P.I
  ok { room := r, left := P.none, right := P.none }
end Form

/-- The instance of the trait Check. -/
@[reducible] def power (P : Parts Self ty) : check.ring.Check Self (Array (UScalar ty) 256#usize) (Array (Ln ty) 256#usize)
    (alloc.vec.Vec (Array (Ln ty) 512#usize)) (alloc.vec.Vec (Ln ty)) (alloc.vec.Vec (Ln ty)) (check.ring.Scratch (UScalar ty)) (UScalar ty) where
  ZERO := ok P.zero
  NONE := ok P.none
  baseHeldInst := P.H
  SingleInst := check.ring.Single.Blanket (Array.Insts.CoreMarkerCopy 256#usize P.I.coremarkerCopyInst)
    (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket P.I.zeroizeDefaultIsZeroesInst))
  TensorInst := check.ring.Tensor.Blanket (Array.Insts.CoreMarkerCopy 256#usize (Lanes.Insts.CoreMarkerCopy P.I.coremarkerCopyInst))
    (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket (Lanes.Insts.ZeroizeDefaultIsZeroes P.I)))
  SummedInst := check.ring.Summed.Blanket (alloc.vec.Vec.Insts.ZeroizeZeroize
    (Array.Insts.ZeroizeZeroize 512#usize (zeroize.Zeroize.Blanket (Lanes.Insts.ZeroizeDefaultIsZeroes P.I))))
  GroupedInst := check.ring.Grouped.Blanket (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket (Lanes.Insts.ZeroizeDefaultIsZeroes P.I)))
  TurnedInst := check.ring.Turned.Blanket (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket (Lanes.Insts.ZeroizeDefaultIsZeroes P.I)))
  room := Form.room P
  plus := Form.plus P
  times := Form.times P
  add_value := Form.add_value P
  invert := Form.invert P
  draw_one := Form.draw_one P
  node := Form.node P
  is_node := Form.is_node P
  read := Form.read P
  write := Form.write P
  powers := Form.powers P
  lane := Form.lane P
  set_lane := Form.set_lane P
  add_to := Form.add_to P
  shift := Form.shift P
  sum := Form.sum P
  add_lanewise := Form.add_lanewise P
  add_scaled_by := Form.add_scaled_by P
  take := Form.take P
  total := Form.total P
  add_outer := Form.add_outer P
  group := Form.group P
  whole := Form.whole P
  point := Form.point P
  turns := Form.turns P
  product := Form.product P
  add_group := Form.add_group P
  run := Form.run P
  add_run := Form.add_run P
  run_at := Form.run_at P

def partsSmall : Parts base.Small .U32 := ⟨onSmall, U32.Insts.Large_enginePolyWord, base.Small.Insts.Large_engineBaseBaseU32.RING, 32#usize, 1#u32,
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.ZERO,
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32.NONE⟩
def partsWide : Parts base.Wide .U64 := ⟨onWide, U64.Insts.Large_enginePolyWord, base.Wide.Insts.Large_engineBaseBaseU64.RING, 64#usize, 1#u64,
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.ZERO,
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64.NONE⟩
theorem small_eq : checkSmall = power partsSmall := rfl
open base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64 in
theorem wide_eq : checkWide = power partsWide := by
  have a : add_run_loop0.body = Form.add_run_loop0.body partsWide := by
    funext p it ws
    simp only [add_run_loop0.body, Form.add_run_loop0.body, partsWide, U64.Insts.Large_enginePolyWord.of, bind_tc_ok]
    rfl
  have b : point_loop.body = Form.point_loop.body partsWide := by
    funext x t it out
    simp only [point_loop.body, Form.point_loop.body, partsWide, U64.Insts.Large_enginePolyWord.wide, bind_tc_ok]
    rfl
  have c : add_value = Form.add_value partsWide := by
    funext t x s
    simp only [add_value, Form.add_value, partsWide, U64.Insts.Large_enginePolyWord.of, bind_tc_ok]
  have a' : add_run = Form.add_run partsWide := by
    unfold add_run add_run_loop0 Form.add_run Form.add_run_loop0
    rw [a]; rfl
  have b' : point = Form.point partsWide := by
    unfold point point_loop Form.point Form.point_loop
    rw [b]
  unfold checkWide base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64 power
  rw [a', b', c]; rfl

end Refine.LargeEngine.Power
