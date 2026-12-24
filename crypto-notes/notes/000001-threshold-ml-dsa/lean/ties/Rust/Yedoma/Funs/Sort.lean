-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
import Rust.Yedoma.Funs.Gates
import Rust.Yedoma.Funs.Profile
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::sort::BLOCK]
    Source: 'yedoma/src/sort.rs' -/
@[global_simps, irreducible] def _root_.yedoma.sort.BLOCK : Std.Usize := 8#usize

/-- [yedoma::sort::position]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.position_loop.body
  (a : Array Std.Usize 5#usize) (iter : core.ops.range.Range Std.Usize)
  (rest : Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rest, out))
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← out * i1
    let i3 ← Array.index_usize a i
    let i4 ← rest % i3
    let out1 ← i2 + i4
    let i5 ← Array.index_usize a i
    let rest1 ← rest / i5
    ok (cont (iter1, rest1, out1))

/-- [yedoma::sort::position]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.position_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 5#usize)
  (rest : Std.Usize) (out : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, rest1, out1) => sort.position_loop.body a iter1 rest1 out1)
    (iter, rest, out)

/-- [yedoma::sort::position]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.position
  (shape : profile.Shape) (block : Std.Usize) : Result Std.Usize := do
  let (rest, out) ←
    sort.position_loop { start := 0#usize, «end» := shape.levels } shape.fans
      block 0#usize
  let i ← shape.places / sort.BLOCK
  let i1 ← Array.index_usize shape.fans shape.levels
  let i2 ← i / i1
  let i3 ← rest * i2
  i3 + out

/-- [yedoma::sort::lane]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.lane
  (shape : profile.Shape) (count1 : Std.Usize) (n : Std.Usize) (a : Std.Usize)
  :
  Result Std.Usize
  := do
  let i ← n % sort.BLOCK
  let i1 ← shape.places / sort.BLOCK
  let i2 ← i * i1
  let i3 ← n / sort.BLOCK
  let i4 ← sort.position shape i3
  let i5 ← i2 + i4
  let i6 ← i5 * count1
  i6 + a

/-- [yedoma::sort::{impl core::clone::Clone for yedoma::sort::Counts<W>}::clone]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.Counts.Insts.CoreCloneClone.clone
  {W : Type} (corecloneCloneInst : core.clone.Clone W) (self : sort.Counts W) :
  Result (sort.Counts W)
  := do
  let t ← corecloneCloneInst.clone self.wire
  let i ← lift (core.clone.impls.CloneUsize.clone self.outer)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.start)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.stride)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.len)
  ok { wire := t, outer := i, start := i1, stride := i2, len := i3 }

/-- Trait implementation: [yedoma::sort::{impl core::clone::Clone for yedoma::sort::Counts<W>}]
    Source: 'yedoma/src/sort.rs' -/
@[reducible]
def _root_.yedoma.sort.Counts.Insts.CoreCloneClone {W : Type} (corecloneCloneInst :
  core.clone.Clone W) : core.clone.Clone (sort.Counts W) := {
  clone := sort.Counts.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [yedoma::sort::{impl core::marker::Copy for yedoma::sort::Counts<W>}]
    Source: 'yedoma/src/sort.rs' -/
@[reducible]
def _root_.yedoma.sort.Counts.Insts.CoreMarkerCopy {W : Type} (coremarkerCopyInst :
  core.marker.Copy W) : core.marker.Copy (sort.Counts W) := {
  cloneInst := sort.Counts.Insts.CoreCloneClone coremarkerCopyInst.cloneInst
}

/-- [yedoma::sort::{yedoma::sort::Counts<W>}::whole]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.Counts.whole
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (wire : W)
  (outer : Std.Usize) (len : Std.Usize) :
  Result (sort.Counts W)
  := do
  ok { wire, outer, start := 0#usize, stride := 1#usize, len }

/-- [yedoma::sort::{yedoma::sort::Counts<W>}::child]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.Counts.child
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (self : sort.Counts W)
  (m : Std.Usize) (k : Std.Usize) :
  Result (sort.Counts W)
  := do
  let outer ← self.outer / m
  let i ← self.start * m
  let start ← i + k
  let stride ← self.stride * m
  ok { self with outer, start, stride }

/-- [yedoma::sort::{yedoma::sort::Counts<W>}::entry]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.Counts.entry
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (self : sort.Counts W)
  (k : Std.Usize) («from» : Std.Usize) (zeros : W) :
  Result (W × Std.Usize × Std.Usize)
  := do
  if k < self.len
  then
    let i ← k * self.stride
    let i1 ← self.start + i
    let i2 ← i1 * self.outer
    let i3 ← i2 + «from»
    let i4 ← self.outer - «from»
    ok (self.wire, i3, i4)
  else let i ← self.outer - «from»
       ok (zeros, 0#usize, i)

/-- [yedoma::sort::lesser]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.lesser (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if a < b
  then ok a
  else ok b

/-- [yedoma::sort::sided]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.sided
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (a : sort.Counts Clause0_Wire) (b : sort.Counts Clause0_Wire)
  (cap : Std.Usize) :
  Result ((sort.Counts Clause0_Wire) × C)
  := do
  let i ← a.len + b.len
  let i1 ← i - 2#usize
  let i2 ← sort.lesser cap i1
  let cols ← i2 + 1#usize
  let step ← lift (UScalar.hcast .Isize b.stride)
  let i3 ← lift (UScalar.hcast .Isize a.start)
  let i4 ← lift (UScalar.hcast .Isize a.stride)
  let i5 ← lift (UScalar.hcast .Isize b.start)
  let i6 ← -. step
  let i7 ← sort.lesser a.len cols
  let (t, c1) ←
    gatesGatesInst.dot c
      { wire := a.wire, start := i3, row := 0#isize, step := i4 }
      { wire := b.wire, start := i5, row := step, step := i6 }
      { outer := a.outer, rows := 1#usize, cols, inner := i7 }
  let c2 ← sort.Counts.whole gatesGatesInst.coremarkerCopyInst t a.outer cols
  ok (c2, c1)

/-- [yedoma::sort::convolve]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.convolve
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (a : sort.Counts Clause0_Wire) (b : sort.Counts Clause0_Wire)
  (cap : Std.Usize) :
  Result ((sort.Counts Clause0_Wire) × C)
  := do
  if a.len <= b.len
  then sort.sided gatesGatesInst c a b cap
  else sort.sided gatesGatesInst c b a cap

/-- [yedoma::sort::cut]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.cut
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (w : Clause0_Wire)
  (i : Std.Usize) (len : Std.Usize) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let i1 ← i * len
  let s ← lift (Array.to_slice (Array.make 1#usize [ (w, i1, len) ]))
  let (t, c1) ← gatesGatesInst.concat c s
  ok (gates.Bit.Is t, c1)

/-- [yedoma::sort::join]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.join_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (list : Slice (gates.Bit Clause0_Wire)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (parts : alloc.vec.Vec (Clause0_Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (Clause0_Wire × Std.Usize × Std.Usize))) (C × (alloc.vec.Vec (Clause0_Wire
    × Std.Usize × Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, parts))
  | some i =>
    let b ← Slice.index_usize list i
    let (t, c1) ← gates.wire gatesGatesInst c b len
    let parts1 ← alloc.vec.Vec.push parts (t, 0#usize, len)
    ok (cont (iter1, c1, parts1))

/-- [yedoma::sort::join]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.join_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) (len : Std.Usize)
  (parts : alloc.vec.Vec (Clause0_Wire × Std.Usize × Std.Usize)) :
  Result (C × (alloc.vec.Vec (Clause0_Wire × Std.Usize × Std.Usize)))
  := do
  loop
    (fun (iter1, c1, parts1) => sort.join_loop.body gatesGatesInst list len
      iter1 c1 parts1)
    (iter, c, parts)

/-- [yedoma::sort::join]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.join
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) (len : Std.Usize) :
  Result (Clause0_Wire × C)
  := do
  let i := Slice.len list
  let parts :=
    alloc.vec.Vec.with_capacity (Clause0_Wire × Std.Usize × Std.Usize) i
  let i1 := Slice.len list
  let (c1, parts1) ←
    sort.join_loop gatesGatesInst { start := 0#usize, «end» := i1 } c list len
      parts
  let s := alloc.vec.Vec.deref parts1
  gatesGatesInst.concat c1 s

/-- [yedoma::sort::sums]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.sums_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (list : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) (sum : gates.Bit Clause0_Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)) × (gates.Bit Clause0_Wire)) ((alloc.vec.Vec
    (gates.Bit Clause0_Wire)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let b ← Slice.index_usize list i
    let s ← lift (Array.to_slice (Array.make 2#usize [ sum, b ]))
    let (sum1, c1) ← gates.xor gatesGatesInst c s
    let out1 ← alloc.vec.Vec.push out sum1
    ok (cont (iter1, c1, out1, sum1))

/-- [yedoma::sort::sums]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.sums_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (list : Slice (gates.Bit Clause0_Wire))
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) (sum : gates.Bit Clause0_Wire)
  :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  loop
    (fun (iter1, c1, out1, sum1) => sort.sums_loop.body gatesGatesInst list
      iter1 c1 out1 sum1)
    (iter, c, out, sum)

/-- [yedoma::sort::sums]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.sums
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let i := Slice.len list
  let out := alloc.vec.Vec.with_capacity (gates.Bit Clause0_Wire) i
  let i1 := Slice.len list
  sort.sums_loop gatesGatesInst { start := 0#usize, «end» := i1 } c list out
    gates.Bit.Zero

/-- [yedoma::sort::lower]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.lower_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (Slice (gates.Bit
    Clause0_Wire))) (C × (Slice (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, list))
  | some k =>
    let i ← lift (k &&& step)
    if i = 0#usize
    then
      let b ← Slice.index_usize list k
      let i1 ← k + step
      let b1 ← Slice.index_usize list i1
      let s ← lift (Array.to_slice (Array.make 2#usize [ b, b1 ]))
      let (b2, c1) ← gates.xor gatesGatesInst c s
      let s1 ← Slice.update list k b2
      ok (cont (iter1, c1, s1))
    else ok (cont (iter1, c, list))

/-- [yedoma::sort::lower]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.lower_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) (step : Std.Usize) :
  Result (C × (Slice (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, list1) => sort.lower_loop.body gatesGatesInst step iter1
      c1 list1)
    (iter, c, list)

/-- [yedoma::sort::lower]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.lower
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (list : Slice (gates.Bit Clause0_Wire)) (step : Std.Usize) :
  Result (C × (Slice (gates.Bit Clause0_Wire)))
  := do
  let i := Slice.len list
  let i1 ← i - step
  sort.lower_loop gatesGatesInst { start := 0#usize, «end» := i1 } c list step

/-- [yedoma::sort::hot]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.hot_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (e : Slice (gates.Bit Clause0_Wire)) (c : C)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) (step : Std.Usize) :
  Result (ControlFlow (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)) ×
    Std.Usize) ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C))
  := do
  let i := Slice.len e
  if step < i
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (c1, s1) ← sort.lower gatesGatesInst c s step
    let step1 ← step * 2#usize
    let out1 := deref_mut_back s1
    ok (cont (c1, out1, step1))
  else ok (done (out, c))

/-- [yedoma::sort::hot]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.hot_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (e : Slice (gates.Bit Clause0_Wire))
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) (step : Std.Usize) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  loop
    (fun (c1, out1, step1) => sort.hot_loop.body gatesGatesInst e c1 out1
      step1)
    (c, out, step)

/-- [yedoma::sort::hot]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.hot
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (e : Slice (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let out ←
    alloc.slice.Slice.to_vec (gates.Bit.Insts.CoreCloneClone
      gatesGatesInst.coremarkerCopyInst.cloneInst) e
  sort.hot_loop gatesGatesInst c e out 1#usize

/-- [yedoma::sort::above]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.above_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let i1 := alloc.vec.Vec.len out
    let i2 ← i1 - 1#usize
    let k ← i2 - i
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) out k
    let i3 ← k + 1#usize
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) out i3
    let s ← lift (Array.to_slice (Array.make 2#usize [ b, b1 ]))
    let (b2, c1) ← gates.xor gatesGatesInst c s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) out k
    let out1 := index_mut_back b2
    ok (cont (iter1, c1, out1))

/-- [yedoma::sort::above]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.above_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => sort.above_loop.body gatesGatesInst iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::sort::above]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.above
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (counts : Slice (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (gates.Bit Clause0_Wire))
      counts { start := 1#usize }
  let out ←
    alloc.slice.Slice.to_vec (gates.Bit.Insts.CoreCloneClone
      gatesGatesInst.coremarkerCopyInst.cloneInst) s
  let i := alloc.vec.Vec.len out
  sort.above_loop gatesGatesInst { start := 1#usize, «end» := i } c out

/-- [yedoma::sort::pairs_at]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.pairs_at_loop.body
  {W : Type} (a : Slice (gates.Bit W)) (b : Slice (gates.Bit W))
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((gates.Bit W) × (gates.Bit W))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((gates.Bit W) × (gates.Bit W)))) (alloc.vec.Vec ((gates.Bit W) ×
    (gates.Bit W))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    if i <= s
    then
      let i1 ← s - i
      let i2 := Slice.len b
      if i1 < i2
      then
        let b1 ← Slice.index_usize a i
        let i3 ← s - i
        let b2 ← Slice.index_usize b i3
        let out1 ← alloc.vec.Vec.push out (b1, b2)
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [yedoma::sort::pairs_at]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.pairs_at_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize) (a : Slice (gates.Bit W))
  (b : Slice (gates.Bit W)) (s : Std.Usize)
  (out : alloc.vec.Vec ((gates.Bit W) × (gates.Bit W))) :
  Result (alloc.vec.Vec ((gates.Bit W) × (gates.Bit W)))
  := do
  loop
    (fun (iter1, out1) => sort.pairs_at_loop.body a b s iter1 out1)
    (iter, out)

/-- [yedoma::sort::pairs_at]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.pairs_at
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (a : Slice (gates.Bit W)) (b : Slice (gates.Bit W)) (s : Std.Usize) :
  Result (alloc.vec.Vec ((gates.Bit W) × (gates.Bit W)))
  := do
  let i := Slice.len a
  sort.pairs_at_loop { start := 0#usize, «end» := i } a b s (alloc.vec.Vec.new
    ((gates.Bit W) × (gates.Bit W)))

/-- [yedoma::sort::both]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.both_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (a : Slice (gates.Bit Clause0_Wire)) (b : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some s =>
    let v ← sort.pairs_at gatesGatesInst.coremarkerCopyInst a b s
    let s1 := alloc.vec.Vec.deref v
    let s2 ← lift (Array.to_slice (Std.Array.empty (gates.Bit Clause0_Wire)))
    let (b1, c1) ← gates.place gatesGatesInst c s1 s2
    let out1 ← alloc.vec.Vec.push out b1
    ok (cont (iter1, c1, out1))

/-- [yedoma::sort::both]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.both_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (a : Slice (gates.Bit Clause0_Wire)) (b : Slice (gates.Bit Clause0_Wire))
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => sort.both_loop.body gatesGatesInst a b iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::sort::both]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.both
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (a : Slice (gates.Bit Clause0_Wire)) (b : Slice (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let i3 ← i2 - 1#usize
  sort.both_loop gatesGatesInst { start := 0#usize, «end» := i3 } c a b
    (alloc.vec.Vec.new (gates.Bit Clause0_Wire))

/-- [yedoma::sort::cuts]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.cuts_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (w : Clause0_Wire)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let (b, c1) ← sort.cut gatesGatesInst c w i len
    let out1 ← alloc.vec.Vec.push out b
    ok (cont (iter1, c1, out1))

/-- [yedoma::sort::cuts]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.cuts_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (w : Clause0_Wire)
  (len : Std.Usize) (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => sort.cuts_loop.body gatesGatesInst w len iter1 c1
      out1)
    (iter, c, out)

/-- [yedoma::sort::cuts]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.cuts
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (w : Clause0_Wire)
  (count1 : Std.Usize) (len : Std.Usize) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let out := alloc.vec.Vec.with_capacity (gates.Bit Clause0_Wire) count1
  sort.cuts_loop gatesGatesInst { start := 0#usize, «end» := count1 } c w len
    out

/-- [yedoma::sort::blocks]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.blocks_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (digits : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (e : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, e))
  | some r =>
    let i ← core.num.Usize.ilog2 r
    let i1 ← lift (UScalar.cast .Usize i)
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) digits i1
    let i2 ← 1#usize <<< i1
    let i3 ← r - i2
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
        Clause0_Wire)) e i3
    let (next, c1) ← gates.mul gatesGatesInst c b b1
    let e1 ← alloc.vec.Vec.push e next
    ok (cont (iter1, c1, e1))

/-- [yedoma::sort::blocks]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.blocks_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (e : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (digits : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, e1) => sort.blocks_loop.body gatesGatesInst digits iter1
      c1 e1)
    (iter, c, e)

/-- [yedoma::sort::blocks]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.blocks
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (flags : Clause0_Wire)
  (lanes : Std.Usize) (cap : Std.Usize) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let (column, c1) ← sort.cuts gatesGatesInst c flags sort.BLOCK lanes
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ gates.Bit.One ] : Array
      (gates.Bit Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s ← lift (Array.to_slice (Array.make 1#usize [ column ]))
  let ((digits, _), c2) ←
    gates.add gatesGatesInst c1 s 4#usize gates.Top.Joined
  let i ← sort.BLOCK + 1#usize
  let (c3, e) ←
    sort.blocks_loop gatesGatesInst { start := 1#usize, «end» := i } c2 ret
      digits
  let s1 := alloc.vec.Vec.deref e
  let (out, c4) ← sort.hot gatesGatesInst c3 s1
  let i1 ← cap + 1#usize
  let out1 ← alloc.vec.Vec.truncate Global out i1
  ok (out1, c4)

/-- [yedoma::sort::prefixes]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.prefixes_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (children : Slice (sort.Counts Clause0_Wire)) (caps : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (sort.Counts Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (sort.Counts Clause0_Wire))) ((alloc.vec.Vec (sort.Counts Clause0_Wire)) ×
    C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some k =>
    let i ← k - 1#usize
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (sort.Counts
        Clause0_Wire)) out i
    let c2 ← Slice.index_usize children k
    let i1 ← Slice.index_usize caps k
    let (next, c3) ← sort.convolve gatesGatesInst c c1 c2 i1
    let out1 ← alloc.vec.Vec.push out next
    ok (cont (iter1, c3, out1))

/-- [yedoma::sort::prefixes]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.prefixes_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (children : Slice (sort.Counts Clause0_Wire)) (caps : Slice Std.Usize)
  (out : alloc.vec.Vec (sort.Counts Clause0_Wire)) :
  Result ((alloc.vec.Vec (sort.Counts Clause0_Wire)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => sort.prefixes_loop.body gatesGatesInst children
      caps iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::sort::prefixes]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.prefixes
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (children : Slice (sort.Counts Clause0_Wire)) (caps : Slice Std.Usize) :
  Result ((alloc.vec.Vec (sort.Counts Clause0_Wire)) × C)
  := do
  let c1 ← Slice.index_usize children 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ c1 ] : Array (sort.Counts
      Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len children
  sort.prefixes_loop gatesGatesInst { start := 1#usize, «end» := i } c children
    caps ret

/-- [yedoma::sort::children]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.children_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (nodes : sort.Counts W)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (sort.Counts W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (sort.Counts W))) (alloc.vec.Vec (sort.Counts W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let c ← sort.Counts.child coremarkerCopyInst nodes m k
    let out1 ← alloc.vec.Vec.push out c
    ok (cont (iter1, out1))

/-- [yedoma::sort::children]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.children_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize) (nodes : sort.Counts W)
  (m : Std.Usize) (out : alloc.vec.Vec (sort.Counts W)) :
  Result (alloc.vec.Vec (sort.Counts W))
  := do
  loop
    (fun (iter1, out1) => sort.children_loop.body coremarkerCopyInst nodes m
      iter1 out1)
    (iter, out)

/-- [yedoma::sort::children]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.children
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (nodes : sort.Counts W)
  (m : Std.Usize) :
  Result (alloc.vec.Vec (sort.Counts W))
  := do
  let out := alloc.vec.Vec.with_capacity (sort.Counts W) m
  sort.children_loop coremarkerCopyInst { start := 0#usize, «end» := m } nodes
    m out

/-- [yedoma::sort::upward]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.upward_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (a : Array Std.Usize 5#usize)
  (a1 : Array Std.Usize 5#usize) (iter : core.ops.range.Range Std.Usize)
  (c : C) (nodes : sort.Counts Clause0_Wire)
  (out : alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (sort.Counts
    Clause0_Wire) × (alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire))))
    (C × (sort.Counts Clause0_Wire) × (alloc.vec.Vec (alloc.vec.Vec
    (sort.Counts Clause0_Wire)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, nodes, out))
  | some i =>
    let m ← Array.index_usize a i
    let v ← sort.children gatesGatesInst.coremarkerCopyInst nodes m
    let s := alloc.vec.Vec.deref v
    let i1 ← i + 1#usize
    let i2 ← Array.index_usize a1 i1
    let v1 ← alloc.vec.from_elem core.clone.CloneUsize i2 m
    let s1 := alloc.vec.Vec.deref v1
    let (sums, c1) ← sort.prefixes gatesGatesInst c s s1
    let i3 ← m - 1#usize
    let nodes1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (sort.Counts
        Clause0_Wire)) sums i3
    let out1 ← alloc.vec.Vec.push out sums
    ok (cont (iter1, c1, nodes1, out1))

/-- [yedoma::sort::upward]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.upward_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (a : Array Std.Usize 5#usize)
  (a1 : Array Std.Usize 5#usize) (nodes : sort.Counts Clause0_Wire)
  (out : alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire))) :
  Result (C × (sort.Counts Clause0_Wire) × (alloc.vec.Vec (alloc.vec.Vec
    (sort.Counts Clause0_Wire))))
  := do
  loop
    (fun (iter1, c1, nodes1, out1) => sort.upward_loop.body gatesGatesInst a a1
      iter1 c1 nodes1 out1)
    (iter, c, nodes, out)

/-- [yedoma::sort::upward]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.upward
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (shape : profile.Shape)
  (blocks : sort.Counts Clause0_Wire) :
  Result (((alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire))) ×
    (sort.Counts Clause0_Wire)) × C)
  := do
  let (c1, nodes, out) ←
    sort.upward_loop gatesGatesInst { start := 0#usize, «end» := shape.levels }
      c shape.fans shape.caps blocks (alloc.vec.Vec.new (alloc.vec.Vec
      (sort.Counts Clause0_Wire)))
  ok ((out, nodes), c1)

/-- [yedoma::sort::shifted]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.shifted
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (node : sort.Counts Clause0_Wire) (before : sort.Counts Clause0_Wire)
  (cap : Std.Usize) (first : Bool) :
  Result ((sort.Counts Clause0_Wire) × C)
  := do
  if first
  then ok (before, c)
  else sort.convolve gatesGatesInst c node before cap

/-- [yedoma::sort::entry_of_each]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.entry_of_each_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (counts : Slice (sort.Counts W)) (e : Std.Usize) (zeros : W)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (W ×
    Std.Usize × Std.Usize))) (alloc.vec.Vec (W × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let c ← Slice.index_usize counts k
    let t ← sort.Counts.entry coremarkerCopyInst c e 0#usize zeros
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [yedoma::sort::entry_of_each]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.entry_of_each_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize))
  (counts : Slice (sort.Counts W)) (e : Std.Usize) (zeros : W) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sort.entry_of_each_loop.body coremarkerCopyInst
      counts e zeros iter1 out1)
    (iter, out)

/-- [yedoma::sort::entry_of_each]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.entry_of_each
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize))
  (counts : Slice (sort.Counts W)) (e : Std.Usize) (zeros : W) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  let i := Slice.len counts
  sort.entry_of_each_loop coremarkerCopyInst { start := 0#usize, «end» := i }
    out counts e zeros

/-- [yedoma::sort::entries]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.entries_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (counts : Slice (sort.Counts W)) (zeros : W)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (W ×
    Std.Usize × Std.Usize))) (alloc.vec.Vec (W × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let out1 ← sort.entry_of_each coremarkerCopyInst out counts e zeros
    ok (cont (iter1, out1))

/-- [yedoma::sort::entries]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.entries_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize) (counts : Slice (sort.Counts W))
  (zeros : W) (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sort.entries_loop.body coremarkerCopyInst counts
      zeros iter1 out1)
    (iter, out)

/-- [yedoma::sort::entries]:
    Source: 'yedoma/src/sort.rs' -/
@[reducible]
def _root_.yedoma.sort.entries
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (counts : Slice (sort.Counts W)) (len : Std.Usize) (zeros : W) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  sort.entries_loop coremarkerCopyInst { start := 0#usize, «end» := len }
    counts zeros (alloc.vec.Vec.new (W × Std.Usize × Std.Usize))

/-- [yedoma::sort::spread]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.spread_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (nodes : sort.Counts Clause0_Wire)
  (sums : Slice (sort.Counts Clause0_Wire)) (cap : Std.Usize) (first : Bool)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (all : alloc.vec.Vec (sort.Counts Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (sort.Counts Clause0_Wire))) (C × (alloc.vec.Vec (sort.Counts
    Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, all))
  | some k =>
    let i ← k - 1#usize
    let c1 ← Slice.index_usize sums i
    let (c2, c3) ← sort.shifted gatesGatesInst c nodes c1 cap first
    let all1 ← alloc.vec.Vec.push all c2
    ok (cont (iter1, c3, all1))

/-- [yedoma::sort::spread]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.spread_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (nodes : sort.Counts Clause0_Wire) (sums : Slice (sort.Counts Clause0_Wire))
  (cap : Std.Usize) (first : Bool)
  (all : alloc.vec.Vec (sort.Counts Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (sort.Counts Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, all1) => sort.spread_loop.body gatesGatesInst nodes sums
      cap first iter1 c1 all1)
    (iter, c, all)

/-- [yedoma::sort::spread]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.spread
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (nodes : sort.Counts Clause0_Wire) (sums : Slice (sort.Counts Clause0_Wire))
  (cap : Std.Usize) (first : Bool) (zeros : Clause0_Wire) :
  Result ((sort.Counts Clause0_Wire) × C)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ nodes ] : Array (sort.Counts
      Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len sums
  let (c1, all) ←
    sort.spread_loop gatesGatesInst { start := 1#usize, «end» := i } c nodes
      sums cap first ret
  let i1 ← cap + 1#usize
  let i2 := alloc.vec.Vec.len all
  let i3 ← i2 - 1#usize
  let c2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (sort.Counts
      Clause0_Wire)) all i3
  let len ← sort.lesser i1 c2.len
  let s := alloc.vec.Vec.deref all
  let v ← sort.entries gatesGatesInst.coremarkerCopyInst s len zeros
  let s1 := alloc.vec.Vec.deref v
  let (t, c3) ← gatesGatesInst.concat c1 s1
  let i4 := Slice.len sums
  let i5 ← nodes.outer * i4
  let c4 ← sort.Counts.whole gatesGatesInst.coremarkerCopyInst t i5 len
  ok (c4, c3)

/-- [yedoma::sort::downward]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.downward_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (i : Std.Usize) (root : Std.Usize)
  (sums : Slice (alloc.vec.Vec (sort.Counts Clause0_Wire)))
  (zeros : Clause0_Wire) (cap : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (here : sort.Counts Clause0_Wire)
  (out : alloc.vec.Vec (sort.Counts Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (sort.Counts
    Clause0_Wire) × (alloc.vec.Vec (sort.Counts Clause0_Wire))) ((alloc.vec.Vec
    (sort.Counts Clause0_Wire)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some step =>
    let i1 ← i - 1#usize
    let i2 ← i1 - step
    let v ← Slice.index_usize sums i2
    let s := alloc.vec.Vec.deref v
    let i3 ← root + step
    let (here1, c1) ←
      sort.spread gatesGatesInst c here s cap (i3 = 0#usize) zeros
    let out1 ← alloc.vec.Vec.push out here1
    ok (cont (iter1, c1, here1, out1))

/-- [yedoma::sort::downward]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.downward_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (i : Std.Usize)
  (root : Std.Usize) (sums : Slice (alloc.vec.Vec (sort.Counts Clause0_Wire)))
  (zeros : Clause0_Wire) (cap : Std.Usize) (here : sort.Counts Clause0_Wire)
  (out : alloc.vec.Vec (sort.Counts Clause0_Wire)) :
  Result ((alloc.vec.Vec (sort.Counts Clause0_Wire)) × C)
  := do
  loop
    (fun (iter1, c1, here1, out1) => sort.downward_loop.body gatesGatesInst i
      root sums zeros cap iter1 c1 here1 out1)
    (iter, c, here, out)

/-- [yedoma::sort::downward]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.downward
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (shape : profile.Shape)
  (root : Std.Usize)
  (p : ((sort.Counts Clause0_Wire) × (sort.Counts Clause0_Wire)))
  (sums : Slice (alloc.vec.Vec (sort.Counts Clause0_Wire)))
  (zeros : Clause0_Wire) :
  Result ((alloc.vec.Vec (sort.Counts Clause0_Wire)) × C)
  := do
  let (start, «end») := p
  let i ← shape.slots - 1#usize
  let i1 ← Array.index_usize shape.prefixes root
  let cap ← sort.lesser i i1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ «end» ] : Array (sort.Counts
      Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  sort.downward_loop gatesGatesInst { start := 0#usize, «end» := shape.levels }
    c shape.levels root sums zeros cap start ret

/-- [yedoma::sort::lowest]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.lowest_loop.body
  {W : Type} (shape : profile.Shape)
  (ends : Slice (alloc.vec.Vec (sort.Counts W)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec (sort.Counts W))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (sort.Counts W))) (alloc.vec.Vec (sort.Counts W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some root =>
    let v ← Slice.index_usize ends root
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (sort.Counts
        W)) v shape.levels
    let out1 ← alloc.vec.Vec.push out c
    ok (cont (iter1, out1))

/-- [yedoma::sort::lowest]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.lowest_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize) (shape : profile.Shape)
  (ends : Slice (alloc.vec.Vec (sort.Counts W)))
  (out : alloc.vec.Vec (sort.Counts W)) :
  Result (alloc.vec.Vec (sort.Counts W))
  := do
  loop
    (fun (iter1, out1) => sort.lowest_loop.body shape ends iter1 out1)
    (iter, out)

/-- [yedoma::sort::lowest]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.lowest
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (shape : profile.Shape)
  (ends : Slice (alloc.vec.Vec (sort.Counts W))) :
  Result (alloc.vec.Vec (sort.Counts W))
  := do
  let i := Slice.len ends
  let out := alloc.vec.Vec.with_capacity (sort.Counts W) i
  let i1 := Slice.len ends
  sort.lowest_loop { start := 0#usize, «end» := i1 } shape ends out

/-- [yedoma::sort::next_under]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.next_under_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (i : Std.Usize)
  (a : Array Std.Usize 5#usize) (ends : Slice (sort.Counts W)) (e : Std.Usize)
  (zeros : W) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (W ×
    Std.Usize × Std.Usize))) (alloc.vec.Vec (W × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some step =>
    let i1 ← i - step
    let level ← Slice.index_usize ends i1
    let i2 ← Array.index_usize a step
    let i3 ← level.outer / i2
    let t ← sort.Counts.entry coremarkerCopyInst level e i3 zeros
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [yedoma::sort::next_under]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.next_under_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) (i : Std.Usize)
  (a : Array Std.Usize 5#usize) (ends : Slice (sort.Counts W)) (e : Std.Usize)
  (zeros : W) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sort.next_under_loop.body coremarkerCopyInst i a ends
      e zeros iter1 out1)
    (iter, out)

/-- [yedoma::sort::next_under]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.next_under
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) (shape : profile.Shape)
  (ends : Slice (sort.Counts W)) (e : Std.Usize) (zeros : W) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  let out1 ←
    sort.next_under_loop coremarkerCopyInst
      { start := 0#usize, «end» := shape.levels } out shape.levels shape.fans
      ends e zeros
  let c ← Slice.index_usize ends 0#usize
  let t ← sort.Counts.entry coremarkerCopyInst c e 0#usize zeros
  alloc.vec.Vec.push out1 t

/-- [yedoma::sort::next_of_all]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.next_of_all_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (shape : profile.Shape)
  (ends : Slice (alloc.vec.Vec (sort.Counts W))) (e : Std.Usize) (zeros : W)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (W ×
    Std.Usize × Std.Usize))) (alloc.vec.Vec (W × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some root =>
    let v ← Slice.index_usize ends root
    let s := alloc.vec.Vec.deref v
    let out1 ← sort.next_under coremarkerCopyInst out shape s e zeros
    ok (cont (iter1, out1))

/-- [yedoma::sort::next_of_all]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.next_of_all_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) (shape : profile.Shape)
  (ends : Slice (alloc.vec.Vec (sort.Counts W))) (e : Std.Usize) (zeros : W) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sort.next_of_all_loop.body coremarkerCopyInst shape
      ends e zeros iter1 out1)
    (iter, out)

/-- [yedoma::sort::next_of_all]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.next_of_all
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) (shape : profile.Shape)
  (ends : Slice (alloc.vec.Vec (sort.Counts W))) (e : Std.Usize) (zeros : W) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  let i := Slice.len ends
  sort.next_of_all_loop coremarkerCopyInst { start := 0#usize, «end» := i } out
    shape ends e zeros

/-- [yedoma::sort::next]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.next_loop.body
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (ends : Slice (alloc.vec.Vec (sort.Counts W)))
  (zeros : W) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (W ×
    Std.Usize × Std.Usize))) (alloc.vec.Vec (W × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let out1 ←
      sort.next_of_all coremarkerCopyInst out
        {
          places := i,
          slots := i1,
          inner := i2,
          outer := i3,
          levels := i4,
          fans := a,
          caps := a1,
          prefixes := a2
        } ends e zeros
    ok (cont (iter1, out1))

/-- [yedoma::sort::next]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.next_loop
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (ends : Slice (alloc.vec.Vec (sort.Counts W)))
  (zeros : W) (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sort.next_loop.body coremarkerCopyInst i i1 i2 i3 i4
      a a1 a2 ends zeros iter1 out1)
    (iter, out)

/-- [yedoma::sort::next]:
    Source: 'yedoma/src/sort.rs' -/
@[reducible]
def _root_.yedoma.sort.next
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (shape : profile.Shape)
  (ends : Slice (alloc.vec.Vec (sort.Counts W))) (zeros : W) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  sort.next_loop coremarkerCopyInst { start := 0#usize, «end» := shape.slots }
    shape.places shape.slots shape.inner shape.outer shape.levels shape.fans
    shape.caps shape.prefixes ends zeros (alloc.vec.Vec.new (W × Std.Usize ×
    Std.Usize))

/-- [yedoma::sort::offsets]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.offsets_loop0.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (t : Clause0_Wire) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (wide : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (below : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (sort.Counts
  Clause0_Wire)))) (totals : alloc.vec.Vec (sort.Counts Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire)))) ×
    (alloc.vec.Vec (sort.Counts Clause0_Wire))) (C × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire)))) ×
    (alloc.vec.Vec (sort.Counts Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, below, totals))
  | some root =>
    let c1 ←
      sort.Counts.child gatesGatesInst.coremarkerCopyInst
        { wire := t, outer := i5, start := i6, stride := i7, len := i8 } wide
        root
    let ((sums, total), c2) ←
      sort.upward gatesGatesInst c
        {
          places := i,
          slots := i1,
          inner := i2,
          outer := i3,
          levels := i4,
          fans := a,
          caps := a1,
          prefixes := a2
        } c1
    let below1 ← alloc.vec.Vec.push below sums
    let totals1 ← alloc.vec.Vec.push totals total
    ok (cont (iter1, c2, below1, totals1))

/-- [yedoma::sort::offsets]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.offsets_loop0
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (t : Clause0_Wire) (i5 : Std.Usize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (wide : Std.Usize)
  (below : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (sort.Counts
  Clause0_Wire)))) (totals : alloc.vec.Vec (sort.Counts Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (sort.Counts
    Clause0_Wire)))) × (alloc.vec.Vec (sort.Counts Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, below1, totals1) => sort.offsets_loop0.body gatesGatesInst
      i i1 i2 i3 i4 a a1 a2 t i5 i6 i7 i8 wide iter1 c1 below1 totals1)
    (iter, c, below, totals)

/-- [yedoma::sort::offsets]: loop body 1:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.offsets_loop1.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (zeros : Clause0_Wire)
  (below : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (sort.Counts
  Clause0_Wire)))) (first : alloc.vec.Vec (sort.Counts Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (ends : alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire)))
  (start : sort.Counts Clause0_Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec (sort.Counts Clause0_Wire))) × (sort.Counts Clause0_Wire))
    (C × (alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, ends))
  | some root =>
    let c1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (sort.Counts
        Clause0_Wire)) first root
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec (sort.Counts Clause0_Wire)))) below root
    let s := alloc.vec.Vec.deref v
    let (v1, c2) ←
      sort.downward gatesGatesInst c
        {
          places := i,
          slots := i1,
          inner := i2,
          outer := i3,
          levels := i4,
          fans := a,
          caps := a1,
          prefixes := a2
        } root (start, c1) s zeros
    let ends1 ← alloc.vec.Vec.push ends v1
    let start1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (sort.Counts
        Clause0_Wire)) first root
    ok (cont (iter1, c2, ends1, start1))

/-- [yedoma::sort::offsets]: loop 1:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.offsets_loop1
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (zeros : Clause0_Wire)
  (below : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (sort.Counts
  Clause0_Wire))))
  (ends : alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire)))
  (first : alloc.vec.Vec (sort.Counts Clause0_Wire))
  (start : sort.Counts Clause0_Wire) :
  Result (C × (alloc.vec.Vec (alloc.vec.Vec (sort.Counts Clause0_Wire))))
  := do
  loop
    (fun (iter1, c1, ends1, start1) => sort.offsets_loop1.body gatesGatesInst i
      i1 i2 i3 i4 a a1 a2 zeros below first iter1 c1 ends1 start1)
    (iter, c, ends, start)

/-- [yedoma::sort::offsets]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.offsets
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (shape : profile.Shape)
  (counts : sort.Counts Clause0_Wire) :
  Result (((sort.Counts Clause0_Wire) × Clause0_Wire × Clause0_Wire) × C)
  := do
  let wide ← Array.index_usize shape.fans shape.levels
  let (zeros, c1) ← gatesGatesInst.zeros c counts.outer
  let (c2, below, totals) ←
    sort.offsets_loop0 gatesGatesInst { start := 0#usize, «end» := wide } c1
      shape.places shape.slots shape.inner shape.outer shape.levels shape.fans
      shape.caps shape.prefixes counts.wire counts.outer counts.start
      counts.stride counts.len wide (alloc.vec.Vec.new (alloc.vec.Vec
      (alloc.vec.Vec (sort.Counts Clause0_Wire)))) (alloc.vec.Vec.new
      (sort.Counts Clause0_Wire))
  let s := alloc.vec.Vec.deref totals
  let s1 ← lift (Array.to_slice shape.prefixes)
  let (first, c3) ← sort.prefixes gatesGatesInst c2 s s1
  let c4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (sort.Counts
      Clause0_Wire)) totals 0#usize
  let (t, c5) ← gates.wire gatesGatesInst c3 gates.Bit.One c4.outer
  let start ←
    sort.Counts.whole gatesGatesInst.coremarkerCopyInst t c4.outer 1#usize
  let (c6, ends) ←
    sort.offsets_loop1 gatesGatesInst { start := 0#usize, «end» := wide } c5
      shape.places shape.slots shape.inner shape.outer shape.levels shape.fans
      shape.caps shape.prefixes zeros below (alloc.vec.Vec.new (alloc.vec.Vec
      (sort.Counts Clause0_Wire))) first start
  let s2 := alloc.vec.Vec.deref ends
  let v ← sort.lowest gatesGatesInst.coremarkerCopyInst shape s2
  let s3 := alloc.vec.Vec.deref v
  let v1 ← sort.entries gatesGatesInst.coremarkerCopyInst s3 shape.slots zeros
  let s4 := alloc.vec.Vec.deref v1
  let («from», c7) ← gatesGatesInst.concat c6 s4
  let s5 := alloc.vec.Vec.deref ends
  let v2 ← sort.next gatesGatesInst.coremarkerCopyInst shape s5 zeros
  let s6 := alloc.vec.Vec.deref v2
  let («to», c8) ← gatesGatesInst.concat c7 s6
  let i ← wide - 1#usize
  let c9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (sort.Counts
      Clause0_Wire)) first i
  let (t1, c10) ← gatesGatesInst.xor c8 «from» «to»
  ok ((c9, «from», t1), c10)

/-- [yedoma::sort::runs]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.runs_loop.body
  {W : Type} (w : W) (m : Std.Usize) (k : Std.Usize) (inner : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (W ×
    Std.Usize × Std.Usize))) (alloc.vec.Vec (W × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some o1 =>
    let i ← o1 * m
    let i1 ← i + k
    let i2 ← i1 * inner
    let out1 ← alloc.vec.Vec.push out (w, i2, inner)
    ok (cont (iter1, out1))

/-- [yedoma::sort::runs]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.runs_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize) (w : W) (m : Std.Usize)
  (k : Std.Usize) (inner : Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sort.runs_loop.body w m k inner iter1 out1)
    (iter, out)

/-- [yedoma::sort::runs]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.runs
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (w : W)
  (outer : Std.Usize) (m : Std.Usize) (k : Std.Usize) (inner : Std.Usize) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  let out := alloc.vec.Vec.with_capacity (W × Std.Usize × Std.Usize) outer
  sort.runs_loop { start := 0#usize, «end» := outer } w m k inner out

/-- [yedoma::sort::fold]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.fold_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (w : Clause0_Wire)
  (outer : Std.Usize) (m : Std.Usize) (mask : Std.Usize) (inner : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (list : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, list))
  | some k =>
    let i ← lift (k &&& mask)
    if i = mask
    then
      let v ← sort.runs gatesGatesInst.coremarkerCopyInst w outer m k inner
      let s := alloc.vec.Vec.deref v
      let (t, c1) ← gatesGatesInst.concat c s
      let list1 ← alloc.vec.Vec.push list (gates.Bit.Is t)
      ok (cont (iter1, c1, list1))
    else ok (cont (iter1, c, list))

/-- [yedoma::sort::fold]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.fold_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (w : Clause0_Wire)
  (outer : Std.Usize) (m : Std.Usize) (mask : Std.Usize) (inner : Std.Usize)
  (list : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, list1) => sort.fold_loop.body gatesGatesInst w outer m
      mask inner iter1 c1 list1)
    (iter, c, list)

/-- [yedoma::sort::fold]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.fold
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (w : Clause0_Wire)
  (outer : Std.Usize) (m : Std.Usize) (mask : Std.Usize) :
  Result (Clause0_Wire × C)
  := do
  let i ← gatesGatesInst.count c w
  let i1 ← outer * m
  let inner ← i / i1
  let (c1, list) ←
    sort.fold_loop gatesGatesInst { start := 0#usize, «end» := m } c w outer m
      mask inner (alloc.vec.Vec.new (gates.Bit Clause0_Wire))
  let s := alloc.vec.Vec.deref list
  let (sum, c2) ← gates.xor gatesGatesInst c1 s
  let i2 ← outer * inner
  gates.wire gatesGatesInst c2 sum i2

/-- [yedoma::sort::fold_from]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.fold_from_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (i : Std.Usize)
  (a : Array Std.Usize 5#usize) (iter : core.ops.range.Range Std.Usize) 
  (c : C) (w : Clause0_Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × Clause0_Wire)
    (Clause0_Wire × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, c))
  | some later =>
    let i1 ← Array.index_usize a later
    let (w1, c1) ← sort.fold gatesGatesInst c w i i1 0#usize
    ok (cont (iter1, c1, w1))

/-- [yedoma::sort::fold_from]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.fold_from_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (i : Std.Usize)
  (a : Array Std.Usize 5#usize) (w : Clause0_Wire) :
  Result (Clause0_Wire × C)
  := do
  loop
    (fun (iter1, c1, w1) => sort.fold_from_loop.body gatesGatesInst i a iter1
      c1 w1)
    (iter, c, w)

/-- [yedoma::sort::fold_from]:
    Source: 'yedoma/src/sort.rs' -/
@[reducible]
def _root_.yedoma.sort.fold_from
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (shape : profile.Shape)
  (w : Clause0_Wire) («from» : Std.Usize) :
  Result (Clause0_Wire × C)
  := do
  sort.fold_from_loop gatesGatesInst { start := «from», «end» := shape.levels }
    c shape.slots shape.fans w

/-- [yedoma::sort::level_bits]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.level_bits_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (rest : Clause0_Wire) (i5 : Std.Usize)
  (iter : core.ops.range.Range Std.U32) (c : C)
  (out : alloc.vec.Vec Clause0_Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × C × (alloc.vec.Vec
    Clause0_Wire)) (C × (alloc.vec.Vec Clause0_Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (c, out))
  | some bit =>
    let i6 ← Array.index_usize a i5
    let i7 ← 1#usize <<< bit
    let (w, c1) ← sort.fold gatesGatesInst c rest i1 i6 i7
    let i8 ← i5 + 1#usize
    let (t, c2) ←
      sort.fold_from gatesGatesInst c1
        {
          places := i,
          slots := i1,
          inner := i2,
          outer := i3,
          levels := i4,
          fans := a,
          caps := a1,
          prefixes := a2
        } w i8
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, c2, out1))

/-- [yedoma::sort::level_bits]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.level_bits_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.U32) (c : C) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (rest : Clause0_Wire) (i5 : Std.Usize)
  (out : alloc.vec.Vec Clause0_Wire) :
  Result (C × (alloc.vec.Vec Clause0_Wire))
  := do
  loop
    (fun (iter1, c1, out1) => sort.level_bits_loop.body gatesGatesInst i i1 i2
      i3 i4 a a1 a2 rest i5 iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::sort::level_bits]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.level_bits
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (shape : profile.Shape)
  (rest : Clause0_Wire) (i : Std.Usize) (out : alloc.vec.Vec Clause0_Wire) :
  Result (C × (alloc.vec.Vec Clause0_Wire))
  := do
  let i1 ← Array.index_usize shape.fans i
  let i2 ← core.num.Usize.ilog2 i1
  sort.level_bits_loop gatesGatesInst { start := 0#u32, «end» := i2 } c
    shape.places shape.slots shape.inner shape.outer shape.levels shape.fans
    shape.caps shape.prefixes rest i out

/-- [yedoma::sort::block_bits]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.block_bits_loop0.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (wide : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Wire) (rest : Clause0_Wire)
  (roots : Clause0_Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Wire) × Clause0_Wire × Clause0_Wire) (C × (alloc.vec.Vec
    Clause0_Wire) × Clause0_Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out, roots))
  | some i5 =>
    let (c1, out1) ←
      sort.level_bits gatesGatesInst c
        {
          places := i,
          slots := i1,
          inner := i2,
          outer := i3,
          levels := i4,
          fans := a,
          caps := a1,
          prefixes := a2
        } rest i5 out
    let i6 ← i5 + 1#usize
    let (c2, rest1) ←
      if i6 < i4
      then
        do
        let i7 ← Array.index_usize a i5
        let (rest2, c3) ← sort.fold gatesGatesInst c1 rest i1 i7 0#usize
        ok (c3, rest2)
      else ok (c1, rest)
    let i7 ← i1 * wide
    let i8 ← Array.index_usize a i5
    let (roots1, c3) ← sort.fold gatesGatesInst c2 roots i7 i8 0#usize
    ok (cont (iter1, c3, out1, rest1, roots1))

/-- [yedoma::sort::block_bits]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.block_bits_loop0
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.Usize 5#usize) (a1 : Array Std.Usize 5#usize)
  (a2 : Array Std.Usize 6#usize) (wide : Std.Usize)
  (out : alloc.vec.Vec Clause0_Wire) (rest : Clause0_Wire)
  (roots : Clause0_Wire) :
  Result (C × (alloc.vec.Vec Clause0_Wire) × Clause0_Wire)
  := do
  loop
    (fun (iter1, c1, out1, rest1, roots1) => sort.block_bits_loop0.body
      gatesGatesInst i i1 i2 i3 i4 a a1 a2 wide iter1 c1 out1 rest1 roots1)
    (iter, c, out, rest, roots)

/-- [yedoma::sort::block_bits]: loop body 1:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.block_bits_loop1.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (i : Std.Usize) (wide : Std.Usize)
  (roots : Clause0_Wire) (iter : core.ops.range.Range Std.U32) (c : C)
  (out : alloc.vec.Vec Clause0_Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × C × (alloc.vec.Vec
    Clause0_Wire)) ((alloc.vec.Vec Clause0_Wire) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (out, c))
  | some bit =>
    let i1 ← 1#usize <<< bit
    let (t, c1) ← sort.fold gatesGatesInst c roots i wide i1
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, c1, out1))

/-- [yedoma::sort::block_bits]: loop 1:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.block_bits_loop1
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.U32) (c : C) (i : Std.Usize)
  (wide : Std.Usize) (out : alloc.vec.Vec Clause0_Wire) (roots : Clause0_Wire)
  :
  Result ((alloc.vec.Vec Clause0_Wire) × C)
  := do
  loop
    (fun (iter1, c1, out1) => sort.block_bits_loop1.body gatesGatesInst i wide
      roots iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::sort::block_bits]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.block_bits
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (shape : profile.Shape)
  (chosen : Clause0_Wire) :
  Result ((alloc.vec.Vec Clause0_Wire) × C)
  := do
  let wide ← Array.index_usize shape.fans shape.levels
  let (rest, c1) ← sort.fold gatesGatesInst c chosen shape.slots wide 0#usize
  let (c2, out, roots) ←
    sort.block_bits_loop0 gatesGatesInst
      { start := 0#usize, «end» := shape.levels } c1 shape.places shape.slots
      shape.inner shape.outer shape.levels shape.fans shape.caps shape.prefixes
      wide (alloc.vec.Vec.new Clause0_Wire) rest chosen
  let i ← core.num.Usize.next_power_of_two wide
  let i1 ← core.num.Usize.ilog2 i
  sort.block_bits_loop1 gatesGatesInst { start := 0#u32, «end» := i1 } c2
    shape.slots wide out roots

/-- [yedoma::sort::pairs]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.pairs_loop.body
  {W : Type} (a : Slice (gates.Bit W)) (b : Slice (gates.Bit W))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec ((gates.Bit W) × (gates.Bit W))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((gates.Bit W) × (gates.Bit W)))) (alloc.vec.Vec ((gates.Bit W) ×
    (gates.Bit W))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b1 ← Slice.index_usize a i
    let b2 ← Slice.index_usize b i
    let out1 ← alloc.vec.Vec.push out (b1, b2)
    ok (cont (iter1, out1))

/-- [yedoma::sort::pairs]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.pairs_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize) (a : Slice (gates.Bit W))
  (b : Slice (gates.Bit W))
  (out : alloc.vec.Vec ((gates.Bit W) × (gates.Bit W))) :
  Result (alloc.vec.Vec ((gates.Bit W) × (gates.Bit W)))
  := do
  loop
    (fun (iter1, out1) => sort.pairs_loop.body a b iter1 out1)
    (iter, out)

/-- [yedoma::sort::pairs]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.pairs
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (a : Slice (gates.Bit W)) (b : Slice (gates.Bit W)) :
  Result (alloc.vec.Vec ((gates.Bit W) × (gates.Bit W)))
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← sort.lesser i i1
  sort.pairs_loop { start := 0#usize, «end» := i2 } a b (alloc.vec.Vec.new
    ((gates.Bit W) × (gates.Bit W)))

/-- [yedoma::sort::inner]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.inner
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (a : Slice (gates.Bit Clause0_Wire)) (b : Slice (gates.Bit Clause0_Wire)) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let v ← sort.pairs gatesGatesInst.coremarkerCopyInst a b
  let s := alloc.vec.Vec.deref v
  let s1 ← lift (Array.to_slice (Std.Array.empty (gates.Bit Clause0_Wire)))
  gates.place gatesGatesInst c s s1

/-- [yedoma::sort::fill]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.fill
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (nu : gates.Bit Clause0_Wire) (list : alloc.vec.Vec (gates.Bit Clause0_Wire))
  :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) list 0#usize
  let list1 := index_mut_back nu
  let s := alloc.vec.Vec.deref list1
  let (b, c1) ← gates.xor gatesGatesInst c s
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) list1 0#usize
  let list2 := index_mut_back1 b
  ok (list2, c1)

/-- [yedoma::sort::group]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.group_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (f : Slice (gates.Bit Clause0_Wire)) (rho : Slice (gates.Bit Clause0_Wire))
  (first : Slice (gates.Bit Clause0_Wire)) (low : gates.Bit Clause0_Wire)
  (high : gates.Bit Clause0_Wire) (iter : core.ops.range.Range Std.Usize)
  (c : C) (rank : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (g : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit Clause0_Wire))) (C ×
    (alloc.vec.Vec (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit
    Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, rank, g))
  | some r =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice (gates.Bit
        Clause0_Wire)) rho { start := r }
    let (less, c1) ← sort.inner gatesGatesInst c first s
    let b ← Slice.index_usize rho r
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ b, less ]))
    let (gap, c2) ← gates.xor gatesGatesInst c1 s1
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ (high, gap) ]))
    let b1 ← Slice.index_usize rho r
    let s3 ← lift (Array.to_slice (Array.make 1#usize [ b1 ]))
    let (b2, c3) ← gates.place gatesGatesInst c2 s2 s3
    let rank1 ← alloc.vec.Vec.push rank b2
    let i ← r - 1#usize
    let b3 ← Slice.index_usize f i
    let i1 ← r + 3#usize
    let b4 ← Slice.index_usize f i1
    let s4 ←
      lift (Array.to_slice (Array.make 2#usize [ (low, b3), (high, b4) ]))
    let s5 ← lift (Array.to_slice (Std.Array.empty (gates.Bit Clause0_Wire)))
    let (b5, c4) ← gates.place gatesGatesInst c3 s4 s5
    let g1 ← alloc.vec.Vec.push g b5
    ok (cont (iter1, c4, rank1, g1))

/-- [yedoma::sort::group]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.group_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (f : Slice (gates.Bit Clause0_Wire)) (rho : Slice (gates.Bit Clause0_Wire))
  (first : Slice (gates.Bit Clause0_Wire)) (low : gates.Bit Clause0_Wire)
  (high : gates.Bit Clause0_Wire)
  (rank : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (g : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)) × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, rank1, g1) => sort.group_loop.body gatesGatesInst f rho
      first low high iter1 c1 rank1 g1)
    (iter, c, rank, g)

/-- [yedoma::sort::group]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.group
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (f : Slice (gates.Bit Clause0_Wire)) (rho : Slice (gates.Bit Clause0_Wire))
  (first : Slice (gates.Bit Clause0_Wire))
  (p : ((gates.Bit Clause0_Wire) × (gates.Bit Clause0_Wire))) :
  Result (((alloc.vec.Vec (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit
    Clause0_Wire))) × C)
  := do
  let (low, high) := p
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ gates.Bit.Zero ] : Array
      (gates.Bit Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (c1, rank, g) ←
    sort.group_loop gatesGatesInst { start := 1#usize, «end» := 4#usize } c f
      rho first low high ret (alloc.vec.Vec.new (gates.Bit Clause0_Wire))
  ok ((rank, g), c1)

/-- [yedoma::sort::gaps]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.gaps_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (now : Slice (gates.Bit Clause0_Wire))
  (before : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some r =>
    let i := Slice.len before
    let (c1, gap) ←
      if r < i
      then
        do
        let b ← Slice.index_usize now r
        let b1 ← Slice.index_usize before r
        let s ← lift (Array.to_slice (Array.make 2#usize [ b, b1 ]))
        let (gap1, c2) ← gates.xor gatesGatesInst c s
        ok (c2, gap1)
      else do
           let gap1 ← Slice.index_usize now r
           ok (c, gap1)
    let out1 ← alloc.vec.Vec.push out gap
    ok (cont (iter1, c1, out1))

/-- [yedoma::sort::gaps]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.gaps_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (now : Slice (gates.Bit Clause0_Wire))
  (before : Slice (gates.Bit Clause0_Wire))
  (out : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  loop
    (fun (iter1, c1, out1) => sort.gaps_loop.body gatesGatesInst now before
      iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::sort::gaps]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.gaps
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (now : Slice (gates.Bit Clause0_Wire))
  (before : Slice (gates.Bit Clause0_Wire)) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let i := Slice.len now
  sort.gaps_loop gatesGatesInst { start := 0#usize, «end» := i } c now before
    (alloc.vec.Vec.new (gates.Bit Clause0_Wire))

/-- [yedoma::sort::in_group]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.in_group_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (rank : Slice (gates.Bit Clause0_Wire)) (g : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (e : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (before : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (last : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire)) × (alloc.vec.Vec (gates.Bit Clause0_Wire)) ×
    (alloc.vec.Vec (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit
    Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, last))
  | some t =>
    let s := alloc.vec.Vec.deref e
    let b ← Slice.index_usize g t
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ gates.Bit.One, b ]))
    let (e1, c1) ← sort.both gatesGatesInst c s s1
    let s2 := alloc.vec.Vec.deref e1
    let (counts, c2) ← sort.hot gatesGatesInst c1 s2
    let s3 := alloc.vec.Vec.deref counts
    let (now, c3) ← sort.above gatesGatesInst c2 s3
    let s4 := alloc.vec.Vec.deref now
    let s5 := alloc.vec.Vec.deref before
    let (gap, c4) ← sort.gaps gatesGatesInst c3 s4 s5
    let s6 := alloc.vec.Vec.deref gap
    let (b1, c5) ← sort.inner gatesGatesInst c4 rank s6
    let last1 ← alloc.vec.Vec.push last b1
    ok (cont (iter1, c5, e1, now, last1))

/-- [yedoma::sort::in_group]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.in_group_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (rank : Slice (gates.Bit Clause0_Wire)) (g : Slice (gates.Bit Clause0_Wire))
  (e : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (before : alloc.vec.Vec (gates.Bit Clause0_Wire))
  (last : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, e1, before1, last1) => sort.in_group_loop.body
      gatesGatesInst rank g iter1 c1 e1 before1 last1)
    (iter, c, e, before, last)

/-- [yedoma::sort::in_group]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.in_group
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (rank : Slice (gates.Bit Clause0_Wire)) (g : Slice (gates.Bit Clause0_Wire))
  (nu : gates.Bit Clause0_Wire) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ gates.Bit.One ] : Array
      (gates.Bit Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (c1, last) ←
    sort.in_group_loop gatesGatesInst { start := 0#usize, «end» := 3#usize } c
      rank g ret (alloc.vec.Vec.new (gates.Bit Clause0_Wire))
      (alloc.vec.Vec.new (gates.Bit Clause0_Wire))
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) last 0#usize
  let b1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) last 1#usize
  let b2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) last 2#usize
  let s ← lift (Array.to_slice (Array.make 4#usize [ nu, b, b1, b2 ]))
  let (rest, c2) ← gates.xor gatesGatesInst c1 s
  let last1 ← alloc.vec.Vec.push last rest
  ok (last1, c2)

/-- [yedoma::sort::halves]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.halves_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (last : Slice (gates.Bit Clause0_Wire)) (high : gates.Bit Clause0_Wire)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (upper : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, upper))
  | some t =>
    let b ← Slice.index_usize last t
    let (b1, c1) ← gates.mul gatesGatesInst c high b
    let upper1 ← alloc.vec.Vec.push upper b1
    ok (cont (iter1, c1, upper1))

/-- [yedoma::sort::halves]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.halves_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (last : Slice (gates.Bit Clause0_Wire)) (high : gates.Bit Clause0_Wire)
  (upper : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, upper1) => sort.halves_loop.body gatesGatesInst last high
      iter1 c1 upper1)
    (iter, c, upper)

/-- [yedoma::sort::halves]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.halves
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (last : Slice (gates.Bit Clause0_Wire)) (high : gates.Bit Clause0_Wire) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ gates.Bit.Zero ] : Array
      (gates.Bit Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (c1, upper) ←
    sort.halves_loop gatesGatesInst { start := 1#usize, «end» := 4#usize } c
      last high ret
  let (upper1, c2) ← sort.fill gatesGatesInst c1 high upper
  let s := alloc.vec.Vec.deref upper1
  let (out, c3) ← sort.gaps gatesGatesInst c2 last s
  let s1 := alloc.vec.Vec.deref upper1
  let out1 ←
    alloc.vec.Vec.extend_from_slice (gates.Bit.Insts.CoreCloneClone
      gatesGatesInst.coremarkerCopyInst.cloneInst) out s1
  ok (out1, c3)

/-- [yedoma::sort::within]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.within
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (f : Slice (gates.Bit Clause0_Wire)) (rho : Slice (gates.Bit Clause0_Wire))
  (nu : gates.Bit Clause0_Wire) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let b ← Slice.index_usize f 0#usize
  let s ← lift (Array.to_slice (Array.make 2#usize [ gates.Bit.One, b ]))
  let b1 ← Slice.index_usize f 1#usize
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ gates.Bit.One, b1 ]))
  let (a, c1) ← sort.both gatesGatesInst c s s1
  let b2 ← Slice.index_usize f 2#usize
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ gates.Bit.One, b2 ]))
  let b3 ← Slice.index_usize f 3#usize
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ gates.Bit.One, b3 ]))
  let (b4, c2) ← sort.both gatesGatesInst c1 s2 s3
  let s4 := alloc.vec.Vec.deref a
  let s5 := alloc.vec.Vec.deref b4
  let (e, c3) ← sort.both gatesGatesInst c2 s4 s5
  let s6 := alloc.vec.Vec.deref e
  let (first, c4) ← sort.hot gatesGatesInst c3 s6
  let s7 := alloc.vec.Vec.deref first
  let (more, c5) ← sort.above gatesGatesInst c4 s7
  let s8 := alloc.vec.Vec.deref more
  let (low, c6) ← sort.inner gatesGatesInst c5 rho s8
  let s9 ← lift (Array.to_slice (Array.make 2#usize [ nu, low ]))
  let (high, c7) ← gates.xor gatesGatesInst c6 s9
  let s10 := alloc.vec.Vec.deref first
  let ((rank, g), c8) ← sort.group gatesGatesInst c7 f rho s10 (low, high)
  let (rank1, c9) ← sort.fill gatesGatesInst c8 nu rank
  let s11 := alloc.vec.Vec.deref rank1
  let s12 := alloc.vec.Vec.deref g
  let (last, c10) ← sort.in_group gatesGatesInst c9 s11 s12 nu
  let s13 := alloc.vec.Vec.deref last
  sort.halves gatesGatesInst c10 s13 high

/-- [yedoma::sort::trim]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.trim_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (payload : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (factors : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, factors))
  | some i =>
    let b ← Slice.index_usize payload i
    let (b1, c1) ← gates.no gatesGatesInst c b
    let factors1 ← alloc.vec.Vec.push factors b1
    ok (cont (iter1, c1, factors1))

/-- [yedoma::sort::trim]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.trim_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (payload : Slice (gates.Bit Clause0_Wire))
  (factors : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, factors1) => sort.trim_loop.body gatesGatesInst payload
      iter1 c1 factors1)
    (iter, c, factors)

/-- [yedoma::sort::trim]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.trim
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (kind : profile.Kind)
  (payload : Slice (gates.Bit Clause0_Wire)) (nu : gates.Bit Clause0_Wire)
  (ok1 : gates.Bit Clause0_Wire) :
  Result (((gates.Bit Clause0_Wire) × (gates.Bit Clause0_Wire)) × C)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ ok1 ] : Array (gates.Bit
      Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (c1, factors) ←
    sort.trim_loop gatesGatesInst { start := 2#usize, «end» := 9#usize } c
      payload ret
  let s := alloc.vec.Vec.deref factors
  let (zero, c2) ← gates.every gatesGatesInst c1 s
  let b ← Slice.index_usize payload 0#usize
  let b1 ← Slice.index_usize payload 1#usize
  let (pair, c3) ← gates.mul gatesGatesInst c2 b b1
  let (under, c4) ← gates.no gatesGatesInst c3 pair
  let b2 ← Slice.index_usize payload 0#usize
  let b3 ← Slice.index_usize payload 1#usize
  let s1 ←
    lift (Array.to_slice (Array.make 4#usize [ gates.Bit.One, b2, b3, pair ]))
  let (none1, c5) ← gates.xor gatesGatesInst c4 s1
  let i := Slice.len payload
  let i1 ← i - 1#usize
  let b4 ← Slice.index_usize payload i1
  let (lowest, c6) ← gates.mul gatesGatesInst c5 b4 under
  let (cut, c7) ← gates.mul gatesGatesInst c6 zero lowest
  let b5 ← profile.Kind.Insts.CoreCmpPartialEqKind.eq kind profile.Kind.Low
  let (c8, lone) ←
    if b5
    then
      do
      let b6 ← Slice.index_usize payload 9#usize
      let (borrow, c9) ← gates.mul gatesGatesInst c7 b6 none1
      let (lone1, c10) ← gates.mul gatesGatesInst c9 zero borrow
      ok (c10, lone1)
    else ok (c7, gates.Bit.Zero)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ nu, cut, lone ]))
  let (b6, c9) ← gates.xor gatesGatesInst c8 s2
  ok ((b6, lone), c9)

/-- [yedoma::sort::ranks]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.ranks_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (shape : profile.Shape)
  (count1 : Std.Usize) (all : Clause0_Wire) (zeros : Clause0_Wire)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (rho : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (gates.Bit Clause0_Wire))) (C × (alloc.vec.Vec (gates.Bit Clause0_Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, rho))
  | some r =>
    let i ← r - 1#usize
    let i1 ← shape.slots - 1#usize
    let i2 ← i * i1
    let first ← i2 * count1
    let i3 ← r * count1
    let i4 ← shape.slots - r
    let i5 ← i4 * count1
    let s ←
      lift (Array.to_slice
        (Array.make 2#usize [ (zeros, 0#usize, i3), (all, first, i5) ]))
    let (t, c1) ← gatesGatesInst.concat c s
    let rho1 ← alloc.vec.Vec.push rho (gates.Bit.Is t)
    ok (cont (iter1, c1, rho1))

/-- [yedoma::sort::ranks]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.ranks_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (shape : profile.Shape)
  (iter : core.ops.range.Range Std.Usize) (c : C) (count1 : Std.Usize)
  (all : Clause0_Wire) (zeros : Clause0_Wire)
  (rho : alloc.vec.Vec (gates.Bit Clause0_Wire)) :
  Result (C × (alloc.vec.Vec (gates.Bit Clause0_Wire)))
  := do
  loop
    (fun (iter1, c1, rho1) => sort.ranks_loop.body gatesGatesInst shape count1
      all zeros iter1 c1 rho1)
    (iter, c, rho)

/-- [yedoma::sort::ranks]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.ranks
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (shape : profile.Shape)
  (count1 : Std.Usize) (counts : Slice (gates.Bit Clause0_Wire))
  («from» : Clause0_Wire) (nu : gates.Bit Clause0_Wire) :
  Result (((alloc.vec.Vec (gates.Bit Clause0_Wire)) × Clause0_Wire) × C)
  := do
  let inner ← shape.places / sort.BLOCK
  let cap ← Array.index_usize shape.caps 0#usize
  let (more, c1) ← sort.above gatesGatesInst c counts
  let row ← lift (UScalar.hcast .Isize inner)
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      (gates.Bit Clause0_Wire)) more { start := 1#usize }
  let i ← inner * count1
  let (t, c2) ← sort.join gatesGatesInst c1 s i
  let i1 ← cap - 1#usize
  let i2 ← shape.slots - 1#usize
  let (all, c3) ←
    gatesGatesInst.dot c2 { wire := t, start := 0#isize, row, step := 1#isize }
      { wire := «from», start := 0#isize, row, step := 1#isize }
      { outer := count1, rows := i1, cols := i2, inner }
  let i3 ← shape.slots * count1
  let (zeros, c4) ← gatesGatesInst.zeros c3 i3
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ gates.Bit.Zero ] : Array
      (gates.Bit Clause0_Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (c5, rho) ←
    sort.ranks_loop gatesGatesInst shape { start := 1#usize, «end» := cap } c4
      count1 all zeros ret
  let (v, c6) ← sort.fill gatesGatesInst c5 nu rho
  ok ((v, zeros), c6)

/-- [yedoma::sort::rows]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.rows_loop.body
  {W : Type} (payload : Slice W) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (W ×
    Std.Usize × Std.Usize))) (alloc.vec.Vec (W × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize payload i
    let out1 ← alloc.vec.Vec.push out (t, 0#usize, len)
    ok (cont (iter1, out1))

/-- [yedoma::sort::rows]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.rows_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize) (payload : Slice W)
  (len : Std.Usize) (out : alloc.vec.Vec (W × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => sort.rows_loop.body payload len iter1 out1)
    (iter, out)

/-- [yedoma::sort::rows]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.rows
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (flags : W)
  (payload : Slice W) (len : Std.Usize) :
  Result (alloc.vec.Vec (W × Std.Usize × Std.Usize))
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (flags, 0#usize, len) ] :
      Array (W × Std.Usize × Std.Usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len payload
  sort.rows_loop { start := 0#usize, «end» := i } payload len ret

/-- [yedoma::sort::gather]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.gather
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (shape : profile.Shape)
  (count1 : Std.Usize) (p : (Clause0_Wire × Clause0_Wire))
  (payload : Slice Clause0_Wire) :
  Result (Clause0_Wire × C)
  := do
  let (flags, chosen) := p
  let inner ← shape.places / sort.BLOCK
  let i ← inner * count1
  let i1 ← sort.BLOCK * i
  let all ← sort.rows gatesGatesInst.coremarkerCopyInst flags payload i1
  let row ← lift (UScalar.hcast .Isize inner)
  let s := alloc.vec.Vec.deref all
  let (t, c1) ← gatesGatesInst.concat c s
  let i2 := alloc.vec.Vec.len all
  let i3 ← sort.BLOCK * i2
  gatesGatesInst.dot c1 { wire := t, start := 0#isize, row, step := 1#isize }
    { wire := chosen, start := 0#isize, row, step := 1#isize }
    { outer := count1, rows := i3, cols := shape.slots, inner }

/-- [yedoma::sort::with_bit]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.with_bit_loop.body
  {W : Type} (one : Slice (gates.Bit W)) (bit : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec (gates.Bit W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (gates.Bit W))) (alloc.vec.Vec (gates.Bit W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← t >>> bit
    let i1 ← lift (i &&& 1#usize)
    let entry ←
      if i1 = 1#usize
      then Slice.index_usize one t
      else ok gates.Bit.Zero
    let out1 ← alloc.vec.Vec.push out entry
    ok (cont (iter1, out1))

/-- [yedoma::sort::with_bit]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.with_bit_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize)
  (one : Slice (gates.Bit W)) (bit : Std.Usize)
  (out : alloc.vec.Vec (gates.Bit W)) :
  Result (alloc.vec.Vec (gates.Bit W))
  := do
  loop
    (fun (iter1, out1) => sort.with_bit_loop.body one bit iter1 out1)
    (iter, out)

/-- [yedoma::sort::with_bit]:
    Source: 'yedoma/src/sort.rs' -/
@[reducible]
def _root_.yedoma.sort.with_bit
  {W : Type} (coremarkerCopyInst : core.marker.Copy W)
  (one : Slice (gates.Bit W)) (bit : Std.Usize) :
  Result (alloc.vec.Vec (gates.Bit W))
  := do
  sort.with_bit_loop { start := 0#usize, «end» := sort.BLOCK } one bit
    (alloc.vec.Vec.new (gates.Bit W))

/-- [yedoma::sort::place_bits]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.place_bits_loop.body
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (each : Std.Usize)
  (one : Slice (gates.Bit Clause0_Wire))
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Wire)) (C × (alloc.vec.Vec Clause0_Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out))
  | some bit =>
    let v ← sort.with_bit gatesGatesInst.coremarkerCopyInst one bit
    let s := alloc.vec.Vec.deref v
    let (sum, c1) ← gates.xor gatesGatesInst c s
    let (t, c2) ← gates.wire gatesGatesInst c1 sum each
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, c2, out1))

/-- [yedoma::sort::place_bits]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.place_bits_loop
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C) (each : Std.Usize)
  (one : Slice (gates.Bit Clause0_Wire)) (out : alloc.vec.Vec Clause0_Wire) :
  Result (C × (alloc.vec.Vec Clause0_Wire))
  := do
  loop
    (fun (iter1, c1, out1) => sort.place_bits_loop.body gatesGatesInst each one
      iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::sort::place_bits]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.place_bits
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (shape : profile.Shape)
  (each : Std.Usize) (one : Slice (gates.Bit Clause0_Wire))
  (chosen : Clause0_Wire) :
  Result ((alloc.vec.Vec Clause0_Wire) × C)
  := do
  let (c1, out) ←
    sort.place_bits_loop gatesGatesInst { start := 0#usize, «end» := 3#usize }
      c each one (alloc.vec.Vec.new Clause0_Wire)
  let (v, c2) ← sort.block_bits gatesGatesInst c1 shape chosen
  let s := alloc.vec.Vec.deref v
  let out1 ←
    alloc.vec.Vec.extend_from_slice gatesGatesInst.coremarkerCopyInst.cloneInst
      out s
  ok (out1, c2)

/-- [yedoma::sort::pick]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.pick
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (each : Std.Usize)
  (one : Slice (gates.Bit Clause0_Wire)) (got : Clause0_Wire)
  (size : Std.Usize) :
  Result ((alloc.vec.Vec (gates.Bit Clause0_Wire)) × C)
  := do
  let (t, c1) ← sort.join gatesGatesInst c one each
  let i ← lift (UScalar.hcast .Isize sort.BLOCK)
  let i1 ← lift (UScalar.hcast .Isize sort.BLOCK)
  let (last, c2) ←
    gatesGatesInst.dot c1
      { wire := t, start := 0#isize, row := 0#isize, step := 1#isize }
      { wire := got, start := i, row := i1, step := 1#isize }
      { outer := each, rows := 1#usize, cols := size, inner := sort.BLOCK }
  sort.cuts gatesGatesInst c2 last size each

/-- [yedoma::sort::marked]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.marked
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C)
  (p : ((gates.Bit Clause0_Wire) × (gates.Bit Clause0_Wire)))
  (zeros : Clause0_Wire) (count1 : Std.Usize) (each : Std.Usize) :
  Result ((gates.Bit Clause0_Wire) × C)
  := do
  let (lone, «over») := p
  let (over1, c1) ← gates.wire gatesGatesInst c «over» count1
  let i ← each - count1
  let s ←
    lift (Array.to_slice
      (Array.make 2#usize [ (over1, 0#usize, count1), (zeros, 0#usize, i) ]))
  let (t, c2) ← gatesGatesInst.concat c1 s
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ lone, gates.Bit.Is t ]))
  gates.xor gatesGatesInst c2 s1

/-- [yedoma::sort::sort]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.sort
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (kind : profile.Kind)
  (count1 : Std.Usize) (flags : Clause0_Wire) (payload : Slice Clause0_Wire) :
  Result ((sort.Sorted C Clause0_Wire Clause0_Shown) × C)
  := do
  let shape ← profile.Kind.shape kind
  let cap ← Array.index_usize shape.caps 0#usize
  let i ← shape.places / sort.BLOCK
  let lanes ← i * count1
  let each ← shape.slots * count1
  let (counts, c1) ← sort.blocks gatesGatesInst c flags lanes cap
  let s := alloc.vec.Vec.deref counts
  let (t, c2) ← sort.join gatesGatesInst c1 s lanes
  let i1 ← cap + 1#usize
  let joined ← sort.Counts.whole gatesGatesInst.coremarkerCopyInst t lanes i1
  let ((total, «from», gaps), c3) ← sort.offsets gatesGatesInst c2 shape joined
  let i2 ← shape.slots + 1#usize
  let (entries, c4) ← sort.cuts gatesGatesInst c3 total.wire i2 count1
  let (steps, c5) ← sort.cuts gatesGatesInst c4 gaps shape.slots lanes
  let s1 := alloc.vec.Vec.deref entries
  let (filled, c6) ← sort.above gatesGatesInst c5 s1
  let s2 := alloc.vec.Vec.deref steps
  let (chosen, c7) ← sort.sums gatesGatesInst c6 s2
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) entries 0#usize
  let b1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) filled 0#usize
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ b, b1 ]))
  let (ok1, c8) ← gates.xor gatesGatesInst c7 s3
  let s4 := alloc.vec.Vec.deref filled
  let (t1, c9) ← sort.join gatesGatesInst c8 s4 count1
  let s5 := alloc.vec.Vec.deref chosen
  let (chosen1, c10) ← sort.join gatesGatesInst c9 s5 lanes
  let s6 := alloc.vec.Vec.deref counts
  let ((rho, zeros), c11) ←
    sort.ranks gatesGatesInst c10 shape count1 s6 «from» (gates.Bit.Is t1)
  let (got, c12) ←
    sort.gather gatesGatesInst c11 shape count1 (flags, chosen1) payload
  let (f, c13) ← sort.cuts gatesGatesInst c12 got sort.BLOCK each
  let s7 := alloc.vec.Vec.deref f
  let s8 := alloc.vec.Vec.deref rho
  let (one, c14) ← sort.within gatesGatesInst c13 s7 s8 (gates.Bit.Is t1)
  let s9 := alloc.vec.Vec.deref one
  let (place, c15) ← sort.place_bits gatesGatesInst c14 shape each s9 chosen1
  let s10 := alloc.vec.Vec.deref one
  let i3 := Slice.len payload
  let (picked, c16) ← sort.pick gatesGatesInst c15 each s10 got i3
  let v ←
    alloc.vec.from_elem (gates.Bit.Insts.CoreCloneClone
      gatesGatesInst.coremarkerCopyInst.cloneInst) ok1 shape.slots
  let s11 := alloc.vec.Vec.deref v
  let (everywhere, c17) ← sort.join gatesGatesInst c16 s11 count1
  let («over», c18) ← gates.no gatesGatesInst c17 ok1
  let s12 := alloc.vec.Vec.deref picked
  let ((live, lone), c19) ←
    sort.trim gatesGatesInst c18 kind s12 (gates.Bit.Is t1) (gates.Bit.Is
      everywhere)
  let (lambda, c20) ←
    sort.marked gatesGatesInst c19 (lone, «over») zeros count1 each
  let s13 := alloc.vec.Vec.deref picked
  let (payload1, c21) ← gates.wires gatesGatesInst c20 s13 each
  let (t2, c22) ← gates.wire gatesGatesInst c21 live each
  let (t3, c23) ← gates.wire gatesGatesInst c22 lambda each
  ok ({ place, payload := payload1, live := t2, lambda := t3 }, c23)

/-- [yedoma::sort::members]: loop body 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop_body]
def _root_.yedoma.sort.members_loop.body
  {W : Type} (list : Slice W) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (gates.Bit W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (gates.Bit W))) (alloc.vec.Vec (gates.Bit W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize list i
    let out1 ← alloc.vec.Vec.push out (gates.Bit.Is t)
    ok (cont (iter1, out1))

/-- [yedoma::sort::members]: loop 0:
    Source: 'yedoma/src/sort.rs' -/
@[rust_loop]
def _root_.yedoma.sort.members_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize) (list : Slice W)
  (out : alloc.vec.Vec (gates.Bit W)) :
  Result (alloc.vec.Vec (gates.Bit W))
  := do
  loop
    (fun (iter1, out1) => sort.members_loop.body list iter1 out1)
    (iter, out)

/-- [yedoma::sort::members]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.members
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (list : Slice W) :
  Result (alloc.vec.Vec (gates.Bit W))
  := do
  let i := Slice.len list
  let out := alloc.vec.Vec.with_capacity (gates.Bit W) i
  let i1 := Slice.len list
  sort.members_loop { start := 0#usize, «end» := i1 } list out

/-- [yedoma::sort::tables]:
    Source: 'yedoma/src/sort.rs' -/
def _root_.yedoma.sort.tables
  {C : Type} {Clause0_Wire : Type} {Clause0_Shown : Type} (gatesGatesInst :
  gates.Gates C Clause0_Wire Clause0_Shown) (c : C) (n : Slice Clause0_Wire)
  (live : Clause0_Wire) :
  Result (((alloc.vec.Vec Clause0_Wire) × (alloc.vec.Vec Clause0_Wire)) × C)
  := do
  let lanes ← gatesGatesInst.count c live
  let digits ← sort.members gatesGatesInst.coremarkerCopyInst n
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (gates.Bit Clause0_Wire)) digits { «end» := 5#usize }
  let (low, c1) ← gates.onehot gatesGatesInst c s gates.Bit.One
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (gates.Bit
      Clause0_Wire)) digits { start := 5#usize, «end» := 10#usize }
  let (high, c2) ← gates.onehot gatesGatesInst c1 s1 (gates.Bit.Is live)
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) digits 10#usize
  let (top, c3) ← gates.mul gatesGatesInst c2 (gates.Bit.Is live) b
  let b1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) digits 5#usize
  let (odd, c4) ← gates.mul gatesGatesInst c3 top b1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ top, odd ]))
  let (even, c5) ← gates.xor gatesGatesInst c4 s2
  let b2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) high 0#usize
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ b2, even ]))
  let (b3, c6) ← gates.xor gatesGatesInst c5 s3
  let b4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) high 1#usize
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ b4, odd ]))
  let (b5, c7) ← gates.xor gatesGatesInst c6 s4
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) high 0#usize
  let high1 := index_mut_back b3
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (gates.Bit
      Clause0_Wire)) high1 1#usize
  let high2 := index_mut_back1 b5
  let s5 ← lift (Array.to_slice (Array.make 2#usize [ even, odd ]))
  let high3 ←
    alloc.vec.Vec.extend_from_slice (gates.Bit.Insts.CoreCloneClone
      gatesGatesInst.coremarkerCopyInst.cloneInst) high2 s5
  let s6 := alloc.vec.Vec.deref high3
  let (v, c8) ← gates.wires gatesGatesInst c7 s6 lanes
  let s7 := alloc.vec.Vec.deref low
  let (v1, c9) ← gates.wires gatesGatesInst c8 s7 lanes
  ok ((v, v1), c9)

end yedoma
