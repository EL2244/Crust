-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
import Rust.PingoHelpedDealt.Funs.DealtFp
import Rust.PingoHelpedDealt.Funs.DealtGf
import Rust.PingoHelpedDealt.Funs.DealtWedge
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

mutual
/-- [glaze_helped::dealt::deal::cost]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.cost
  (count : Std.Usize) (s : Std.Usize) (a : Std.Usize) : Result Std.Usize := do
  if count = 0#usize
  then ok 0#usize
  else
    if a > s
    then ok 0#usize
    else
      let n ← dealt.deal.first count s a
      let i ← dealt.wedge.choose s a
      let i1 ← n * i
      let i2 ← a - 1#usize
      let i3 ← dealt.wedge.choose s i2
      let i4 ← n * i3
      let i5 ← lift (core.num.Usize.saturating_sub count i4)
      let i6 ← a - 1#usize
      let i7 ← dealt.deal.cost i5 s i6
      i1 + i7
partial_fixpoint

/-- [glaze_helped::dealt::deal::first]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.first
  (count : Std.Usize) (s : Std.Usize) (a : Std.Usize) : Result Std.Usize := do
  if a = 1#usize
  then ok count
  else
    if a > s
    then ok count
    else
      let i ← a - 1#usize
      let batch ← dealt.wedge.choose s i
      let down ← count / batch
      let rest ← count % batch
      if rest > 0#usize
      then
        let i1 ← dealt.wedge.choose s a
        let i2 ← a - 1#usize
        let i3 ← dealt.deal.cost rest s i2
        if i1 <= i3
        then down + 1#usize
        else ok down
      else ok down
partial_fixpoint
end

/-- [glaze_helped::dealt::deal::runs]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.runs_loop.body
  (s : Std.Usize)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) (left : Std.Usize) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec (Std.Usize × Std.Usize)) × Std.Usize)
    (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some size =>
    let n ← if left > 0#usize
            then dealt.deal.first left s size
            else ok 0#usize
    if n > 0#usize
    then
      let out1 ← alloc.vec.Vec.push out (size, n)
      let i ← size - 1#usize
      let i1 ← dealt.wedge.choose s i
      let i2 ← n * i1
      let left1 ← lift (core.num.Usize.saturating_sub left i2)
      ok (cont (iter1, out1, left1))
    else ok (cont (iter1, out, left))

/-- [glaze_helped::dealt::deal::runs]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.runs_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (s : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize))
  (left : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1, left1) => dealt.deal.runs_loop.body s iter1 out1 left1)
    (iter, out, left)

/-- [glaze_helped::dealt::deal::runs]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.runs
  (count : Std.Usize) (s : Std.Usize) (a : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i ← a + 1#usize
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 1#usize, «end» := i }
  dealt.deal.runs_loop iter s (alloc.vec.Vec.new (Std.Usize × Std.Usize)) count

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Side.new_loop0.body
  (t : Std.Usize) (dealer : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (readers : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done readers)
  | some i =>
    let i1 ← dealer + 1#usize
    let i2 ← i1 + i
    let i3 ← i2 % t
    let readers1 ← alloc.vec.Vec.push readers i3
    ok (cont (iter1, readers1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Side.new_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize) (dealer : Std.Usize)
  (readers : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, readers1) => dealt.deal.Side.new_loop0.body t dealer iter1
      readers1)
    (iter, readers)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop body 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Side.new_loop1.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (t : Std.Usize) (dealer : Std.Usize) (degree : Std.Usize)
  (readers : alloc.vec.Vec Std.Usize)
  (sizes : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready
  Clause0_Sum) × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum) ×
    Std.Usize))) (alloc.vec.Vec ((dealt.wedge.Wedge C Clause0_Scalar
    Clause0_Ready Clause0_Sum) × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) sizes i
    let s := alloc.vec.Vec.deref readers
    let w ← dealt.wedge.Wedge.new wedgeCellInst t dealer degree i1 s
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) sizes i
    let all1 ← alloc.vec.Vec.push all (w, i2)
    ok (cont (iter1, all1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Side.new_loop1
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (dealer : Std.Usize) (degree : Std.Usize) (readers : alloc.vec.Vec Std.Usize)
  (sizes : alloc.vec.Vec (Std.Usize × Std.Usize))
  (all : alloc.vec.Vec ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready
  Clause0_Sum) × Std.Usize)) :
  Result (alloc.vec.Vec ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready
    Clause0_Sum) × Std.Usize))
  := do
  loop
    (fun (iter1, all1) => dealt.deal.Side.new_loop1.body wedgeCellInst t dealer
      degree readers sizes iter1 all1)
    (iter, all)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Side.new
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (t : Std.Usize) (dealer : Std.Usize) (degree : Std.Usize)
  (a : Std.Usize) (count : Std.Usize) (label : Slice Std.U8) (field : Std.U8) :
  Result (dealt.deal.Side C Clause0_Scalar Clause0_Ready Clause0_Sum)
  := do
  let i ← t - degree
  let s ← i - 2#usize
  let readers := alloc.vec.Vec.with_capacity Std.Usize s
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 label
  let i1 ← if count > 0#usize
           then ok s
           else ok 0#usize
  let readers1 ←
    dealt.deal.Side.new_loop0 { start := 0#usize, «end» := i1 } t dealer
      readers
  let input1 ← alloc.vec.Vec.push input field
  let i2 ← lift (UScalar.cast .U8 degree)
  let input2 ← alloc.vec.Vec.push input1 i2
  let sizes ← dealt.deal.runs count s a
  let i3 := alloc.vec.Vec.len sizes
  let all ←
    dealt.deal.Side.new_loop1 wedgeCellInst { start := 0#usize, «end» := i3 } t
      dealer degree readers1 sizes (alloc.vec.Vec.new ((dealt.wedge.Wedge C
      Clause0_Scalar Clause0_Ready Clause0_Sum) × Std.Usize))
  ok { count, input := input2, readers := readers1, runs := all }

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::listed]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Side.listed_loop.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum)
  (v : alloc.vec.Vec ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready
  Clause0_Sum) × Std.Usize)) (iter : core.ops.range.Range Std.Usize)
  (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, i1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum) ×
        Std.Usize)) v i
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum) ×
        Std.Usize)) v i
    let i2 ← dealt.wedge.Wedge.listed wedgeCellInst w
    let i3 ← i1 * i2
    let out1 ← out + i3
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::listed]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Side.listed_loop
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready
  Clause0_Sum) × Std.Usize)) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => dealt.deal.Side.listed_loop.body wedgeCellInst v
      iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::listed]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Side.listed
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum)
  (self : dealt.deal.Side C Clause0_Scalar Clause0_Ready Clause0_Sum) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len self.runs
  dealt.deal.Side.listed_loop wedgeCellInst { start := 0#usize, «end» := i }
    self.runs 0#usize

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]: loop body 2:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Side.reads_loop0_loop0_loop0.body
  (i : Std.Usize) (sharing : Std.Usize) (listed : Std.Usize)
  (reads : alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Bool))) (alloc.vec.Vec (Std.Usize × Std.Usize ×
    Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let (i1, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Bool)) reads r
    let i2 ← sharing + i1
    if i2 < i
    then
      let (i3, _, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize × Bool)) reads r
      let i4 ← sharing + i3
      let (_, i5, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize × Bool)) reads r
      let i6 ← listed + i5
      let (_, _, b) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize × Bool)) reads r
      let out1 ← alloc.vec.Vec.push out (i4, i6, b)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]: loop 2:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Side.reads_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) (sharing : Std.Usize)
  (listed : Std.Usize) (reads : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  := do
  loop
    (fun (iter1, out1) => dealt.deal.Side.reads_loop0_loop0_loop0.body i
      sharing listed reads iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]: loop body 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Side.reads_loop0_loop0.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (i : Std.Usize)
  (wedge : dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum)
  (reads : alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) (sharing : Std.Usize)
  (listed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Bool)) × Std.Usize × Std.Usize) ((alloc.vec.Vec
    (Std.Usize × Std.Usize × Bool)) × Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sharing, listed))
  | some _ =>
    let i1 := alloc.vec.Vec.len reads
    let out1 ←
      dealt.deal.Side.reads_loop0_loop0_loop0 { start := 0#usize, «end» := i1 }
        i out sharing listed reads
    let i2 ← dealt.wedge.Wedge.sharings wedgeCellInst wedge
    let sharing1 ← sharing + i2
    let i3 ← dealt.wedge.Wedge.listed wedgeCellInst wedge
    let listed1 ← listed + i3
    ok (cont (iter1, out1, sharing1, listed1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]: loop 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Side.reads_loop0_loop0
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) (sharing : Std.Usize)
  (listed : Std.Usize)
  (wedge : dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum)
  (reads : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) × Std.Usize ×
    Std.Usize)
  := do
  loop
    (fun (iter1, out1, sharing1, listed1) =>
      dealt.deal.Side.reads_loop0_loop0.body wedgeCellInst i wedge reads iter1
      out1 sharing1 listed1)
    (iter, out, sharing, listed)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Side.reads_loop0.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (i : Std.Usize)
  (v : alloc.vec.Vec ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready
  Clause0_Sum) × Std.Usize)) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) (sharing : Std.Usize)
  (listed : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Bool)) × Std.Usize × Std.Usize) (alloc.vec.Vec
    (Std.Usize × Std.Usize × Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let (wedge, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum) ×
        Std.Usize)) v i1
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum) ×
        Std.Usize)) v i1
    let reads ← dealt.wedge.Wedge.reads wedgeCellInst w p
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum) ×
        Std.Usize)) v i1
    let (out1, sharing1, listed1) ←
      dealt.deal.Side.reads_loop0_loop0 wedgeCellInst
        { start := 0#usize, «end» := i2 } i out sharing listed wedge reads
    ok (cont (iter1, out1, sharing1, listed1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Side.reads_loop0
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready
  Clause0_Sum) × Std.Usize)) (p : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) (sharing : Std.Usize)
  (listed : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  := do
  loop
    (fun (iter1, out1, sharing1, listed1) => dealt.deal.Side.reads_loop0.body
      wedgeCellInst i v p iter1 out1 sharing1 listed1)
    (iter, out, sharing, listed)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Side<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Side.reads
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (wedgeCellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum)
  (self : dealt.deal.Side C Clause0_Scalar Clause0_Ready Clause0_Sum)
  (p : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  := do
  let i := alloc.vec.Vec.len self.runs
  dealt.deal.Side.reads_loop0 wedgeCellInst { start := 0#usize, «end» := i }
    self.count self.runs p (alloc.vec.Vec.new (Std.Usize × Std.Usize × Bool))
    0#usize 0#usize

/-- [glaze_helped::dealt::deal::pack]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.pack_loop.body
  (values : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← dealt.gf.SMALL * i
    let i2 ← i1 / 8#usize
    let byte ← «at» + i2
    let i3 ← Slice.index_usize values i
    let i4 ← lift (UScalar.cast .U16 i3)
    let i5 ← dealt.gf.SMALL * i
    let i6 ← i5 % 8#usize
    let wide ← i4 <<< i6
    let i7 ← lift (UScalar.cast .U8 wide)
    let (i8, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out byte
    let i9 ← lift (i8 ||| i7)
    let i10 ← dealt.gf.SMALL * i
    let i11 ← i10 % 8#usize
    let i12 ← i11 + dealt.gf.SMALL
    if i12 > 8#usize
    then
      let i13 ← wide >>> 8#i32
      let i14 ← lift (UScalar.cast .U8 i13)
      let out1 := index_mut_back i9
      let i15 ← byte + 1#usize
      let (i16, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          out1 i15
      let i17 ← lift (i16 ||| i14)
      let out2 := index_mut_back1 i17
      ok (cont (iter1, out2))
    else let out1 := index_mut_back i9
         ok (cont (iter1, out1))

/-- [glaze_helped::dealt::deal::pack]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.pack_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.deal.pack_loop.body values «at» iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::deal::pack]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.pack
  (values : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let «at» := alloc.vec.Vec.len out
  let i := Slice.len values
  let i1 ← dealt.gf.SMALL * i
  let i2 ← core.num.Usize.div_ceil i1 8#usize
  let i3 ← «at» + i2
  let out1 ← alloc.vec.Vec.resize core.clone.CloneU8 out i3 0#u8
  let i4 := Slice.len values
  dealt.deal.pack_loop { start := 0#usize, «end» := i4 } values out1 «at»

/-- [glaze_helped::dealt::deal::take]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.take
  (bytes : Slice Std.U8) (i : Std.Usize) : Result Std.U8 := do
  let i1 ← dealt.gf.SMALL * i
  let byte ← i1 / 8#usize
  let i2 ← dealt.gf.SMALL * i
  let shift ← i2 % 8#usize
  let i3 ← shift + dealt.gf.SMALL
  let high ←
    if i3 > 8#usize
    then
      do
      let i4 ← byte + 1#usize
      let i5 ← Slice.index_usize bytes i4
      ok (UScalar.cast .U16 i5)
    else ok 0#u16
  let i4 ← Slice.index_usize bytes byte
  let i5 ← lift (UScalar.cast .U16 i4)
  let i6 ← high <<< 8#i32
  let i7 ← lift (i5 ||| i6)
  let i8 ← i7 >>> shift
  let i9 ← lift (UScalar.cast .U8 i8)
  ok (i9 &&& 31#u8)

/-- [glaze_helped::dealt::deal::read_residues]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.read_residues_loop.body
  (r : pingo.wire.Reader) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec dealt.fp.Fp)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Fp) × Bool) ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec
    dealt.fp.Fp) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r.b, r.at, out, fine))
  | some i =>
    let w := Array.repeat 10#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut w)
    let i1 ← dealt.fp.BYTES * i
    let i2 ← i + 1#usize
    let i3 ← dealt.fp.BYTES * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let w1 := to_slice_mut_back s2
    let o1 ← dealt.fp.Fp.decode w1
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some x =>
      let out1 ← alloc.vec.Vec.push out x
      ok (cont (iter1, out1, fine))

/-- [glaze_helped::dealt::deal::read_residues]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.read_residues_loop
  (iter : core.ops.range.Range Std.Usize) (r : pingo.wire.Reader)
  (bytes : Slice Std.U8) (out : alloc.vec.Vec dealt.fp.Fp) (fine : Bool) :
  Result ((Slice Std.U8) × Std.Usize × (alloc.vec.Vec dealt.fp.Fp) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => dealt.deal.read_residues_loop.body r bytes
      iter1 out1 fine1)
    (iter, out, fine)

/-- [glaze_helped::dealt::deal::read_residues]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.read_residues
  (r : pingo.wire.Reader) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec dealt.fp.Fp) pingo.Abort) ×
    pingo.wire.Reader)
  := do
  let i ← dealt.fp.BYTES * count
  let (r1, r2) ← pingo.wire.Reader.take r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := alloc.vec.Vec.with_capacity dealt.fp.Fp count
    let (s, i1, out1, fine) ←
      dealt.deal.read_residues_loop { start := 0#usize, «end» := count } r2 val
        out true
    if fine
    then ok (core.result.Result.Ok out1, { b := s, «at» := i1 })
    else
      ok (core.result.Result.Err pingo.Abort.Malformed, { b := s, «at» := i1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec dealt.fp.Fp) (core.convert.FromSame pingo.Abort)
        residual
    ok (r3, r2)

/-- [glaze_helped::dealt::deal::read_small]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.read_small
  (r : pingo.wire.Reader) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U32) pingo.Abort) ×
    pingo.wire.Reader)
  := do
  let i ← dealt.gf.SMALL * count
  let i1 ← core.num.Usize.div_ceil i 8#usize
  let (r1, r2) ← pingo.wire.Reader.take r i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ← lift (UScalar.cast .U32 dealt.gf.SMALL)
    let r3 ← pingo.wire.unpack val i2 count
    ok (r3, r2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame pingo.Abort) residual
    ok (r3, r2)

/-- [glaze_helped::dealt::deal::{impl core::ops::drop::Drop for glaze_helped::dealt::deal::Points}::drop]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Points.Insts.CoreOpsDropDrop.drop
  (self : dealt.deal.Points) : Result dealt.deal.Points := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes) self.residues
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.small
  ok { residues := v, small := v1 }

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::new]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.new
  (t : Std.Usize) (f : Std.Usize) (a : Std.Usize) (pid : Array Std.U8 64#usize)
  (dealer : Std.Usize) (party : Std.Usize) (purpose : Std.U8)
  (block : Std.Usize) (residues : Std.Usize) (small : Std.Usize) :
  Result dealt.deal.Deal
  := do
  let i ← 2#usize * f
  massert (i < t)
  massert (t <= 31#usize)
  massert (1#usize <= a)
  massert (a <= f)
  massert (dealer < t)
  massert (small <= 64#usize)
  let s ← lift (Array.to_slice pid)
  let label ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let a1 ← pingo.hash.number party
  let s1 ← lift (Array.to_slice a1)
  let label1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 label s1
  let label2 ← alloc.vec.Vec.push label1 purpose
  let a2 ← pingo.hash.number block
  let s2 ← lift (Array.to_slice a2)
  let label3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 label2 s2
  let i1 ← t - 1#usize
  let half ← i1 / 2#usize
  let s3 := alloc.vec.Vec.deref label3
  let prime ←
    dealt.deal.Side.new dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose t
      dealer f a residues s3 0#u8
  let i2 ← t - 1#usize
  let i3 ← i2 - half
  let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize a half
  let s4 := alloc.vec.Vec.deref label3
  let binary ←
    dealt.deal.Side.new
      ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645 t
      dealer i3 i4 small s4 1#u8
  ok { label := label3, dealer, residues, small, t, prime, binary }

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::readers]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.readers
  (self : dealt.deal.Deal) : Result (Slice Std.Usize) := do
  let i := alloc.vec.Vec.len self.prime.readers
  let i1 := alloc.vec.Vec.len self.binary.readers
  if i >= i1
  then ok (alloc.vec.Vec.deref self.prime.readers)
  else ok (alloc.vec.Vec.deref self.binary.readers)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::reader]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.reader
  (self : dealt.deal.Deal) (p : Std.Usize) : Result (Option Std.Usize) := do
  let i ← p + self.t
  let i1 ← i - self.dealer
  let i2 ← i1 - 1#usize
  let i3 ← i2 % self.t
  if p < self.t
  then
    let s ← dealt.deal.Deal.readers self
    let i4 := Slice.len s
    if i3 < i4
    then ok (some i3)
    else ok none
  else ok none

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::listing_len]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.listing_len
  (self : dealt.deal.Deal) : Result Std.Usize := do
  let i ←
    dealt.deal.Side.listed
      dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose self.prime
  let i1 ← dealt.fp.BYTES * i
  let i2 ←
    dealt.deal.Side.listed
      ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645
      self.binary
  let i3 ← dealt.gf.SMALL * i2
  let i4 ← core.num.Usize.div_ceil i3 8#usize
  i1 + i4

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::part_len]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.part_len
  (self : dealt.deal.Deal) (receiver : Std.Usize) : Result Std.Usize := do
  let o ← dealt.deal.Deal.reader self receiver
  let b := core.option.Option.is_none o
  if b
  then ok 0#usize
  else
    let v ←
      dealt.deal.Side.reads
        dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose self.prime
        receiver
    let prime := alloc.vec.Vec.len v
    let v1 ←
      dealt.deal.Side.reads
        ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645
        self.binary receiver
    let binary := alloc.vec.Vec.len v1
    let i ← dealt.fp.BYTES * prime
    let i1 ← dealt.gf.SMALL * binary
    let i2 ← core.num.Usize.div_ceil i1 8#usize
    let i3 ← i + i2
    let s ← dealt.deal.Deal.readers self
    let i4 := Slice.len s
    let i5 ← pingo.tree.depth i4
    let i6 ← 64#usize * i5
    i3 + i6

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::part]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Deal.part_loop0.body
  (listing : Slice Std.U8)
  (prime : alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let (_, i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Bool)) prime r
    let i1 ← dealt.fp.BYTES * i
    let (_, i2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Bool)) prime r
    let i3 ← i2 + 1#usize
    let i4 ← dealt.fp.BYTES * i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) listing { start := i1, «end» := i4 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::part]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Deal.part_loop0
  (iter : core.ops.range.Range Std.Usize) (listing : Slice Std.U8)
  (prime : alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.deal.Deal.part_loop0.body listing prime iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::part]: loop body 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Deal.part_loop1.body
  (binary : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) (tail : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some r =>
    let (_, i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Bool)) binary r
    let i1 ← dealt.deal.take tail i
    let values1 ← alloc.vec.Vec.push values i1
    ok (cont (iter1, values1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::part]: loop 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Deal.part_loop1
  (iter : core.ops.range.Range Std.Usize)
  (binary : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) (tail : Slice Std.U8)
  (values : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, values1) => dealt.deal.Deal.part_loop1.body binary tail iter1
      values1)
    (iter, values)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::part]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.part
  (self : dealt.deal.Deal) (p : Std.Usize) (listing : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let prime ←
    dealt.deal.Side.reads dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose
      self.prime p
  let binary ←
    dealt.deal.Side.reads
      ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645
      self.binary p
  let s ← dealt.deal.Deal.readers self
  let i := Slice.len s
  let i1 ← pingo.tree.depth i
  let path ← 64#usize * i1
  let i2 := alloc.vec.Vec.len prime
  let i3 ← dealt.fp.BYTES * i2
  let i4 := alloc.vec.Vec.len binary
  let i5 ← i3 + i4
  let i6 ← i5 + path
  let out := alloc.vec.Vec.with_capacity Std.U8 i6
  let i7 := alloc.vec.Vec.len prime
  let out1 ←
    dealt.deal.Deal.part_loop0 { start := 0#usize, «end» := i7 } listing prime
      out
  let i8 ←
    dealt.deal.Side.listed
      dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose self.prime
  let i9 ← dealt.fp.BYTES * i8
  let tail ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) listing
      { start := i9 }
  let i10 := alloc.vec.Vec.len binary
  let values := alloc.vec.Vec.with_capacity Std.U8 i10
  let i11 := alloc.vec.Vec.len binary
  let values1 ←
    dealt.deal.Deal.part_loop1 { start := 0#usize, «end» := i11 } binary tail
      values
  let s1 := alloc.vec.Vec.deref values1
  let out2 ← dealt.deal.pack s1 out1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) values1
  ok out2

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::leaf]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.leaf
  (self : dealt.deal.Deal) (p : Std.Usize) (part : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s := alloc.vec.Vec.deref self.label
  let a ← pingo.hash.number p
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, part ]))
  pingo.hash.digest (Rust.toStr "pingo/dealt-part") s2

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::node]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.node
  (self : dealt.deal.Deal) («at» : Std.Usize) (left : Array Std.U8 64#usize)
  (right : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s := alloc.vec.Vec.deref self.label
  let i ← lift (UScalar.cast .U32 «at»)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice left)
  let s3 ← lift (Array.to_slice right)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  pingo.hash.digest (Rust.toStr "pingo/dealt-node") s4

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::top]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.top
  (self : dealt.deal.Deal) (top : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s := alloc.vec.Vec.deref self.label
  let s1 ← lift (Array.to_slice top)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  pingo.hash.digest (Rust.toStr "pingo/dealt-root") s2

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::tree]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Deal.tree_loop0.body
  (self : dealt.deal.Deal) (listing : Slice Std.U8) (readers : Slice Std.Usize)
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (nodes : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8 64#usize)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, nodes))
  | some i =>
    let i1 ← Slice.index_usize readers i
    let v ← dealt.deal.Deal.part self i1 listing
    let parts1 ← alloc.vec.Vec.push parts v
    let i2 ← Slice.index_usize readers i
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parts1 i
    let s := alloc.vec.Vec.deref v1
    let a ← dealt.deal.Deal.leaf self i2 s
    let i3 ← width + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) nodes i3
    let nodes1 := index_mut_back a
    ok (cont (iter1, parts1, nodes1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::tree]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Deal.tree_loop0
  (iter : core.ops.range.Range Std.Usize) (self : dealt.deal.Deal)
  (listing : Slice Std.U8) (readers : Slice Std.Usize) (width : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (nodes : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)))
  := do
  loop
    (fun (iter1, parts1, nodes1) => dealt.deal.Deal.tree_loop0.body self
      listing readers width iter1 parts1 nodes1)
    (iter, parts, nodes)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::tree]: loop body 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Deal.tree_loop1.body
  (self : dealt.deal.Deal)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (nodes : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec (Array Std.U8 64#usize))) (alloc.vec.Vec
    (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done nodes)
  | some «at» =>
    let i ← 2#usize * «at»
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) nodes i
    let i1 ← 2#usize * «at»
    let i2 ← i1 + 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) nodes i2
    let a2 ← dealt.deal.Deal.node self «at» a a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) nodes «at»
    let nodes1 := index_mut_back a2
    ok (cont (iter1, nodes1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::tree]: loop 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Deal.tree_loop1
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (self : dealt.deal.Deal) (nodes : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, nodes1) => dealt.deal.Deal.tree_loop1.body self iter1 nodes1)
    (iter, nodes)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::tree]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.tree
  (self : dealt.deal.Deal) (listing : Slice Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)))
  := do
  let readers ← dealt.deal.Deal.readers self
  let i := Slice.len readers
  let i1 ← pingo.tree.depth i
  let width ← 1#usize <<< i1
  let i2 := Slice.len readers
  let parts := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i2
  let a := Array.repeat 64#usize 0#u8
  let i3 ← 2#usize * width
  let nodes ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      i3
  let i4 := Slice.len readers
  let (parts1, nodes1) ←
    dealt.deal.Deal.tree_loop0 { start := 0#usize, «end» := i4 } self listing
      readers width parts nodes
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 1#usize, «end» := width }
  let nodes2 ← dealt.deal.Deal.tree_loop1 iter self nodes1
  ok (parts1, nodes2)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::parts]: loop body 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Deal.parts_loop0_loop0.body
  (nodes : alloc.vec.Vec (Array Std.U8 64#usize)) («to» : Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  if «at» > 1#usize
  then
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out «to»
    let i ← lift («at» ^^^ 1#usize)
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) nodes i
    let s ← lift (Array.to_slice a)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let at1 ← «at» / 2#usize
    let out1 := index_mut_back v1
    ok (cont (out1, at1))
  else ok (done out)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::parts]: loop 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Deal.parts_loop0_loop0
  (nodes : alloc.vec.Vec (Array Std.U8 64#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («to» : Std.Usize)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (out1, at1) => dealt.deal.Deal.parts_loop0_loop0.body nodes «to» out1
      at1)
    (out, «at»)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::parts]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Deal.parts_loop0.body
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize)
  (s : dealt.deal.Side dealt.fp.Fp dealt.fp.Fp dealt.fp.Fp dealt.fp.Loose)
  (s1 : dealt.deal.Side (Array Std.U64 5#usize) Std.U8 (Array (Array Std.U64
  5#usize) 12#usize) (Array Std.U64 5#usize))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (nodes : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i4 =>
    let s2 ←
      dealt.deal.Deal.readers
        {
          label := v,
          dealer := i,
          residues := i1,
          small := i2,
          t := i3,
          prime := s,
          binary := s1
        }
    let «to» ← Slice.index_usize s2 i4
    let i5 := alloc.vec.Vec.len nodes
    let i6 ← i5 / 2#usize
    let «at» ← i6 + i4
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out «to»
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parts i4
    let s3 := alloc.vec.Vec.deref v2
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s3
    let out1 := index_mut_back v3
    let out2 ← dealt.deal.Deal.parts_loop0_loop0 nodes out1 «to» «at»
    ok (cont (iter1, out2))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::parts]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Deal.parts_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (s : dealt.deal.Side dealt.fp.Fp dealt.fp.Fp dealt.fp.Fp dealt.fp.Loose)
  (s1 : dealt.deal.Side (Array Std.U64 5#usize) Std.U8 (Array (Array Std.U64
  5#usize) 12#usize) (Array Std.U64 5#usize))
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (nodes : alloc.vec.Vec (Array Std.U8 64#usize))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => dealt.deal.Deal.parts_loop0.body v i i1 i2 i3 s s1
      parts nodes iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::parts]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.parts
  (self : dealt.deal.Deal) (listing : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) pingo.Abort)
  := do
  let r ← pingo.wire.Reader.new listing
  let i ←
    dealt.deal.Side.listed
      dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose self.prime
  let (r1, r2) ← dealt.deal.read_residues r i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ←
      dealt.deal.Side.listed
        ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645
        self.binary
    let (r3, r4) ← dealt.deal.read_small r2 i1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r5 ← pingo.wire.Reader.done r4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let p ← dealt.deal.Deal.tree self listing
        let out ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            (alloc.vec.Vec.new Std.U8) self.t
        let (parts, nodes) := p
        let i2 := alloc.vec.Vec.len parts
        let out1 ←
          dealt.deal.Deal.parts_loop0 { start := 0#usize, «end» := i2 }
            self.label self.dealer self.residues self.small self.t self.prime
            self.binary parts nodes out
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) nodes 1#usize
        let a1 ← dealt.deal.Deal.top self a
        ok (core.result.Result.Ok (a1, out1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 64#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
          (core.convert.FromSame pingo.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 64#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        (core.convert.FromSame pingo.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
      (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::rooted]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Deal.rooted_loop.body
  (self : dealt.deal.Deal) (part : Slice Std.U8) (cut : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U8 64#usize)
  («at» : Std.Usize) (other : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × Std.Usize × (Array Std.U8 64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some step =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut other)
    let i ← 64#usize * step
    let i1 ← cut + i
    let i2 ← step + 1#usize
    let i3 ← 64#usize * i2
    let i4 ← cut + i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) part { start := i1, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let i5 ← «at» % 2#usize
    let (other1, h1) ←
      if i5 = 0#usize
      then
        do
        let i6 ← «at» / 2#usize
        let other2 := to_slice_mut_back s2
        let h2 ← dealt.deal.Deal.node self i6 h other2
        ok (other2, h2)
      else
        do
        let i6 ← «at» / 2#usize
        let other2 := to_slice_mut_back s2
        let h2 ← dealt.deal.Deal.node self i6 other2 h
        ok (other2, h2)
    let at1 ← «at» / 2#usize
    ok (cont (iter1, h1, at1, other1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::rooted]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Deal.rooted_loop
  (iter : core.ops.range.Range Std.Usize) (self : dealt.deal.Deal)
  (part : Slice Std.U8) (cut : Std.Usize) (h : Array Std.U8 64#usize)
  («at» : Std.Usize) (other : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, h1, at1, other1) => dealt.deal.Deal.rooted_loop.body self part
      cut iter1 h1 at1 other1)
    (iter, h, «at», other)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::rooted]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.rooted
  (self : dealt.deal.Deal) (p : Std.Usize) (i : Std.Usize)
  (root : Array Std.U8 64#usize) (part : Slice Std.U8) :
  Result Bool
  := do
  let s ← dealt.deal.Deal.readers self
  let i1 := Slice.len s
  let steps ← pingo.tree.depth i1
  let i2 := Slice.len part
  let i3 ← 64#usize * steps
  let cut ← i2 - i3
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) part { «end» := cut }
  let h ← dealt.deal.Deal.leaf self p s1
  let i4 ← 1#usize <<< steps
  let «at» ← i4 + i
  let other := Array.repeat 64#usize 0#u8
  let h1 ←
    dealt.deal.Deal.rooted_loop { start := 0#usize, «end» := steps } self part
      cut h «at» other
  let a ← dealt.deal.Deal.top self h1
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a root

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::points]: loop body 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Deal.points_loop0.body
  (prime : alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  (values : alloc.vec.Vec dealt.fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Fp)) (alloc.vec.Vec dealt.fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let (j, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Bool)) prime x
    let (_, _, minus) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Bool)) prime x
    let f ←
      if minus
      then
        do
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            dealt.fp.Fp) v j
        let f2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            dealt.fp.Fp) values x
        dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f1 f2
      else
        do
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            dealt.fp.Fp) v j
        let f2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            dealt.fp.Fp) values x
        dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.fp.Fp) v j
    let v1 := index_mut_back f
    ok (cont (iter1, v1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::points]: loop 0:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Deal.points_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec dealt.fp.Fp)
  (prime : alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  (r : pingo.wire.Reader) (values : alloc.vec.Vec dealt.fp.Fp) :
  Result (alloc.vec.Vec dealt.fp.Fp)
  := do
  loop
    (fun (iter1, v1) => dealt.deal.Deal.points_loop0.body prime values iter1
      v1)
    (iter, v)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::points]: loop body 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.deal.Deal.points_loop1.body
  (binary : alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  (small : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) small
        x
    let i1 ← lift (UScalar.cast .U8 i)
    let (i2, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Bool)) binary x
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        i2
    let i4 ← lift (i3 ^^^ i1)
    let v1 := index_mut_back i4
    ok (cont (iter1, v1))

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::points]: loop 1:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.deal.Deal.points_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (binary : alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  (small : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => dealt.deal.Deal.points_loop1.body binary small iter1
      v1)
    (iter, v)

/-- [glaze_helped::dealt::deal::{glaze_helped::dealt::deal::Deal}::points]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Deal.points
  (self : dealt.deal.Deal) (drafts : dealt.deal.Drafts)
  (root : Array Std.U8 64#usize) (part : Slice Std.U8) :
  Result (core.result.Result dealt.deal.Points pingo.Abort)
  := do
  let i := alloc.vec.Vec.len drafts.points.residues
  if i != self.residues
  then ok (core.result.Result.Err pingo.Abort.Refused)
  else
    let i1 := alloc.vec.Vec.len drafts.points.small
    if i1 != self.small
    then ok (core.result.Result.Err pingo.Abort.Refused)
    else
      let i2 := Slice.len part
      let i3 ← dealt.deal.Deal.part_len self drafts.me
      if i2 != i3
      then ok (core.result.Result.Err pingo.Abort.Malformed)
      else
        let o ← dealt.deal.Deal.reader self drafts.me
        match o with
        | none => ok (core.result.Result.Ok drafts.points)
        | some i4 =>
          let prime ←
            dealt.deal.Side.reads
              dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose self.prime
              drafts.me
          let binary ←
            dealt.deal.Side.reads
              ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645
              self.binary drafts.me
          let r ← pingo.wire.Reader.new part
          let i5 := alloc.vec.Vec.len prime
          let (r1, r2) ← dealt.deal.read_residues r i5
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let i6 := alloc.vec.Vec.len binary
            let (r3, r4) ← dealt.deal.read_small r2 i6
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let b ← dealt.deal.Deal.rooted self drafts.me i4 root part
              if b
              then
                let i7 := alloc.vec.Vec.len prime
                let v ←
                  dealt.deal.Deal.points_loop0
                    { start := 0#usize, «end» := i7 } drafts.points.residues
                    prime r4 val
                let i8 := alloc.vec.Vec.len binary
                let v1 ←
                  dealt.deal.Deal.points_loop1
                    { start := 0#usize, «end» := i8 } drafts.points.small
                    binary val1
                ok (core.result.Result.Ok { residues := v, small := v1 })
              else ok (core.result.Result.Err pingo.Abort.Test)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                dealt.deal.Points (core.convert.FromSame pingo.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              dealt.deal.Points (core.convert.FromSame pingo.Abort) residual

end glaze_helped
