-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
import Rust.PingoHelpedDealt.Funs.DealtFp
import Rust.PingoHelpedDealt.Funs.DealtGf
import Rust.PingoHelpedDealt.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::wedge::pascal]: loop body 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.pascal_loop0_loop0.body
  (n : Std.Usize) (out : Array (Array Std.U32 32#usize) 32#usize)
  (k : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U32 32#usize) 32#usize) × Std.Usize)
    (Array (Array Std.U32 32#usize) 32#usize))
  := do
  if k <= n
  then
    let i ← n - 1#usize
    let i1 ← k - 1#usize
    let a ← Array.index_usize out i
    let i2 ← Array.index_usize a i1
    let i3 ← n - 1#usize
    let a1 ← Array.index_usize out i3
    let i4 ← Array.index_usize a1 k
    let i5 ← i2 + i4
    let (a2, index_mut_back) ← Array.index_mut_usize out n
    let a3 ← Array.update a2 k i5
    let k1 ← k + 1#usize
    let a4 := index_mut_back a3
    ok (cont (a4, k1))
  else ok (done out)

/-- [glaze_helped::dealt::wedge::pascal]: loop 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.pascal_loop0_loop0
  (out : Array (Array Std.U32 32#usize) 32#usize) (n : Std.Usize)
  (k : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 32#usize)
  := do
  loop
    (fun (out1, k1) => dealt.wedge.pascal_loop0_loop0.body n out1 k1)
    (out, k)

/-- [glaze_helped::dealt::wedge::pascal]: loop body 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.pascal_loop0.body
  (out : Array (Array Std.U32 32#usize) 32#usize) (n : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U32 32#usize) 32#usize) × Std.Usize)
    (Array (Array Std.U32 32#usize) 32#usize))
  := do
  if n < 32#usize
  then
    let (a, index_mut_back) ← Array.index_mut_usize out n
    let a1 ← Array.update a 0#usize 1#u32
    let a2 := index_mut_back a1
    let out1 ← dealt.wedge.pascal_loop0_loop0 a2 n 1#usize
    let n1 ← n + 1#usize
    ok (cont (out1, n1))
  else ok (done out)

/-- [glaze_helped::dealt::wedge::pascal]: loop 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.pascal_loop0
  (out : Array (Array Std.U32 32#usize) 32#usize) (n : Std.Usize) :
  Result (Array (Array Std.U32 32#usize) 32#usize)
  := do
  loop
    (fun (out1, n1) => dealt.wedge.pascal_loop0.body out1 n1)
    (out, n)

/-- [glaze_helped::dealt::wedge::pascal]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.pascal : Result (Array (Array Std.U32 32#usize) 32#usize) := do
  let a := Array.repeat 32#usize 0#u32
  let out := Array.repeat 32#usize a
  dealt.wedge.pascal_loop0 out 0#usize

/-- [glaze_helped::dealt::wedge::PASCAL]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.wedge.PASCAL : Result (Array (Array Std.U32 32#usize) 32#usize) :=
  dealt.wedge.pascal

/-- [glaze_helped::dealt::wedge::choose]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.choose (n : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  let a ← dealt.wedge.PASCAL
  let a1 ← Array.index_usize a n
  let i ← Array.index_usize a1 k
  ok (UScalar.cast .Usize i)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::weights]: loop body 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.Wedge.weights_loop0.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (v : alloc.vec.Vec Clause0_Scalar) (x : Clause0_Scalar)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Clause0_Scalar)
  (run : Clause0_Scalar) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Scalar) × Clause0_Scalar) (alloc.vec.Vec Clause0_Scalar))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) out j
    let t1 ← CellInst.product t run
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) out j
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) v j
    let t3 ← CellInst.gap x t2
    let run1 ← CellInst.product run t3
    let out1 := index_mut_back t1
    ok (cont (iter1, out1, run1))

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::weights]: loop 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.Wedge.weights_loop0
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Clause0_Scalar) (x : Clause0_Scalar)
  (out : alloc.vec.Vec Clause0_Scalar) (run : Clause0_Scalar) :
  Result (alloc.vec.Vec Clause0_Scalar)
  := do
  loop
    (fun (iter1, out1, run1) => dealt.wedge.Wedge.weights_loop0.body CellInst v
      x iter1 out1 run1)
    (iter, out, run)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::weights]: loop body 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.Wedge.weights_loop1.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (v : alloc.vec.Vec Clause0_Scalar) (x : Clause0_Scalar)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (out : alloc.vec.Vec Clause0_Scalar) (run : Clause0_Scalar) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec Clause0_Scalar) × Clause0_Scalar)
    (alloc.vec.Vec Clause0_Scalar))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some j =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) out j
    let t1 ← CellInst.product t run
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) out j
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) v j
    let t3 ← CellInst.gap x t2
    let run1 ← CellInst.product run t3
    let out1 := index_mut_back t1
    ok (cont (iter1, out1, run1))

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::weights]: loop 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.Wedge.weights_loop1
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (v : alloc.vec.Vec Clause0_Scalar) (x : Clause0_Scalar)
  (out : alloc.vec.Vec Clause0_Scalar) (run : Clause0_Scalar) :
  Result (alloc.vec.Vec Clause0_Scalar)
  := do
  loop
    (fun (iter1, out1, run1) => dealt.wedge.Wedge.weights_loop1.body CellInst v
      x iter1 out1 run1)
    (iter, out, run)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::weights]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.Wedge.weights
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum)
  (self : dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum)
  (x : Clause0_Scalar) :
  Result (alloc.vec.Vec Clause0_Scalar)
  := do
  let n := alloc.vec.Vec.len self.points
  let out ←
    alloc.vec.CloneVec.clone CellInst.PublicInst.coremarkerCopyInst.cloneInst
      self.below
  let run ← CellInst.UNIT
  let out1 ←
    dealt.wedge.Wedge.weights_loop0 CellInst { start := 0#usize, «end» := n }
      self.points x out run
  let run1 ← CellInst.UNIT
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := n }
  dealt.wedge.Wedge.weights_loop1 CellInst iter self.points x out1 run1

/-- [glaze_helped::dealt::wedge::denominators]: loop body 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.denominators_loop0_loop0.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (xs : Slice Clause0_Scalar) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Clause0_Scalar) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Scalar)
    Clause0_Scalar)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    if l != j
    then
      let t ← Slice.index_usize xs j
      let t1 ← Slice.index_usize xs l
      let t2 ← CellInst.gap t t1
      let x1 ← CellInst.product x t2
      ok (cont (iter1, x1))
    else ok (cont (iter1, x))

/-- [glaze_helped::dealt::wedge::denominators]: loop 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.denominators_loop0_loop0
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize)
  (xs : Slice Clause0_Scalar) (j : Std.Usize) (x : Clause0_Scalar) :
  Result Clause0_Scalar
  := do
  loop
    (fun (iter1, x1) => dealt.wedge.denominators_loop0_loop0.body CellInst xs j
      iter1 x1)
    (iter, x)

/-- [glaze_helped::dealt::wedge::denominators]: loop body 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.denominators_loop0.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (xs : Slice Clause0_Scalar) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Clause0_Scalar)
  (each : alloc.vec.Vec Clause0_Scalar) (out : alloc.vec.Vec Clause0_Scalar) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Clause0_Scalar ×
    (alloc.vec.Vec Clause0_Scalar) × (alloc.vec.Vec Clause0_Scalar))
    (Clause0_Scalar × (alloc.vec.Vec Clause0_Scalar) × (alloc.vec.Vec
    Clause0_Scalar)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, each, out))
  | some j =>
    let x ← CellInst.UNIT
    let x1 ←
      dealt.wedge.denominators_loop0_loop0 CellInst
        { start := 0#usize, «end» := n } xs j x
    let out1 ← alloc.vec.Vec.push out all
    let each1 ← alloc.vec.Vec.push each x1
    let all1 ← CellInst.product all x1
    ok (cont (iter1, all1, each1, out1))

/-- [glaze_helped::dealt::wedge::denominators]: loop 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.denominators_loop0
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize)
  (xs : Slice Clause0_Scalar) (n : Std.Usize) (all : Clause0_Scalar)
  (each : alloc.vec.Vec Clause0_Scalar) (out : alloc.vec.Vec Clause0_Scalar) :
  Result (Clause0_Scalar × (alloc.vec.Vec Clause0_Scalar) × (alloc.vec.Vec
    Clause0_Scalar))
  := do
  loop
    (fun (iter1, all1, each1, out1) => dealt.wedge.denominators_loop0.body
      CellInst xs n iter1 all1 each1 out1)
    (iter, all, each, out)

/-- [glaze_helped::dealt::wedge::denominators]: loop body 2:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.denominators_loop1.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (each : alloc.vec.Vec Clause0_Scalar)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (all : Clause0_Scalar) (out : alloc.vec.Vec Clause0_Scalar) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × Clause0_Scalar × (alloc.vec.Vec Clause0_Scalar))
    (alloc.vec.Vec Clause0_Scalar))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some j =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) out j
    let t1 ← CellInst.product t all
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) out j
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) each j
    let all1 ← CellInst.product all t2
    let out1 := index_mut_back t1
    ok (cont (iter1, all1, out1))

/-- [glaze_helped::dealt::wedge::denominators]: loop 2:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.denominators_loop1
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (all : Clause0_Scalar) (each : alloc.vec.Vec Clause0_Scalar)
  (out : alloc.vec.Vec Clause0_Scalar) :
  Result (alloc.vec.Vec Clause0_Scalar)
  := do
  loop
    (fun (iter1, all1, out1) => dealt.wedge.denominators_loop1.body CellInst
      each iter1 all1 out1)
    (iter, all, out)

/-- [glaze_helped::dealt::wedge::denominators]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.denominators
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (xs : Slice Clause0_Scalar) :
  Result (alloc.vec.Vec Clause0_Scalar)
  := do
  let n := Slice.len xs
  let all ← CellInst.UNIT
  let each := alloc.vec.Vec.with_capacity Clause0_Scalar n
  let out := alloc.vec.Vec.with_capacity Clause0_Scalar n
  let (all1, each1, out1) ←
    dealt.wedge.denominators_loop0 CellInst { start := 0#usize, «end» := n } xs
      n all each out
  let all2 ← CellInst.inverse all1
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := n }
  dealt.wedge.denominators_loop1 CellInst iter all2 each1 out1

/-- [glaze_helped::dealt::wedge::next]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.next (set : Std.U32) : Result Std.U32 := do
  if set = 0#u32
  then ok 0#u32
  else
    let low ← core.num.U32.trailing_zeros set
    let i ← core.num.U32.wrapping_neg set
    let i1 ← lift (set &&& i)
    let up ← set + i1
    let i2 ← lift (set ^^^ up)
    let i3 ← low + 2#u32
    let i4 ← i2 >>> i3
    ok (up ||| i4)

/-- [glaze_helped::dealt::wedge::rank]: loop body 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.rank_loop.body
  (left : Std.U32) (out : Std.Usize) (k : Std.Usize) :
  Result (ControlFlow (Std.U32 × Std.Usize × Std.Usize) Std.Usize)
  := do
  if left != 0#u32
  then
    let i ← core.num.U32.trailing_zeros left
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← dealt.wedge.choose i1 k
    let out1 ← out + i2
    let i3 ← left - 1#u32
    let left1 ← lift (left &&& i3)
    let k1 ← k + 1#usize
    ok (cont (left1, out1, k1))
  else ok (done out)

/-- [glaze_helped::dealt::wedge::rank]: loop 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.rank_loop
  (left : Std.U32) (out : Std.Usize) (k : Std.Usize) : Result Std.Usize := do
  loop
    (fun (left1, out1, k1) => dealt.wedge.rank_loop.body left1 out1 k1)
    (left, out, k)

/-- [glaze_helped::dealt::wedge::rank]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.wedge.rank (set : Std.U32) : Result Std.Usize := do
  dealt.wedge.rank_loop set 0#usize 1#usize

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Table}::new]: loop body 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.Table.new_loop0_loop0.body
  (set : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (moves : alloc.vec.Vec (Std.U32 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × Std.U8))) (alloc.vec.Vec (Std.U32 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done moves)
  | some i =>
    let i1 ← set >>> i
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 0#u32
    then
      let i3 ← set >>> i
      let i4 ← core.num.U32.count_ones i3
      let odd ← i4 % 2#u32
      let i5 ← 1#u32 <<< i
      let i6 ← lift (set ||| i5)
      let i7 ← dealt.wedge.rank i6
      let i8 ← lift (UScalar.cast .U32 i7)
      let i9 ← lift (UScalar.cast .U8 i)
      let i10 ← 2#u8 * i9
      let i11 ← lift (UScalar.cast .U8 odd)
      let i12 ← i10 + i11
      let moves1 ← alloc.vec.Vec.push moves (i8, i12)
      ok (cont (iter1, moves1))
    else ok (cont (iter1, moves))

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Table}::new]: loop 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.Table.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (moves : alloc.vec.Vec (Std.U32 × Std.U8)) (set : Std.U32) :
  Result (alloc.vec.Vec (Std.U32 × Std.U8))
  := do
  loop
    (fun (iter1, moves1) => dealt.wedge.Table.new_loop0_loop0.body set iter1
      moves1)
    (iter, moves)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Table}::new]: loop body 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.Table.new_loop0.body
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (starts : alloc.vec.Vec Std.U32) (moves : alloc.vec.Vec (Std.U32 × Std.U8))
  (set : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (Std.U32 × Std.U8)) × Std.U32) ((alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (Std.U32 × Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (starts, moves))
  | some _ =>
    let i := alloc.vec.Vec.len moves
    let i1 ← lift (UScalar.cast .U32 i)
    let starts1 ← alloc.vec.Vec.push starts i1
    let moves1 ←
      dealt.wedge.Table.new_loop0_loop0 { start := 0#usize, «end» := s } moves
        set
    let set1 ← dealt.wedge.next set
    ok (cont (iter1, starts1, moves1, set1))

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Table}::new]: loop 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.Table.new_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize)
  (starts : alloc.vec.Vec Std.U32) (moves : alloc.vec.Vec (Std.U32 × Std.U8))
  (set : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Std.U32 × Std.U8)))
  := do
  loop
    (fun (iter1, starts1, moves1, set1) => dealt.wedge.Table.new_loop0.body s
      iter1 starts1 moves1 set1)
    (iter, starts, moves, set)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Table}::new]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.Table.new
  (m : Std.Usize) (s : Std.Usize) (k : Std.Usize) :
  Result dealt.wedge.Table
  := do
  let count ←
    if k = 0#usize
    then ok 0#usize
    else do
         let i ← m - 1#usize
         let i1 ← k - 1#usize
         dealt.wedge.choose i i1
  let i ← count + 1#usize
  let starts := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← count * s
  let moves := alloc.vec.Vec.with_capacity (Std.U32 × Std.U8) i1
  let set ←
    if k = 0#usize
    then ok 0#u32
    else do
         let i2 ← k - 1#usize
         let i3 ← 1#u32 <<< i2
         i3 - 1#u32
  let (starts1, moves1) ←
    dealt.wedge.Table.new_loop0 { start := 0#usize, «end» := count } s starts
      moves set
  let i2 := alloc.vec.Vec.len moves1
  let i3 ← lift (UScalar.cast .U32 i2)
  let starts2 ← alloc.vec.Vec.push starts1 i3
  ok { starts := starts2, moves := moves1 }

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop body 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.Wedge.new_loop0_loop0.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (t : Std.Usize) (dealer : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (symbols : alloc.vec.Vec Std.Usize)
  (points : alloc.vec.Vec Clause0_Scalar) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Clause0_Scalar)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Clause0_Scalar)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (symbols, points))
  | some p =>
    if p != dealer
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          symbols p
      if i = t
      then
        let i1 := alloc.vec.Vec.len points
        let symbol ← s + i1
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) symbols p
        let t1 ← CellInst.point p
        let points1 ← alloc.vec.Vec.push points t1
        let symbols1 := index_mut_back symbol
        ok (cont (iter1, symbols1, points1))
      else ok (cont (iter1, symbols, points))
    else ok (cont (iter1, symbols, points))

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop 1:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.Wedge.new_loop0_loop0
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (dealer : Std.Usize) (s : Std.Usize) (symbols : alloc.vec.Vec Std.Usize)
  (points : alloc.vec.Vec Clause0_Scalar) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Clause0_Scalar))
  := do
  loop
    (fun (iter1, symbols1, points1) => dealt.wedge.Wedge.new_loop0_loop0.body
      CellInst t dealer s iter1 symbols1 points1)
    (iter, symbols, points)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop body 3:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.Wedge.new_loop0_loop1_loop0.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (s : Std.Usize) (i : Std.Usize)
  (weights : alloc.vec.Vec Clause0_Scalar)
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec Clause0_Scalar) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Scalar)) (alloc.vec.Vec Clause0_Scalar))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some r =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) weights r
    let t1 ← CellInst.neg t
    let i1 ← s * r
    let i2 ← i1 + i
    let i3 ← 2#usize * i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) columns i3
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) weights r
    let columns1 := index_mut_back t1
    let i4 ← s * r
    let i5 ← i4 + i
    let i6 ← 2#usize * i5
    let i7 ← i6 + 1#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        Clause0_Scalar) columns1 i7
    let columns2 := index_mut_back1 t2
    ok (cont (iter1, columns2))

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop 3:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.Wedge.new_loop0_loop1_loop0
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize) (s : Std.Usize)
  (columns : alloc.vec.Vec Clause0_Scalar) (i : Std.Usize)
  (weights : alloc.vec.Vec Clause0_Scalar) :
  Result (alloc.vec.Vec Clause0_Scalar)
  := do
  loop
    (fun (iter1, columns1) => dealt.wedge.Wedge.new_loop0_loop1_loop0.body
      CellInst s i weights iter1 columns1)
    (iter, columns)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop body 2:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.Wedge.new_loop0_loop1.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (t : Std.Usize) (dealer : Std.Usize) (a : Std.Usize)
  (u : Slice Std.Usize) (s : Std.Usize) (symbols : alloc.vec.Vec Std.Usize)
  (points : alloc.vec.Vec Clause0_Scalar)
  (below : alloc.vec.Vec Clause0_Scalar) (low : dealt.wedge.Table)
  (iter : core.ops.range.Range Std.Usize)
  (columns : alloc.vec.Vec Clause0_Scalar) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Clause0_Scalar)) (alloc.vec.Vec Clause0_Scalar))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done columns)
  | some i =>
    let i1 ← Slice.index_usize u i
    let t1 ← CellInst.point i1
    let weights ←
      dealt.wedge.Wedge.weights CellInst
        { t, dealer, s, a, symbols, points, below, columns, low } t1
    let i2 := alloc.vec.Vec.len weights
    let v ←
      dealt.wedge.Wedge.new_loop0_loop1_loop0 CellInst
        { start := 0#usize, «end» := i2 } s columns i weights
    ok (cont (iter1, v))

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop 2:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.Wedge.new_loop0_loop1
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (dealer : Std.Usize) (a : Std.Usize) (u : Slice Std.Usize) (s : Std.Usize)
  (symbols : alloc.vec.Vec Std.Usize) (points : alloc.vec.Vec Clause0_Scalar)
  (below : alloc.vec.Vec Clause0_Scalar)
  (columns : alloc.vec.Vec Clause0_Scalar) (low : dealt.wedge.Table) :
  Result (alloc.vec.Vec Clause0_Scalar)
  := do
  loop
    (fun (iter1, columns1) => dealt.wedge.Wedge.new_loop0_loop1.body CellInst t
      dealer a u s symbols points below low iter1 columns1)
    (iter, columns)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop body 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.Wedge.new_loop0.body
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (t : Std.Usize) (dealer : Std.Usize) (a : Std.Usize)
  (u : Slice Std.Usize) (s : Std.Usize) (points : alloc.vec.Vec Clause0_Scalar)
  (iter : core.ops.range.Range Std.Usize) (symbols : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Clause0_Scalar) ×
    (alloc.vec.Vec Clause0_Scalar) × (alloc.vec.Vec Clause0_Scalar) ×
    dealt.wedge.Table))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let (symbols1, points1) ←
      dealt.wedge.Wedge.new_loop0_loop0 CellInst
        { start := 0#usize, «end» := t } t dealer s symbols points
    let s1 := alloc.vec.Vec.deref points1
    let below ← dealt.wedge.denominators CellInst s1
    let i ← t - 1#usize
    let i1 ← a - 1#usize
    let low ← dealt.wedge.Table.new i s i1
    let i2 ← 2#usize * s
    let i3 := alloc.vec.Vec.len points1
    let i4 ← i2 * i3
    let t1 ← CellInst.ORIGIN
    let columns ←
      alloc.vec.from_elem CellInst.PublicInst.coremarkerCopyInst.cloneInst t1
        i4
    let v ←
      dealt.wedge.Wedge.new_loop0_loop1 CellInst
        { start := 0#usize, «end» := s } t dealer a u s symbols1 points1 below
        columns low
    ok (done (symbols1, points1, below, v, low))
  | some i =>
    let i1 ← Slice.index_usize u i
    massert (i1 != dealer)
    let i2 ← Slice.index_usize u i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        symbols i2
    massert (i3 = t)
    let i4 ← Slice.index_usize u i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        symbols i4
    let symbols1 := index_mut_back i
    ok (cont (iter1, symbols1))

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]: loop 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.Wedge.new_loop0
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (dealer : Std.Usize) (a : Std.Usize) (u : Slice Std.Usize) (s : Std.Usize)
  (symbols : alloc.vec.Vec Std.Usize) (points : alloc.vec.Vec Clause0_Scalar) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Clause0_Scalar) ×
    (alloc.vec.Vec Clause0_Scalar) × (alloc.vec.Vec Clause0_Scalar) ×
    dealt.wedge.Table)
  := do
  loop
    (fun (iter1, symbols1) => dealt.wedge.Wedge.new_loop0.body CellInst t
      dealer a u s points iter1 symbols1)
    (iter, symbols)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::new]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.Wedge.new
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum) (t : Std.Usize) (dealer : Std.Usize) (degree : Std.Usize)
  (a : Std.Usize) (u : Slice Std.Usize) :
  Result (dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum)
  := do
  let s := Slice.len u
  massert (t <= 31#usize)
  massert (dealer < t)
  let i ← s + degree
  let i1 ← i + 2#usize
  massert (i1 = t)
  massert (1#usize <= a)
  let i2 ← s + 1#usize
  massert (a <= i2)
  let symbols ← alloc.vec.from_elem core.clone.CloneUsize t t
  let i3 ← degree + 1#usize
  let points := alloc.vec.Vec.with_capacity Clause0_Scalar i3
  let (v, v1, v2, v3, t1) ←
    dealt.wedge.Wedge.new_loop0 CellInst { start := 0#usize, «end» := s } t
      dealer a u s symbols points
  ok
    {
      t,
      dealer,
      s,
      a,
      symbols := v,
      points := v1,
      below := v2,
      columns := v3,
      low := t1
    }

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::listed]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.Wedge.listed
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum)
  (self : dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum) :
  Result Std.Usize
  := do
  dealt.wedge.choose self.s self.a

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::sharings]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.Wedge.sharings
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum)
  (self : dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum) :
  Result Std.Usize
  := do
  let i ← self.a - 1#usize
  dealt.wedge.choose self.s i

/-- [glaze_helped::dealt::wedge::odd_below]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.odd_below (set : Std.U32) (x : Std.Usize) : Result Bool := do
  let i ← 1#u32 <<< x
  let i1 ← i - 1#u32
  let i2 ← lift (set &&& i1)
  let i3 ← core.num.U32.count_ones i2
  let i4 ← i3 % 2#u32
  ok (i4 = 1#u32)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]: loop body 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.wedge.Wedge.reads_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) (set : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × Bool)) × Std.U32) (alloc.vec.Vec (Std.Usize ×
    Std.Usize × Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← set >>> i
    let i2 ← lift (i1 &&& 1#u32)
    let out1 ←
      if i2 = 0#u32
      then
        do
        let i3 ← 1#u32 <<< i
        let i4 ← lift (set ||| i3)
        let i5 ← dealt.wedge.rank i4
        let b ← dealt.wedge.odd_below set i
        alloc.vec.Vec.push out (j, i5, b)
      else ok out
    let set1 ← dealt.wedge.next set
    ok (cont (iter1, out1, set1))

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]: loop 0:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.wedge.Wedge.reads_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize × Bool)) (set : Std.U32) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  := do
  loop
    (fun (iter1, out1, set1) => dealt.wedge.Wedge.reads_loop.body i iter1 out1
      set1)
    (iter, out, set)

/-- [glaze_helped::dealt::wedge::{glaze_helped::dealt::wedge::Wedge<C, Clause0_Scalar, Clause0_Ready, Clause0_Sum>}::reads]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.wedge.Wedge.reads
  {C : Type} {Clause0_Scalar : Type} {Clause0_Ready : Type} {Clause0_Sum :
  Type} (CellInst : dealt.wedge.Cell C Clause0_Scalar Clause0_Ready
  Clause0_Sum)
  (self : dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready Clause0_Sum)
  (p : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Bool))
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.symbols p
  let i1 ← self.a - 1#usize
  let i2 ← 1#u32 <<< i1
  let set ← i2 - 1#u32
  let i3 ←
    if i < self.s
    then dealt.wedge.Wedge.sharings CellInst self
    else ok 0#usize
  dealt.wedge.Wedge.reads_loop { start := 0#usize, «end» := i3 } i
    (alloc.vec.Vec.new (Std.Usize × Std.Usize × Bool)) set

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::inverse]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.inverse
  (a : Std.U8) : Result Std.U8 := do
  dealt.gf.inverse a

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::product]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.product
  (a : Std.U8) (b : Std.U8) : Result Std.U8 := do
  dealt.gf.mul a b

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::gap]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.gap
  (a : Std.U8) (b : Std.U8) : Result Std.U8 := do
  ok (a ^^^ b)

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::neg]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.neg
  (a : Std.U8) : Result Std.U8 := do
  ok a

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::point]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.point
  (place : Std.Usize) : Result Std.U8 := do
  let i ← lift (UScalar.cast .U8 place)
  i + 1#u8

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::close]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.close
  (sum : Array Std.U64 5#usize) : Result (Array Std.U64 5#usize) := do
  ok sum

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::plus]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus
  (self : Array Std.U64 5#usize) (b : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize self 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← Array.index_usize self 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← Array.index_usize self 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 ^^^ i10)
  let i12 ← Array.index_usize self 4#usize
  let i13 ← Array.index_usize b 4#usize
  let i14 ← lift (i12 ^^^ i13)
  ok (Array.make 5#usize [ i2, i5, i8, i11, i14 ])

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::apply]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.apply
  (x : Array (Array Std.U64 5#usize) 12#usize) (a : Std.U8) :
  Result (Array Std.U64 5#usize)
  := do
  let i ← lift (a &&& 7#u8)
  let i1 ← lift (UScalar.cast .Usize i)
  let a1 ← Array.index_usize x i1
  let i2 ← a >>> 3#i32
  let i3 ← lift (i2 &&& 3#u8)
  let i4 ← lift (UScalar.cast .Usize i3)
  let i5 ← 8#usize + i4
  let a2 ← Array.index_usize x i5
  ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus a1
    a2

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::gather]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.gather
  (sum : Array Std.U64 5#usize) (x : Array (Array Std.U64 5#usize) 12#usize)
  (a : Std.U8) :
  Result (Array Std.U64 5#usize)
  := do
  let a1 ←
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.apply
      x a
  ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus
    sum a1

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::open]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.open
  (self : Array Std.U64 5#usize) : Result (Array Std.U64 5#usize) := do
  ok self

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::ZERO]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.ZERO
  : Array Std.U64 5#usize :=
  Array.repeat 5#usize 0#u64

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::ready]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.ready
  (self : Array Std.U64 5#usize) :
  Result (Array (Array Std.U64 5#usize) 12#usize)
  := do
  let out :=
    Array.repeat 12#usize
      ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.ZERO
  let out1 ← Array.update out 1#usize self
  let a ← Array.index_usize out1 1#usize
  let a1 ← dealt.gf.double a
  let out2 ← Array.update out1 2#usize a1
  let a2 ← Array.index_usize out2 2#usize
  let a3 ← dealt.gf.double a2
  let out3 ← Array.update out2 4#usize a3
  let a4 ← Array.index_usize out3 4#usize
  let a5 ← dealt.gf.double a4
  let out4 ← Array.update out3 9#usize a5
  let a6 ← Array.index_usize out4 9#usize
  let a7 ← dealt.gf.double a6
  let out5 ← Array.update out4 10#usize a7
  let a8 ← Array.index_usize out5 1#usize
  let a9 ← Array.index_usize out5 2#usize
  let a10 ←
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus
      a8 a9
  let out6 ← Array.update out5 3#usize a10
  let a11 ← Array.index_usize out6 1#usize
  let a12 ← Array.index_usize out6 4#usize
  let a13 ←
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus
      a11 a12
  let out7 ← Array.update out6 5#usize a13
  let a14 ← Array.index_usize out7 2#usize
  let a15 ← Array.index_usize out7 4#usize
  let a16 ←
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus
      a14 a15
  let out8 ← Array.update out7 6#usize a16
  let a17 ← Array.index_usize out8 3#usize
  let a18 ← Array.index_usize out8 4#usize
  let a19 ←
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus
      a17 a18
  let out9 ← Array.update out8 7#usize a19
  let a20 ← Array.index_usize out9 9#usize
  let a21 ← Array.index_usize out9 10#usize
  let a22 ←
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus
      a20 a21
  Array.update out9 11#usize a22

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::minus]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.minus
  (self : Array Std.U64 5#usize) (b : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus
    self b

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::UNIT]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.UNIT
  : Std.U8 :=
  1#u8

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}::ORIGIN]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.ORIGIN
  : Std.U8 :=
  0#u8

/-- Trait implementation: [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Wiped for [u64; 5usize]}]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[reducible]
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeWiped : dealt.wedge.Wiped (Array
  Std.U64 5#usize) := {
  coremarkerCopyInst := Array.Insts.CoreMarkerCopy 5#usize core.marker.CopyU64
  zeroizeZeroizeInst := Array.Insts.ZeroizeZeroize 5#usize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)
}

/-- Trait implementation: [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Public for u8}]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[reducible]
def _root_.glaze_helped.U8.Insts.Glaze_helpedDealtWedgePublic : dealt.wedge.Public Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
}

/-- Trait implementation: [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<u8, [[u64; 5usize]; 12usize], [u64; 5usize]> for [u64; 5usize]}]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[reducible]
def _root_.glaze_helped.ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645 :
  dealt.wedge.Cell (Array Std.U64 5#usize) Std.U8 (Array (Array Std.U64
  5#usize) 12#usize) (Array Std.U64 5#usize) := {
  ZERO := ok
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.ZERO
  ORIGIN := ok
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.ORIGIN
  UNIT := ok
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.UNIT
  coremarkerCopyInst := Array.Insts.CoreMarkerCopy 5#usize core.marker.CopyU64
  zeroizeZeroizeInst := Array.Insts.ZeroizeZeroize 5#usize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)
  PublicInst := U8.Insts.Glaze_helpedDealtWedgePublic
  WipedInst := ArrayU645.Insts.Glaze_helpedDealtWedgeWiped
  plus :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.plus
  minus :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.minus
  ready :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.ready
  apply :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.apply
  «open» :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.open
  gather :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.gather
  close :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.close
  point :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.point
  neg :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.neg
  gap :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.gap
  product :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.product
  inverse :=
    ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.inverse
}

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::inverse]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.inverse
  (a : dealt.fp.Fp) : Result dealt.fp.Fp := do
  dealt.fp.Fp.inverse a

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::product]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.product
  (a : dealt.fp.Fp) (b : dealt.fp.Fp) : Result dealt.fp.Fp := do
  dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul a b

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::gap]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.gap
  (a : dealt.fp.Fp) (b : dealt.fp.Fp) : Result dealt.fp.Fp := do
  dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub a b

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::neg]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.neg
  (a : dealt.fp.Fp) : Result dealt.fp.Fp := do
  dealt.fp.Fp.Insts.CoreOpsArithNegFp.neg a

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::point]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.point
  (place : Std.Usize) : Result dealt.fp.Fp := do
  let i ← lift (UScalar.cast .U64 place)
  let i1 ← i + 1#u64
  dealt.fp.Fp.small i1

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::close]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.close
  (sum : dealt.fp.Loose) : Result dealt.fp.Fp := do
  dealt.fp.Loose.reduce sum

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::gather]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.gather
  (sum : dealt.fp.Loose) (x : dealt.fp.Fp) (a : dealt.fp.Fp) :
  Result dealt.fp.Loose
  := do
  dealt.fp.Loose.with sum x a

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::open]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.open
  (self : dealt.fp.Fp) : Result dealt.fp.Loose := do
  dealt.fp.Loose.of self

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::apply]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.apply
  (x : dealt.fp.Fp) (a : dealt.fp.Fp) : Result dealt.fp.Fp := do
  dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul x a

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::ready]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.ready
  (self : dealt.fp.Fp) : Result dealt.fp.Fp := do
  ok self

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::minus]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.minus
  (self : dealt.fp.Fp) (b : dealt.fp.Fp) : Result dealt.fp.Fp := do
  dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub self b

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::plus]:
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.plus
  (self : dealt.fp.Fp) (b : dealt.fp.Fp) : Result dealt.fp.Fp := do
  dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add self b

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::UNIT]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.UNIT : dealt.fp.Fp :=
  dealt.fp.Fp.ONE

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::ORIGIN]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.ORIGIN
  : dealt.fp.Fp :=
  dealt.fp.Fp.ZERO

/-- [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}::ZERO]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.ZERO : dealt.fp.Fp :=
  dealt.fp.Fp.ZERO

/-- Trait implementation: [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Wiped for glaze_helped::dealt::fp::Loose}]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Loose.Insts.Glaze_helpedDealtWedgeWiped : dealt.wedge.Wiped
  dealt.fp.Loose := {
  coremarkerCopyInst := dealt.fp.Loose.Insts.CoreMarkerCopy
  zeroizeZeroizeInst := zeroize.Zeroize.Blanket
    dealt.fp.Loose.Insts.ZeroizeDefaultIsZeroes
}

/-- Trait implementation: [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Public for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgePublic : dealt.wedge.Public
  dealt.fp.Fp := {
  coremarkerCopyInst := dealt.fp.Fp.Insts.CoreMarkerCopy
}

/-- Trait implementation: [glaze_helped::dealt::wedge::{impl glaze_helped::dealt::wedge::Cell<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Loose> for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose : dealt.wedge.Cell
  dealt.fp.Fp dealt.fp.Fp dealt.fp.Fp dealt.fp.Loose := {
  ZERO := ok dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.ZERO
  ORIGIN := ok dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.ORIGIN
  UNIT := ok dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.UNIT
  coremarkerCopyInst := dealt.fp.Fp.Insts.CoreMarkerCopy
  zeroizeZeroizeInst := zeroize.Zeroize.Blanket
    dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes
  PublicInst := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgePublic
  WipedInst := dealt.fp.Loose.Insts.Glaze_helpedDealtWedgeWiped
  plus := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.plus
  minus := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.minus
  ready := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.ready
  apply := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.apply
  «open» := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.open
  gather := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.gather
  close := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.close
  point := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.point
  neg := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.neg
  gap := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.gap
  product := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.product
  inverse := dealt.fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.inverse
}

end glaze_helped
