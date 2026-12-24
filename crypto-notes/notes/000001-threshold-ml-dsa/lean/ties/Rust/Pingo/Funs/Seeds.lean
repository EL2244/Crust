-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.AllocSrcVecMod
import Rust.Pingo.Funs.Field
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Stream
import Rust.Pingo.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.OptionZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::seeds::BIT]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible] def _root_.pingo.seeds.BIT : Str := Rust.toStr "pingo/bit"

/-- [pingo::seeds::mask_of]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.mask_of_loop.body
  (sums : Array Std.U16 13#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Array.index_usize sums l
    let i1 ← lift (i &&& 1#u16)
    let i2 ← i1 <<< l
    let out1 ← lift (out ||| i2)
    ok (cont (iter1, out1))

/-- [pingo::seeds::mask_of]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.mask_of_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.U16 13#usize)
  (out : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, out1) => seeds.mask_of_loop.body sums iter1 out1)
    (iter, out)

/-- [pingo::seeds::mask_of]:
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.mask_of (sums : Array Std.U16 13#usize) : Result Std.U16 := do
  seeds.mask_of_loop { start := 0#usize, «end» := params.SCORE_BITS } sums
    0#u16

/-- [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Seeds}::drop]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.Insts.CoreOpsDropDrop.drop
  (self : seeds.Seeds) : Result seeds.Seeds := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.seeds
  ok { self with seeds := v }

/-- Trait implementation: [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Seeds}]
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.Seeds.Insts.CoreOpsDropDrop : core.ops.drop.Drop seeds.Seeds := {
  drop := seeds.Seeds.Insts.CoreOpsDropDrop.drop
}

/-- [pingo::seeds::sets]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.sets_loop.body
  (f : Std.Usize) (me : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some u =>
    let i ← core.num.U32.count_ones u
    let i1 ← lift (UScalar.cast .Usize i)
    if i1 = f
    then
      let i2 ← u >>> me
      let i3 ← lift (i2 &&& 1#u32)
      if i3 = 0#u32
      then let out1 ← alloc.vec.Vec.push out u
           ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [pingo::seeds::sets]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.sets_loop
  (iter : core.ops.range.Range Std.U32) (f : Std.Usize) (me : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => seeds.sets_loop.body f me iter1 out1)
    (iter, out)

/-- [pingo::seeds::sets]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.sets
  (t : Std.Usize) (f : Std.Usize) (me : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← 1#u32 <<< t
  seeds.sets_loop { start := 0#u32, «end» := i } f me (alloc.vec.Vec.new
    Std.U32)

/-- [pingo::seeds::group]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.group_loop.body
  (set : Slice Std.Usize) (u : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← u >>> p
    let i1 ← lift (i &&& 1#u32)
    if i1 = 0#u32
    then
      let i2 ← Slice.index_usize set p
      let i3 ← 1#u64 <<< i2
      let out1 ← lift (out ||| i3)
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [pingo::seeds::group]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.group_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize) (u : Std.U32)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => seeds.group_loop.body set u iter1 out1)
    (iter, out)

/-- [pingo::seeds::group]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.group (set : Slice Std.Usize) (u : Std.U32) : Result Std.U64 := do
  let i := Slice.len set
  seeds.group_loop { start := 0#usize, «end» := i } set u 0#u64

/-- [pingo::seeds::lagrange]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.lagrange_loop0_loop0.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (above : field.Fe)
  (below : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe × field.Fe)
    (field.Fe × field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some l =>
    if l != j
    then
      let i ← lift (UScalar.cast .U64 l)
      let i1 ← i + 1#u64
      let f ← field.Fe.small i1
      let above1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul above f
      let i2 ← lift (UScalar.hcast .I128 l)
      let i3 ← lift (UScalar.hcast .I128 j)
      let i4 ← i2 - i3
      let f1 ← field.Fe.signed i4
      let below1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul below f1
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [pingo::seeds::lagrange]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.lagrange_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize) (above : field.Fe)
  (below : field.Fe) :
  Result (field.Fe × field.Fe)
  := do
  loop
    (fun (iter1, above1, below1) => seeds.lagrange_loop0_loop0.body j iter1
      above1 below1)
    (iter, above, below)

/-- [pingo::seeds::lagrange]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.lagrange_loop0.body
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (above, below) ←
      seeds.lagrange_loop0_loop0 { start := 0#usize, «end» := t } j
        field.Fe.ONE field.Fe.ONE
    let f ← field.Fe.inverse below
    let f1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul above f
    let out1 ← alloc.vec.Vec.push out f1
    ok (cont (iter1, out1))

/-- [pingo::seeds::lagrange]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.lagrange_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (out : alloc.vec.Vec field.Fe) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, out1) => seeds.lagrange_loop0.body t iter1 out1)
    (iter, out)

/-- [pingo::seeds::lagrange]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.lagrange (t : Std.Usize) : Result (alloc.vec.Vec field.Fe) := do
  let out := alloc.vec.Vec.with_capacity field.Fe t
  seeds.lagrange_loop0 { start := 0#usize, «end» := t } t out

/-- [pingo::seeds::product]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.product_loop.body
  (me : Std.Usize) (set : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (w : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) (Option
    Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some w))
  | some p =>
    let i ← set >>> p
    let i1 ← lift (i &&& 1#u32)
    let factor ←
      if i1 = 1#u32
      then
        do
        let i2 ← lift (UScalar.hcast .I64 p)
        let i3 ← lift (UScalar.hcast .I64 me)
        i2 - i3
      else do
           let i2 ← lift (UScalar.hcast .I64 p)
           i2 + 1#i64
    let o1 ← lift (I64.checked_mul w factor)
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val => ok (cont (iter1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          Std.I64 residual
      ok (done o2)

/-- [pingo::seeds::product]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.product_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (set : Std.U32)
  (w : Std.I64) :
  Result (Option Std.I64)
  := do
  loop
    (fun (iter1, w1) => seeds.product_loop.body me set iter1 w1)
    (iter, w)

/-- [pingo::seeds::product]:
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.product
  (t : Std.Usize) (me : Std.Usize) (set : Std.U32) :
  Result (Option Std.I64)
  := do
  seeds.product_loop { start := 0#usize, «end» := t } me set 1#i64

/-- [pingo::seeds::weights]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.weights_loop0_loop0.body
  (common : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I64) (total : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × Std.U128) ((alloc.vec.Vec Std.I64) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, total))
  | some i =>
    let i1 ← lift (UScalar.hcast .I64 common)
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        out i
    let i3 ← i2 / i1
    let out1 := index_mut_back i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) out1
        i
    let i5 ← core.num.I64.unsigned_abs i4
    let i6 ← lift (UScalar.cast .U128 i5)
    let total1 ← total + i6
    ok (cont (iter1, out1, total1))

/-- [pingo::seeds::weights]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (common : Std.U64) (total : Std.U128) :
  Result ((alloc.vec.Vec Std.I64) × Std.U128)
  := do
  loop
    (fun (iter1, out1, total1) => seeds.weights_loop0_loop0.body common iter1
      out1 total1)
    (iter, out, total)

/-- [pingo::seeds::weights]: loop body 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.weights_loop0_loop1.body
  (iter : core.ops.range.Range Std.Usize) (factorial : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe) field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factorial)
  | some p =>
    let i ← lift (UScalar.cast .U64 p)
    let i1 ← i + 1#u64
    let f ← field.Fe.small i1
    let factorial1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul factorial f
    ok (cont (iter1, factorial1))

/-- [pingo::seeds::weights]: loop 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.weights_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (factorial : field.Fe) :
  Result field.Fe
  := do
  loop
    (fun (iter1, factorial1) => seeds.weights_loop0_loop1.body iter1
      factorial1)
    (iter, factorial)

/-- [pingo::seeds::weights]: loop body 3:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.weights_loop0_loop2.body
  (common : Std.U64) (other : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64) Std.U64)
  := do
  if other != 0#u64
  then let other1 ← common % other
       ok (cont (other, other1))
  else ok (done common)

/-- [pingo::seeds::weights]: loop 3:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.weights_loop0_loop2
  (common : Std.U64) (other : Std.U64) : Result Std.U64 := do
  loop
    (fun (common1, other1) => seeds.weights_loop0_loop2.body common1 other1)
    (common, other)

/-- [pingo::seeds::weights]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.weights_loop0.body
  (t : Std.Usize) (me : Std.Usize) (sets : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (common : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × Std.U64) (Option ((alloc.vec.Vec Std.I64) × field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i := alloc.vec.Vec.len out
    let (out1, total) ←
      seeds.weights_loop0_loop0 { start := 0#usize, «end» := i } out common
        0#u128
    let factorial ←
      seeds.weights_loop0_loop1 { start := 0#usize, «end» := t } field.Fe.ONE
    let i1 ← total >>> 64#i32
    if i1 = 0#u128
    then
      let f ← field.Fe.small common
      let f1 ← field.Fe.inverse factorial
      let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
      ok (done (some (out1, f2)))
    else ok (done none)
  | some i =>
    let i1 ← Slice.index_usize sets i
    let o1 ← seeds.product t me i1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let other ← core.num.I64.unsigned_abs val
      let common1 ← seeds.weights_loop0_loop2 common other
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1, common1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((alloc.vec.Vec Std.I64) × field.Fe) residual
      ok (done o2)

/-- [pingo::seeds::weights]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize) (me : Std.Usize)
  (sets : Slice Std.U32) (out : alloc.vec.Vec Std.I64) (common : Std.U64) :
  Result (Option ((alloc.vec.Vec Std.I64) × field.Fe))
  := do
  loop
    (fun (iter1, out1, common1) => seeds.weights_loop0.body t me sets iter1
      out1 common1)
    (iter, out, common)

/-- [pingo::seeds::weights]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.weights
  (t : Std.Usize) (me : Std.Usize) (sets : Slice Std.U32) :
  Result (Option ((alloc.vec.Vec Std.I64) × field.Fe))
  := do
  let i := Slice.len sets
  let out := alloc.vec.Vec.with_capacity Std.I64 i
  let i1 := Slice.len sets
  seeds.weights_loop0 { start := 0#usize, «end» := i1 } t me sets out 0#u64

/-- [pingo::seeds::COUNTED]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible] def _root_.pingo.seeds.COUNTED : Std.U32 := 32#u32

/-- [pingo::seeds::NARROW]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible] def _root_.pingo.seeds.NARROW : Std.U32 := 58#u32

/-- [pingo::seeds::CUT]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible] def _root_.pingo.seeds.CUT : Std.U32 := 53#u32

/-- [pingo::seeds::LIMB]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible] def _root_.pingo.seeds.LIMB : Std.U32 := 51#u32

/-- [pingo::seeds::LIMBS]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible] def _root_.pingo.seeds.LIMBS : Std.Usize := 5#usize

/-- [pingo::seeds::take]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.take_loop.body
  (n : Std.U32) (low : Array Std.U64 4#usize) (high : Array Std.U64 4#usize)
  (s : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Array.index_usize low l
    let i1 ← i >>> s
    let i2 ← Array.index_usize high l
    let i3 ← i2 <<< 1#i32
    let i4 ← 63#u32 - s
    let i5 ← i3 <<< i4
    let i6 ← lift (i1 ||| i5)
    let i7 ← 1#u64 <<< n
    let i8 ← i7 - 1#u64
    let i9 ← lift (i6 &&& i8)
    let a ← Array.update out l i9
    ok (cont (iter1, a))

/-- [pingo::seeds::take]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.take_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.U32)
  (low : Array Std.U64 4#usize) (high : Array Std.U64 4#usize) (s : Std.U32)
  (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => seeds.take_loop.body n low high s iter1 out1)
    (iter, out)

/-- [pingo::seeds::take]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.take
  (words : Slice (Array Std.U64 4#usize)) (bit : Std.Usize) (n : Std.U32) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← bit / 64#usize
  let low ← Slice.index_usize words i
  let i1 ← bit / 64#usize
  let i2 ← i1 + 1#usize
  let high ← Slice.index_usize words i2
  let i3 ← bit % 64#usize
  let s ← lift (UScalar.cast .U32 i3)
  let out := Array.repeat 4#usize 0#u64
  seeds.take_loop { start := 0#usize, «end» := stream.LANES } n low high s out

/-- [pingo::seeds::take_at]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.take_at_loop.body
  (BIT : Std.Usize) (N : Std.U32) {LEN : Std.Usize}
  (words : Array (Array Std.U64 4#usize) LEN) (s : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← BIT / 64#usize
    let a ← Array.index_usize words i
    let i1 ← Array.index_usize a l
    let (_, index_mut_back) ← Array.index_mut_usize out l
    let i2 ← i1 >>> s
    let i3 ← s + N
    let out1 ←
      if i3 > 64#u32
      then
        do
        let i4 ← BIT / 64#usize
        let i5 ← i4 + 1#usize
        let a1 ← Array.index_usize words i5
        let i6 ← Array.index_usize a1 l
        let i7 ← 64#u32 - s
        let i8 ← i6 <<< i7
        let out2 := index_mut_back i2
        let i9 ← Array.index_usize out2 l
        let i10 ← lift (i9 ||| i8)
        Array.update out2 l i10
      else ok (index_mut_back i2)
    let i4 ← 1#u64 <<< N
    let i5 ← i4 - 1#u64
    let i6 ← Array.index_usize out1 l
    let i7 ← lift (i6 &&& i5)
    let a1 ← Array.update out1 l i7
    ok (cont (iter1, a1))

/-- [pingo::seeds::take_at]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.take_at_loop
  (BIT : Std.Usize) (N : Std.U32) {LEN : Std.Usize}
  (iter : core.ops.range.Range Std.Usize)
  (words : Array (Array Std.U64 4#usize) LEN) (s : Std.U32)
  (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => seeds.take_at_loop.body BIT N words s iter1 out1)
    (iter, out)

/-- [pingo::seeds::take_at]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.take_at
  (BIT : Std.Usize) (N : Std.U32) {LEN : Std.Usize}
  (words : Array (Array Std.U64 4#usize) LEN) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← BIT % 64#usize
  let s ← lift (UScalar.cast .U32 i)
  let out := Array.repeat 4#usize 0#u64
  seeds.take_at_loop BIT N { start := 0#usize, «end» := stream.LANES } words s
    out

/-- [pingo::seeds::EVEN]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible] def _root_.pingo.seeds.EVEN : Std.U8 := 9#u8

/-- [pingo::seeds::EVEN_STEP]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible]
def _root_.pingo.seeds.EVEN_STEP : Result Std.U32 := do
  let i ← lift (UScalar.cast .U32 seeds.EVEN)
  i + params.STEP_BITS

/-- [pingo::seeds::limb]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.limb_loop.body
  (steps : Array Std.U64 4#usize) (w : Std.U32) (a : Array Std.U64 4#usize)
  (b : Array Std.U64 4#usize) (one : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Array.index_usize steps l
    let i1 ← i <<< w
    let i2 ← Array.index_usize a l
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let i4 ← Array.index_usize b l
    let i5 ← lift (core.num.U64.wrapping_add i3 i4)
    let i6 ← lift (core.num.U64.wrapping_add i5 one)
    let a1 ← Array.update out l i6
    ok (cont (iter1, a1))

/-- [pingo::seeds::limb]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.limb_loop
  (iter : core.ops.range.Range Std.Usize) (steps : Array Std.U64 4#usize)
  (w : Std.U32) (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize)
  (one : Std.U64) (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => seeds.limb_loop.body steps w a b one iter1 out1)
    (iter, out)

/-- [pingo::seeds::limb]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.limb
  (steps : Array Std.U64 4#usize) (w : Std.U32) (a : Array Std.U64 4#usize)
  (b : Array Std.U64 4#usize) (one : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let out := Array.repeat 4#usize 0#u64
  seeds.limb_loop { start := 0#usize, «end» := stream.LANES } steps w a b one
    out

/-- [pingo::seeds::counted]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.counted_loop.body
  (x : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Array.index_usize x l
    let i1 ← core.num.U64.count_ones i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (core.num.U64.wrapping_sub i2 17#u64)
    let a ← Array.update out l i3
    ok (cont (iter1, a))

/-- [pingo::seeds::counted]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.counted_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 4#usize)
  (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => seeds.counted_loop.body x iter1 out1)
    (iter, out)

/-- [pingo::seeds::counted]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.counted
  (x : Array Std.U64 4#usize) : Result (Array Std.U64 4#usize) := do
  let out := Array.repeat 4#usize 0#u64
  seeds.counted_loop { start := 0#usize, «end» := stream.LANES } x out

/-- [pingo::seeds::even]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.even
  (A : Std.Usize) (B : Std.Usize) (C : Std.Usize)
  (block : Array (Array Std.U64 4#usize) 17#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← lift (UScalar.cast .Usize seeds.COUNTED)
  let i1 ← A + i
  massert (B = i1)
  let i2 ← seeds.EVEN_STEP
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← B + i3
  massert (C = i4)
  let b ← core.num.Usize.is_multiple_of A 136#usize
  massert b
  let a ← seeds.take_at A 32#u32 block
  let steps ← seeds.counted a
  let a1 ← seeds.take_at B 52#u32 block
  let a2 ← seeds.take_at C 52#u32 block
  let i5 ← seeds.EVEN_STEP
  seeds.limb steps i5 a1 a2 1#u64

/-- [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Words}::drop]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Words.Insts.CoreOpsDropDrop.drop
  (self : seeds.Words) : Result seeds.Words := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) self
  ok v

/-- [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Sums}::drop]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Sums.Insts.CoreOpsDropDrop.drop
  (self : seeds.Sums) : Result seeds.Sums := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.weighed
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.plain
  ok { self with weighed := v, plain := v1 }

/-- Trait implementation: [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Sums}]
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.Sums.Insts.CoreOpsDropDrop : core.ops.drop.Drop seeds.Sums := {
  drop := seeds.Sums.Insts.CoreOpsDropDrop.drop
}

/-- [pingo::seeds::{pingo::seeds::Sums}::new]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Sums.new (limbs : Std.Usize) : Result seeds.Sums := do
  let v ← alloc.vec.from_elem core.clone.CloneI128 0#i128 limbs
  let v1 ← alloc.vec.from_elem core.clone.CloneI128 0#i128 limbs
  let a := Array.repeat 4#usize 0#u64
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU64) a
      limbs
  ok { weighed := v, plain := v1, limbs := v2 }

/-- [pingo::seeds::{pingo::seeds::Sums}::weigh]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Sums.weigh_loop0_loop0.body
  (weights : Array Std.I64 4#usize) (limbs : Slice (Array Std.U64 4#usize))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i1 ← Array.index_usize weights l
    let i2 ← lift (IScalar.cast .I128 i1)
    let a ← Slice.index_usize limbs i
    let i3 ← Array.index_usize a l
    let i4 ← lift (UScalar.hcast .I64 i3)
    let i5 ← lift (IScalar.cast .I128 i4)
    let i6 ← lift (core.num.I128.wrapping_mul i2 i5)
    let sum1 ← lift (core.num.I128.wrapping_add sum i6)
    ok (cont (iter1, sum1))

/-- [pingo::seeds::{pingo::seeds::Sums}::weigh]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Sums.weigh_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Array Std.I64 4#usize)
  (limbs : Slice (Array Std.U64 4#usize)) (i : Std.Usize) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => seeds.Sums.weigh_loop0_loop0.body weights limbs i
      iter1 sum1)
    (iter, sum)

/-- [pingo::seeds::{pingo::seeds::Sums}::weigh]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Sums.weigh_loop0.body
  (weights : Array Std.I64 4#usize) (limbs : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128))
    (Slice Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let sum ← Slice.index_usize sums i
    let sum1 ←
      seeds.Sums.weigh_loop0_loop0 { start := 0#usize, «end» := stream.LANES }
        weights limbs i sum
    let s ← Slice.update sums i sum1
    ok (cont (iter1, s))

/-- [pingo::seeds::{pingo::seeds::Sums}::weigh]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Sums.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Array Std.I64 4#usize)
  (sums : Slice Std.I128) (limbs : Slice (Array Std.U64 4#usize)) :
  Result (Slice Std.I128)
  := do
  loop
    (fun (iter1, sums1) => seeds.Sums.weigh_loop0.body weights limbs iter1
      sums1)
    (iter, sums)

/-- [pingo::seeds::{pingo::seeds::Sums}::weigh]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Sums.weigh
  (self : seeds.Sums) («from» : Std.Usize) («to» : Std.Usize)
  (weights : Array Std.I64 4#usize) :
  Result seeds.Sums
  := do
  let (sums, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I128) self.weighed { start := «from», «end» := «to» }
  let v := self.limbs
  let limbs ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.U64 4#usize)) v { start := «from», «end» := «to» }
  let i := Slice.len sums
  let sums1 ←
    seeds.Sums.weigh_loop0 { start := 0#usize, «end» := i } weights sums limbs
  let v1 := index_mut_back sums1
  ok { self with weighed := v1 }

/-- [pingo::seeds::{pingo::seeds::Sums}::add]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Sums.add_loop0_loop0.body
  (live : Array Std.I64 4#usize) (limbs : Slice (Array Std.U64 4#usize))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let a ← Slice.index_usize limbs i
    let i1 ← Array.index_usize a l
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← Array.index_usize live l
    let i4 ← lift (i2 &&& i3)
    let i5 ← lift (IScalar.cast .I128 i4)
    let sum1 ← lift (core.num.I128.wrapping_add sum i5)
    ok (cont (iter1, sum1))

/-- [pingo::seeds::{pingo::seeds::Sums}::add]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Sums.add_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (live : Array Std.I64 4#usize)
  (limbs : Slice (Array Std.U64 4#usize)) (i : Std.Usize) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => seeds.Sums.add_loop0_loop0.body live limbs i iter1
      sum1)
    (iter, sum)

/-- [pingo::seeds::{pingo::seeds::Sums}::add]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Sums.add_loop0.body
  (live : Array Std.I64 4#usize) (limbs : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I128))
    (Slice Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let sum ← Slice.index_usize sums i
    let sum1 ←
      seeds.Sums.add_loop0_loop0 { start := 0#usize, «end» := stream.LANES }
        live limbs i sum
    let s ← Slice.update sums i sum1
    ok (cont (iter1, s))

/-- [pingo::seeds::{pingo::seeds::Sums}::add]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Sums.add_loop0
  (iter : core.ops.range.Range Std.Usize) (live : Array Std.I64 4#usize)
  (sums : Slice Std.I128) (limbs : Slice (Array Std.U64 4#usize)) :
  Result (Slice Std.I128)
  := do
  loop
    (fun (iter1, sums1) => seeds.Sums.add_loop0.body live limbs iter1 sums1)
    (iter, sums)

/-- [pingo::seeds::{pingo::seeds::Sums}::add]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Sums.add
  (self : seeds.Sums) («from» : Std.Usize) («to» : Std.Usize)
  (live : Array Std.I64 4#usize) :
  Result seeds.Sums
  := do
  let (sums, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I128) self.plain { start := «from», «end» := «to» }
  let v := self.limbs
  let limbs ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.U64 4#usize)) v { start := «from», «end» := «to» }
  let i := Slice.len sums
  let sums1 ←
    seeds.Sums.add_loop0 { start := 0#usize, «end» := i } live sums limbs
  let v1 := index_mut_back sums1
  ok { self with plain := v1 }

/-- [pingo::seeds::{pingo::seeds::Sums}::cut_even]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Sums.cut_even
  (self : seeds.Sums) (block : Array (Array Std.U64 4#usize) 17#usize)
  («at» : Std.Usize) :
  Result seeds.Sums
  := do
  let v := self.limbs
  let i ← «at» + 8#usize
  let (limbs, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice (Array
      Std.U64 4#usize)) v { start := «at», «end» := i }
  let a ← seeds.even 0#usize 32#usize 84#usize block
  let limbs1 ← Slice.update limbs 0#usize a
  let a1 ← seeds.even 136#usize 168#usize 220#usize block
  let limbs2 ← Slice.update limbs1 1#usize a1
  let a2 ← seeds.even 272#usize 304#usize 356#usize block
  let limbs3 ← Slice.update limbs2 2#usize a2
  let a3 ← seeds.even 408#usize 440#usize 492#usize block
  let limbs4 ← Slice.update limbs3 3#usize a3
  let a4 ← seeds.even 544#usize 576#usize 628#usize block
  let limbs5 ← Slice.update limbs4 4#usize a4
  let a5 ← seeds.even 680#usize 712#usize 764#usize block
  let limbs6 ← Slice.update limbs5 5#usize a5
  let a6 ← seeds.even 816#usize 848#usize 900#usize block
  let limbs7 ← Slice.update limbs6 6#usize a6
  let a7 ← seeds.even 952#usize 984#usize 1036#usize block
  let limbs8 ← Slice.update limbs7 7#usize a7
  let v1 := index_mut_back limbs8
  ok { self with limbs := v1 }

/-- [pingo::seeds::{pingo::seeds::Sums}::cut]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Sums.cut_loop0.body
  (words : Slice (Array Std.U64 4#usize)) (sizes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (limbs : Slice (Array Std.U64 4#usize)) (bit : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Slice
    (Array Std.U64 4#usize)) × Std.Usize) (Std.Usize × (Slice (Array Std.U64
    4#usize)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», limbs, bit))
  | some e =>
    let i ← Slice.index_usize sizes e
    let i1 ← lift (UScalar.cast .U32 i)
    let w ← i1 + params.STEP_BITS
    let a ← seeds.take words bit seeds.COUNTED
    let steps ← seeds.counted a
    let i2 ← lift (UScalar.cast .Usize seeds.COUNTED)
    let one ← bit + i2
    let i3 ← seeds.COUNTED + w
    let i4 ← lift (UScalar.cast .Usize i3)
    let two ← bit + i4
    let (at1, limbs1) ←
      if w <= seeds.NARROW
      then
        do
        let a1 ← seeds.take words one w
        let a2 ← seeds.take words two w
        let a3 ← seeds.limb steps w a1 a2 1#u64
        let s ← Slice.update limbs «at» a3
        let at2 ← «at» + 1#usize
        ok (at2, s)
      else
        do
        let cut ← lift (UScalar.cast .Usize seeds.CUT)
        let rest ← w - seeds.CUT
        let a1 := Array.repeat 4#usize 0#u64
        let a2 ← seeds.take words one seeds.CUT
        let a3 ← seeds.take words two seeds.CUT
        let a4 ← seeds.limb a1 0#u32 a2 a3 1#u64
        let limbs2 ← Slice.update limbs «at» a4
        let i5 ← one + cut
        let a5 ← seeds.take words i5 rest
        let i6 ← two + cut
        let a6 ← seeds.take words i6 rest
        let a7 ← seeds.limb steps rest a5 a6 0#u64
        let i7 ← «at» + 1#usize
        let s ← Slice.update limbs2 i7 a7
        let at2 ← «at» + 2#usize
        ok (at2, s)
    let i5 ← lift (UScalar.cast .Usize w)
    let bit1 ← two + i5
    ok (cont (iter1, at1, limbs1, bit1))

/-- [pingo::seeds::{pingo::seeds::Sums}::cut]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Sums.cut_loop0
  (iter : core.ops.range.Range Std.Usize)
  (words : Slice (Array Std.U64 4#usize)) (sizes : Slice Std.U8)
  («at» : Std.Usize) (limbs : Slice (Array Std.U64 4#usize)) (bit : Std.Usize)
  :
  Result (Std.Usize × (Slice (Array Std.U64 4#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, at1, limbs1, bit1) => seeds.Sums.cut_loop0.body words sizes
      iter1 at1 limbs1 bit1)
    (iter, «at», limbs, bit)

/-- [pingo::seeds::{pingo::seeds::Sums}::cut]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Sums.cut_loop1.body
  (words : Slice (Array Std.U64 4#usize)) («at» : Std.Usize) (bit : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (limbs : Slice (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    4#usize))) (Slice (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some i =>
    let a := Array.repeat 4#usize 0#u64
    let piece := Array.repeat 4#usize a
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut piece)
    let i1 ← core.num.Usize.div_ceil bit 64#usize
    let i2 ← 4#usize * i
    let i3 ← i1 + i2
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.U64
        4#usize)) words { start := i3 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64 4#usize))
        s1 { «end» := 4#usize }
    let s3 ←
      core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 4#usize
        core.marker.CopyU64) s s2
    let i4 ← seeds.LIMBS * i
    let i5 ← «at» + i4
    let (s4, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.U64
        4#usize)) limbs { start := i5 }
    let (five, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U64 4#usize))
        s4 { «end» := seeds.LIMBS }
    let piece1 := to_slice_mut_back s3
    let a1 ← seeds.take_at 0#usize 51#u32 piece1
    let five1 ← Slice.update five 0#usize a1
    let a2 ← seeds.take_at 51#usize 51#u32 piece1
    let five2 ← Slice.update five1 1#usize a2
    let a3 ← seeds.take_at 102#usize 51#u32 piece1
    let five3 ← Slice.update five2 2#usize a3
    let a4 ← seeds.take_at 153#usize 51#u32 piece1
    let five4 ← Slice.update five3 3#usize a4
    let a5 ← seeds.take_at 204#usize 51#u32 piece1
    let s5 ← Slice.update five4 4#usize a5
    let s6 := index_mut_back1 s5
    let s7 := index_mut_back s6
    ok (cont (iter1, s7))

/-- [pingo::seeds::{pingo::seeds::Sums}::cut]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Sums.cut_loop1
  (iter : core.ops.range.Range Std.Usize)
  (words : Slice (Array Std.U64 4#usize)) («at» : Std.Usize)
  (limbs : Slice (Array Std.U64 4#usize)) (bit : Std.Usize) :
  Result (Slice (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, limbs1) => seeds.Sums.cut_loop1.body words «at» bit iter1
      limbs1)
    (iter, limbs)

/-- [pingo::seeds::{pingo::seeds::Sums}::cut]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Sums.cut
  (self : seeds.Sums) (words : Slice (Array Std.U64 4#usize))
  (sizes : Slice Std.U8) (fields : Std.Usize) («at» : Std.Usize) :
  Result seeds.Sums
  := do
  let v := self.limbs
  let (limbs, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice (Array
      Std.U64 4#usize)) v ()
  let i := Slice.len sizes
  let (at1, limbs1, bit) ←
    seeds.Sums.cut_loop0 { start := 0#usize, «end» := i } words sizes «at»
      limbs 0#usize
  let limbs2 ←
    seeds.Sums.cut_loop1 { start := 0#usize, «end» := fields } words at1 limbs1
      bit
  let v1 := index_mut_back limbs2
  ok { self with limbs := v1 }

/-- [pingo::seeds::field_of]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.field_of_loop.body
  (limbs : Slice Std.I128) («at» : Std.Usize)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (out : field.Fe) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × field.Fe) field.Fe)
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 1#u64 <<< seeds.LIMB
    let f ← field.Fe.small i1
    let f1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul out f
    let i2 ← «at» + i
    let i3 ← Slice.index_usize limbs i2
    let f2 ← field.Fe.signed i3
    let out1 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f1 f2
    ok (cont (iter1, out1))

/-- [pingo::seeds::field_of]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.field_of_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (limbs : Slice Std.I128) («at» : Std.Usize) (out : field.Fe) :
  Result field.Fe
  := do
  loop
    (fun (iter1, out1) => seeds.field_of_loop.body limbs «at» iter1 out1)
    (iter, out)

/-- [pingo::seeds::field_of]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.field_of
  (limbs : Slice Std.I128) («at» : Std.Usize) : Result field.Fe := do
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := seeds.LIMBS }
  seeds.field_of_loop iter limbs «at» field.Fe.ZERO

/-- [pingo::seeds::extent]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.extent_loop.body
  (sizes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bits : Std.Usize) (limbs : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bits, limbs))
  | some e =>
    let i ← Slice.index_usize sizes e
    let i1 ← lift (UScalar.cast .U32 i)
    let w ← i1 + params.STEP_BITS
    massert (w <= 106#u32)
    let i2 ← 2#u32 * w
    let i3 ← seeds.COUNTED + i2
    let i4 ← lift (UScalar.cast .Usize i3)
    let bits1 ← bits + i4
    let i5 ← if w <= seeds.NARROW
             then ok 1#usize
             else ok 2#usize
    let limbs1 ← limbs + i5
    ok (cont (iter1, bits1, limbs1))

/-- [pingo::seeds::extent]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.extent_loop
  (iter : core.ops.range.Range Std.Usize) (sizes : Slice Std.U8)
  (bits : Std.Usize) (limbs : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, bits1, limbs1) => seeds.extent_loop.body sizes iter1 bits1
      limbs1)
    (iter, bits, limbs)

/-- [pingo::seeds::extent]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.extent
  (sizes : Slice Std.U8) (fields : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let limbs ← seeds.LIMBS * fields
  let i := Slice.len sizes
  let (bits, limbs1) ←
    seeds.extent_loop { start := 0#usize, «end» := i } sizes 0#usize limbs
  let i1 ← core.num.Usize.div_ceil bits 64#usize
  let i2 ← 4#usize * fields
  let i3 ← i1 + i2
  ok (i3, limbs1)

/-- Trait implementation: [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Words}]
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.Words.Insts.CoreOpsDropDrop : core.ops.drop.Drop seeds.Words := {
  drop := seeds.Words.Insts.CoreOpsDropDrop.drop
}

/-- [pingo::seeds::{pingo::seeds::Room}::new]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Room.new
  (label : Str) (input : Slice Std.U8) (words : Std.Usize) :
  Result seeds.Room
  := do
  let a := Array.repeat 4#usize 0#u64
  let i ← core.num.Usize.div_ceil words stream.WORDS
  let i1 ← i * stream.WORDS
  let i2 ← i1 + 1#usize
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU64) a
      i2
  let l ← stream.Label.new label
  let s ← stream.Label.on l input
  let f ← stream.Four.idle
  ok { start := s, four := f, words := v }

/-- [pingo::seeds::KEY]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible] def _root_.pingo.seeds.KEY : Str := Rust.toStr "pingo/key"

/-- [pingo::seeds::{pingo::seeds::Room}::keys]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Room.keys
  (view : Array Std.U8 64#usize) (count : Std.Usize) : Result seeds.Room := do
  let s ← lift (Array.to_slice view)
  let i ← 4#usize * count
  seeds.Room.new seeds.KEY s i

/-- [pingo::seeds::{pingo::seeds::Room}::bits]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Room.bits
  (input : Slice Std.U8) (count : Std.Usize) : Result seeds.Room := do
  let i ← core.num.Usize.div_ceil count 4#usize
  seeds.Room.new seeds.BIT input i

/-- [pingo::seeds::{pingo::seeds::Room}::fill]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Room.fill_loop.body
  (iter : core.ops.range.Range Std.Usize) (f : stream.Four)
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stream.Four ×
    (alloc.vec.Vec (Array Std.U64 4#usize))) (stream.Four × (alloc.vec.Vec
    (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (f, v))
  | some b =>
    let i ← stream.WORDS * b
    let i1 ← b + 1#usize
    let i2 ← stream.WORDS * i1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U64 4#usize)) v { start := i, «end» := i2 }
    let (a, f1) ← stream.Four.next f
    let s1 ← lift (Array.to_slice a)
    let s2 ←
      core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 4#usize
        core.marker.CopyU64) s s1
    let v1 := index_mut_back s2
    ok (cont (iter1, f1, v1))

/-- [pingo::seeds::{pingo::seeds::Room}::fill]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Room.fill_loop
  (iter : core.ops.range.Range Std.Usize) (f : stream.Four)
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (stream.Four × (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, f1, v1) => seeds.Room.fill_loop.body iter1 f1 v1)
    (iter, f, v)

/-- [pingo::seeds::{pingo::seeds::Room}::fill]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Room.fill (self : seeds.Room) : Result seeds.Room := do
  let v := self.words
  let i := alloc.vec.Vec.len v
  let i1 ← i / stream.WORDS
  let (f, v1) ←
    seeds.Room.fill_loop { start := 0#usize, «end» := i1 } self.four v
  ok { self with four := f, words := v1 }

/-- [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Known}::drop]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Known.Insts.CoreOpsDropDrop.drop
  (self : seeds.Known) : Result seeds.Known := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.ints
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      self.fields
  ok { self with ints := v, fields := v1 }

/-- [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Points}::drop]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Points.Insts.CoreOpsDropDrop.drop
  (self : seeds.Points) : Result seeds.Points := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      self.ints
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      self.fields
  ok { ints := v, fields := v1 }

/-- [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Locks}::drop]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Locks.Insts.CoreOpsDropDrop.drop
  (self : seeds.Locks) : Result seeds.Locks := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      self.keys
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize field.Fe.Insts.ZeroizeZeroize
      self.blinds
  let o ←
    core.option.Option.Insts.ZeroizeZeroize.zeroize
      field.Fe.Insts.ZeroizeZeroize self.own
  ok { keys := v, blinds := v1, own := o }

/-- Trait implementation: [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Known}]
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.Known.Insts.CoreOpsDropDrop : core.ops.drop.Drop seeds.Known := {
  drop := seeds.Known.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Points}]
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.Points.Insts.CoreOpsDropDrop : core.ops.drop.Drop seeds.Points := {
  drop := seeds.Points.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [pingo::seeds::{impl core::ops::drop::Drop for pingo::seeds::Locks}]
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.Locks.Insts.CoreOpsDropDrop : core.ops.drop.Drop seeds.Locks := {
  drop := seeds.Locks.Insts.CoreOpsDropDrop.drop
}

/-- [pingo::seeds::{pingo::seeds::Seeds}::new]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.new_loop.body
  (set : Slice Std.Usize) (sets : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (groups : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done groups)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sets
        i
    let i2 ← seeds.group set i1
    let groups1 ← alloc.vec.Vec.push groups i2
    ok (cont (iter1, groups1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::new]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.new_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (sets : alloc.vec.Vec Std.U32) (groups : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, groups1) => seeds.Seeds.new_loop.body set sets iter1 groups1)
    (iter, groups)

/-- [pingo::seeds::{pingo::seeds::Seeds}::new]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.new
  (set : Slice Std.Usize) (f : Std.Usize) (me : Std.Usize)
  (seeds1 : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (Option seeds.Seeds)
  := do
  let t := Slice.len set
  let seeds2 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) seeds1
  if t > params.MOST_SIGNERS
  then ok none
  else
    if me >= t
    then ok none
    else
      if f >= t
      then ok none
      else
        let sets ← seeds.sets t f me
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
            32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) seeds2
        let i := alloc.vec.Vec.len v
        let i1 := alloc.vec.Vec.len sets
        if i != i1
        then ok none
        else
          let i2 := alloc.vec.Vec.len sets
          let groups := alloc.vec.Vec.with_capacity Std.U64 i2
          let i3 := alloc.vec.Vec.len sets
          let groups1 ←
            seeds.Seeds.new_loop { start := 0#usize, «end» := i3 } set sets
              groups
          let s := alloc.vec.Vec.deref sets
          let o ← seeds.weights t me s
          let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (weights, unscale) := val
            let (v1, _) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes))) seeds2
            let (v2, _) ←
              core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Array
                Std.U8 32#usize)) v1
            ok (some
              {
                t,
                f,
                me,
                sets,
                groups := groups1,
                seeds := v2,
                weights,
                unscale
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              seeds.Seeds residual

/-- [pingo::seeds::{pingo::seeds::Seeds}::batches]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.batches_loop.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.I64) (without : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec seeds.Batch)
  (lane : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seeds.Batch) × Std.Usize) (alloc.vec.Vec seeds.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← lift (i1 &&& without)
    if i2 = 0#u32
    then
      let (out1, lane1) ←
        if lane = stream.LANES
        then
          do
          let a := Array.repeat 4#usize i
          let a1 := Array.repeat 4#usize 0#i64
          let a2 := Array.repeat 4#usize 0#i64
          let out2 ←
            alloc.vec.Vec.push out ({ sets := a, weights := a1, live := a2 } :
              seeds.Batch)
          ok (out2, 0#usize)
        else ok (out, lane)
      let i3 := alloc.vec.Vec.len out1
      let last ← i3 - 1#usize
      let (b, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          seeds.Batch) out1 last
      let a ← Array.update b.sets lane1 i
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1
          i
      let out2 := index_mut_back { b with sets := a }
      let (b1, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          seeds.Batch) out2 last
      let a1 ← Array.update b1.weights lane1 i4
      let out3 := index_mut_back1 { b1 with weights := a1 }
      let (b2, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          seeds.Batch) out3 last
      let a2 ← Array.update b2.live lane1 (-1)#i64
      let lane2 ← lane1 + 1#usize
      let v2 := index_mut_back2 { b2 with live := a2 }
      ok (cont (iter1, v2, lane2))
    else ok (cont (iter1, out, lane))

/-- [pingo::seeds::{pingo::seeds::Seeds}::batches]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.batches_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.I64) (without : Std.U32)
  (out : alloc.vec.Vec seeds.Batch) (lane : Std.Usize) :
  Result (alloc.vec.Vec seeds.Batch)
  := do
  loop
    (fun (iter1, out1, lane1) => seeds.Seeds.batches_loop.body v v1 without
      iter1 out1 lane1)
    (iter, out, lane)

/-- [pingo::seeds::{pingo::seeds::Seeds}::batches]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.batches
  (self : seeds.Seeds) (without : Std.U32) :
  Result (alloc.vec.Vec seeds.Batch)
  := do
  let i := alloc.vec.Vec.len self.sets
  let i1 ← i / stream.LANES
  let i2 ← i1 + 1#usize
  let out := alloc.vec.Vec.with_capacity seeds.Batch i2
  let i3 := alloc.vec.Vec.len self.sets
  seeds.Seeds.batches_loop { start := 0#usize, «end» := i3 } self.sets
    self.weights without out stream.LANES

/-- [pingo::seeds::{pingo::seeds::Seeds}::lacking]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.lacking_loop.body
  (self : seeds.Seeds) (a : Array Std.Usize 4#usize) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    4#usize)) (Array Std.I64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Array.index_usize a l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.sets i
    let i2 ← i1 >>> place
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then let a1 ← Array.update out l 0#i64
         ok (cont (iter1, a1))
    else ok (cont (iter1, out))

/-- [pingo::seeds::{pingo::seeds::Seeds}::lacking]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.lacking_loop
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (a : Array Std.Usize 4#usize) (place : Std.Usize)
  (out : Array Std.I64 4#usize) :
  Result (Array Std.I64 4#usize)
  := do
  loop
    (fun (iter1, out1) => seeds.Seeds.lacking_loop.body self a place iter1
      out1)
    (iter, out)

/-- [pingo::seeds::{pingo::seeds::Seeds}::lacking]:
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.Seeds.lacking
  (self : seeds.Seeds) (batch : seeds.Batch) (place : Std.Usize) :
  Result (Array Std.I64 4#usize)
  := do
  seeds.Seeds.lacking_loop { start := 0#usize, «end» := stream.LANES } self
    batch.sets place batch.weights

/-- [pingo::seeds::{pingo::seeds::Seeds}::start]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.start
  (self : seeds.Seeds) (batch : seeds.Batch) (room : seeds.Room) :
  Result seeds.Room
  := do
  let i ← Array.index_usize batch.sets 0#usize
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.seeds i
  let i1 ← Array.index_usize batch.sets 1#usize
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.seeds i1
  let i2 ← Array.index_usize batch.sets 2#usize
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.seeds i2
  let i3 ← Array.index_usize batch.sets 3#usize
  let a3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.seeds i3
  let i4 ← Array.index_usize batch.sets 0#usize
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.groups i4
  let i6 ← Array.index_usize batch.sets 1#usize
  let i7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.groups i6
  let i8 ← Array.index_usize batch.sets 2#usize
  let i9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.groups i8
  let i10 ← Array.index_usize batch.sets 3#usize
  let i11 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.groups i10
  let f ←
    stream.Four.start room.four room.start
      (Array.make 4#usize [ a, a1, a2, a3 ])
      (Array.make 4#usize [ i5, i7, i9, i11 ])
  ok { room with four := f }

/-- [pingo::seeds::{pingo::seeds::Seeds}::read]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.read
  (self : seeds.Seeds) (batch : seeds.Batch) (room : seeds.Room) :
  Result seeds.Room
  := do
  let room1 ← seeds.Seeds.start self batch room
  seeds.Room.fill room1

/-- [pingo::seeds::{pingo::seeds::Seeds}::sums]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.sums_loop0.body
  (sizes : Slice Std.U8) (first : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← first + 8#usize
  let i1 := Slice.len sizes
  if i <= i1
  then
    let i2 ← first + 8#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sizes { start := first, «end» := i2 }
    let a := Array.repeat 8#usize seeds.EVEN
    let b ← Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a
    if b
    then let first1 ← first + 8#usize
         ok (cont first1)
    else ok (done first)
  else ok (done first)

/-- [pingo::seeds::{pingo::seeds::Seeds}::sums]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.sums_loop0
  (sizes : Slice Std.U8) (first : Std.Usize) : Result Std.Usize := do
  loop
    (fun first1 => seeds.Seeds.sums_loop0.body sizes first1)
    first

/-- [pingo::seeds::{pingo::seeds::Seeds}::sums]: loop body 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.sums_loop1_loop0.body
  (iter : core.ops.range.Range Std.Usize) (room : seeds.Room)
  (sums : seeds.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seeds.Room ×
    seeds.Sums) (seeds.Room × seeds.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, sums))
  | some i =>
    let (a, f) ← stream.Four.next room.four
    let i1 ← 8#usize * i
    let sums1 ← seeds.Sums.cut_even sums a i1
    ok (cont (iter1, { room with four := f }, sums1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::sums]: loop 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.sums_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (room : seeds.Room)
  (sums : seeds.Sums) :
  Result (seeds.Room × seeds.Sums)
  := do
  loop
    (fun (iter1, room1, sums1) => seeds.Seeds.sums_loop1_loop0.body iter1 room1
      sums1)
    (iter, room, sums)

/-- [pingo::seeds::{pingo::seeds::Seeds}::sums]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.sums_loop1.body
  (self : seeds.Seeds) (sizes : Slice Std.U8) (fields : Std.Usize)
  (first : Std.Usize) (batches : alloc.vec.Vec seeds.Batch) (limbs : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (plain : Bool) (room : seeds.Room)
  (sums : seeds.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × seeds.Room ×
    seeds.Sums) seeds.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
        batches b
    let room1 ← seeds.Seeds.start self b1 room
    let i ← first / 8#usize
    let (room2, sums1) ←
      seeds.Seeds.sums_loop1_loop0 { start := 0#usize, «end» := i } room1 sums
    let room3 ← seeds.Room.fill room2
    let v := room3.words
    let s := alloc.vec.Vec.deref v
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sizes
        { start := first }
    let sums2 ← seeds.Sums.cut sums1 s s1 fields first
    let b2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
        batches b
    let sums3 ← seeds.Sums.weigh sums2 0#usize limbs b2.weights
    if plain
    then
      let b3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
          batches b
      let sums4 ← seeds.Sums.add sums3 0#usize limbs b3.live
      ok (cont (iter1, true, room3, sums4))
    else ok (cont (iter1, false, room3, sums3))

/-- [pingo::seeds::{pingo::seeds::Seeds}::sums]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.sums_loop1
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds) (plain : Bool)
  (sizes : Slice Std.U8) (fields : Std.Usize) (first : Std.Usize)
  (batches : alloc.vec.Vec seeds.Batch) (limbs : Std.Usize) (room : seeds.Room)
  (sums : seeds.Sums) :
  Result seeds.Sums
  := do
  loop
    (fun (iter1, plain1, room1, sums1) => seeds.Seeds.sums_loop1.body self
      sizes fields first batches limbs iter1 plain1 room1 sums1)
    (iter, plain, room, sums)

/-- [pingo::seeds::{pingo::seeds::Seeds}::sums]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.sums
  (self : seeds.Seeds) (plain : Bool) (without : Std.U32) (label : Str)
  (input : Slice Std.U8) (sizes : Slice Std.U8) (fields : Std.Usize) :
  Result seeds.Sums
  := do
  let first ← seeds.Seeds.sums_loop0 sizes 0#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) sizes
      { start := first }
  let (words, limbs) ← seeds.extent s fields
  let batches ← seeds.Seeds.batches self without
  let limbs1 ← first + limbs
  let room ← seeds.Room.new label input words
  let sums ← seeds.Sums.new limbs1
  let i := alloc.vec.Vec.len batches
  seeds.Seeds.sums_loop1 { start := 0#usize, «end» := i } self plain sizes
    fields first batches limbs1 room sums

/-- [pingo::seeds::{pingo::seeds::Seeds}::points_of]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.points_of_loop0.body
  (self : seeds.Seeds) (sums : seeds.Sums) (sizes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × Std.Usize) (seeds.Seeds × seeds.Sums × (alloc.vec.Vec field.Fe)
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums, v, «at»))
  | some e =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        sums.weighed «at»
    let x ← field.Fe.signed i
    let at1 ← «at» + 1#usize
    let i1 ← Slice.index_usize sizes e
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← i2 + params.STEP_BITS
    let (at2, x1) ←
      if i3 > seeds.NARROW
      then
        do
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
            sums.weighed at1
        let f ← field.Fe.signed i4
        let i5 ← 1#u64 <<< seeds.CUT
        let f1 ← field.Fe.small i5
        let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
        let x2 ← field.Fe.Insts.CoreOpsArithAddFeFe.add x f2
        let at3 ← at1 + 1#usize
        ok (at3, x2)
      else ok (at1, x)
    let f ← field.Fe.Insts.CoreOpsArithMulFeFe.mul x1 self.unscale
    let v1 ← alloc.vec.Vec.push v f
    ok (cont (iter1, v1, at2))

/-- [pingo::seeds::{pingo::seeds::Seeds}::points_of]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.points_of_loop0
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (sums : seeds.Sums) (sizes : Slice Std.U8) (v : alloc.vec.Vec field.Fe)
  («at» : Std.Usize) :
  Result (seeds.Seeds × seeds.Sums × (alloc.vec.Vec field.Fe) × Std.Usize)
  := do
  loop
    (fun (iter1, v1, at1) => seeds.Seeds.points_of_loop0.body self sums sizes
      iter1 v1 at1)
    (iter, v, «at»)

/-- [pingo::seeds::{pingo::seeds::Seeds}::points_of]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.points_of_loop1.body
  (self : seeds.Seeds) (sums : seeds.Sums) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let s := alloc.vec.Vec.deref sums.weighed
    let i1 ← seeds.LIMBS * i
    let i2 ← «at» + i1
    let f ← seeds.field_of s i2
    let f1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f self.unscale
    let v1 ← alloc.vec.Vec.push v f1
    ok (cont (iter1, v1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::points_of]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.points_of_loop1
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (sums : seeds.Sums) (v : alloc.vec.Vec field.Fe) («at» : Std.Usize) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, v1) => seeds.Seeds.points_of_loop1.body self sums «at» iter1
      v1)
    (iter, v)

/-- [pingo::seeds::{pingo::seeds::Seeds}::points_of]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.points_of
  (self : seeds.Seeds) (sums : seeds.Sums) (sizes : Slice Std.U8)
  (fields : Std.Usize) :
  Result seeds.Points
  := do
  let i := Slice.len sizes
  let v := alloc.vec.Vec.with_capacity field.Fe i
  let v1 := alloc.vec.Vec.with_capacity field.Fe fields
  let i1 := Slice.len sizes
  let (self1, sums1, v2, «at») ←
    seeds.Seeds.points_of_loop0 { start := 0#usize, «end» := i1 } self sums
      sizes v 0#usize
  let v3 ←
    seeds.Seeds.points_of_loop1 { start := 0#usize, «end» := fields } self1
      sums1 v1 «at»
  ok { ints := v2, fields := v3 }

/-- [pingo::seeds::{pingo::seeds::Seeds}::known]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.known_loop0.body
  (sizes : Slice Std.U8) (sums : seeds.Sums)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I128)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × Std.Usize) (seeds.Sums × (alloc.vec.Vec Std.I128) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, v, «at»))
  | some e =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        sums.plain «at»
    let at1 ← «at» + 1#usize
    let i ← Slice.index_usize sizes e
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← i1 + params.STEP_BITS
    let (at2, x1) ←
      if i2 > seeds.NARROW
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
            sums.plain at1
        let i4 ← i3 <<< seeds.CUT
        let x2 ← lift (core.num.I128.wrapping_add x i4)
        let at3 ← at1 + 1#usize
        ok (at3, x2)
      else ok (at1, x)
    let v1 ← alloc.vec.Vec.push v x1
    ok (cont (iter1, v1, at2))

/-- [pingo::seeds::{pingo::seeds::Seeds}::known]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.known_loop0
  (iter : core.ops.range.Range Std.Usize) (sizes : Slice Std.U8)
  (sums : seeds.Sums) (v : alloc.vec.Vec Std.I128) («at» : Std.Usize) :
  Result (seeds.Sums × (alloc.vec.Vec Std.I128) × Std.Usize)
  := do
  loop
    (fun (iter1, v1, at1) => seeds.Seeds.known_loop0.body sizes sums iter1 v1
      at1)
    (iter, v, «at»)

/-- [pingo::seeds::{pingo::seeds::Seeds}::known]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.known_loop1.body
  (sums : seeds.Sums) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe)) (alloc.vec.Vec field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let s := alloc.vec.Vec.deref sums.plain
    let i1 ← seeds.LIMBS * i
    let i2 ← «at» + i1
    let f ← seeds.field_of s i2
    let v1 ← alloc.vec.Vec.push v f
    ok (cont (iter1, v1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::known]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.known_loop1
  (iter : core.ops.range.Range Std.Usize) (sums : seeds.Sums)
  (v : alloc.vec.Vec field.Fe) («at» : Std.Usize) :
  Result (alloc.vec.Vec field.Fe)
  := do
  loop
    (fun (iter1, v1) => seeds.Seeds.known_loop1.body sums «at» iter1 v1)
    (iter, v)

/-- [pingo::seeds::{pingo::seeds::Seeds}::known]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.known
  (self : seeds.Seeds) (label : Str) (input : Slice Std.U8)
  (sizes : Slice Std.U8) (fields : Std.Usize) :
  Result seeds.Known
  := do
  let sums ← seeds.Seeds.sums self true 0#u32 label input sizes fields
  let points ← seeds.Seeds.points_of self sums sizes fields
  let i := Slice.len sizes
  let v := alloc.vec.Vec.with_capacity Std.I128 i
  let v1 := alloc.vec.Vec.with_capacity field.Fe fields
  let i1 := Slice.len sizes
  let (sums1, v2, «at») ←
    seeds.Seeds.known_loop0 { start := 0#usize, «end» := i1 } sizes sums v
      0#usize
  let v3 ←
    seeds.Seeds.known_loop1 { start := 0#usize, «end» := fields } sums1 v1 «at»
  ok { ints := v2, fields := v3, points }

/-- [pingo::seeds::{pingo::seeds::Seeds}::points]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.points
  (self : seeds.Seeds) (owner : Std.Usize) (label : Str) (input : Slice Std.U8)
  (sizes : Slice Std.U8) (fields : Std.Usize) :
  Result seeds.Points
  := do
  let i ← 1#u32 <<< owner
  let s ← seeds.Seeds.sums self false i label input sizes fields
  seeds.Seeds.points_of self s sizes fields

/-- [pingo::seeds::{pingo::seeds::Seeds}::common]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.common
  (self : seeds.Seeds) (label : Str) (input : Slice Std.U8) :
  Result field.Fe
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s1 ← seeds.Seeds.sums self false 0#u32 label input s 1#usize
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let p ← seeds.Seeds.points_of self s1 s2 1#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) 
    p.fields 0#usize

/-- [pingo::seeds::BLIND]
    Source: 'glaze/shared/src/seeds.rs' -/
@[global_simps, irreducible] def _root_.pingo.seeds.BLIND : Str := Rust.toStr "pingo/blind"

/-- [pingo::seeds::{pingo::seeds::Seeds}::locks]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.locks_loop0_loop0.body
  (self : seeds.Seeds) (keepers : Slice Std.Usize)
  (batches : alloc.vec.Vec seeds.Batch) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : seeds.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seeds.Sums)
    (seeds.Seeds × seeds.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums))
  | some i =>
    let i1 ← seeds.LIMBS * i
    let i2 ← i + 1#usize
    let i3 ← seeds.LIMBS * i2
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
        batches b
    let i4 ← Slice.index_usize keepers i
    let a ← seeds.Seeds.lacking self b1 i4
    let sums1 ← seeds.Sums.weigh sums i1 i3 a
    let i5 ← Slice.index_usize keepers i
    if i5 = self.me
    then
      let i6 ← seeds.LIMBS * i
      let i7 ← i + 1#usize
      let i8 ← seeds.LIMBS * i7
      let b2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
          batches b
      let sums2 ← seeds.Sums.add sums1 i6 i8 b2.live
      ok (cont (iter1, sums2))
    else ok (cont (iter1, sums1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::locks]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.locks_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (keepers : Slice Std.Usize) (batches : alloc.vec.Vec seeds.Batch)
  (sums : seeds.Sums) (b : Std.Usize) :
  Result (seeds.Seeds × seeds.Sums)
  := do
  loop
    (fun (iter1, sums1) => seeds.Seeds.locks_loop0_loop0.body self keepers
      batches b iter1 sums1)
    (iter, sums)

/-- [pingo::seeds::{pingo::seeds::Seeds}::locks]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.locks_loop0.body
  (keepers : Slice Std.Usize) (batches : alloc.vec.Vec seeds.Batch)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : seeds.Seeds) (room : seeds.Room) (sums : seeds.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seeds.Seeds ×
    seeds.Room × seeds.Sums) (seeds.Seeds × seeds.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums))
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
        batches b
    let room1 ← seeds.Seeds.read self b1 room
    let v := room1.words
    let s := alloc.vec.Vec.deref v
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let sums1 ← seeds.Sums.cut sums s s1 count 0#usize
    let (self1, sums2) ←
      seeds.Seeds.locks_loop0_loop0 { start := 0#usize, «end» := count } self
        keepers batches sums1 b
    ok (cont (iter1, self1, room1, sums2))

/-- [pingo::seeds::{pingo::seeds::Seeds}::locks]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.locks_loop0
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (keepers : Slice Std.Usize) (batches : alloc.vec.Vec seeds.Batch)
  (count : Std.Usize) (room : seeds.Room) (sums : seeds.Sums) :
  Result (seeds.Seeds × seeds.Sums)
  := do
  loop
    (fun (iter1, self1, room1, sums1) => seeds.Seeds.locks_loop0.body keepers
      batches count iter1 self1 room1 sums1)
    (iter, self, room, sums)

/-- [pingo::seeds::{pingo::seeds::Seeds}::locks]: loop body 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.locks_loop1.body
  (self : seeds.Seeds) (keepers : Slice Std.Usize) (sums : seeds.Sums)
  (iter : core.ops.range.Range Std.Usize) (own : Option field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option field.Fe))
    (seeds.Seeds × seeds.Sums × (Option field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sums, own))
  | some i =>
    let i1 ← Slice.index_usize keepers i
    if i1 = self.me
    then
      let s := alloc.vec.Vec.deref sums.plain
      let i2 ← seeds.LIMBS * i
      let f ← seeds.field_of s i2
      ok (cont (iter1, some f))
    else ok (cont (iter1, own))

/-- [pingo::seeds::{pingo::seeds::Seeds}::locks]: loop 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.locks_loop1
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (keepers : Slice Std.Usize) (sums : seeds.Sums) (own : Option field.Fe) :
  Result (seeds.Seeds × seeds.Sums × (Option field.Fe))
  := do
  loop
    (fun (iter1, own1) => seeds.Seeds.locks_loop1.body self keepers sums iter1
      own1)
    (iter, own)

/-- [pingo::seeds::{pingo::seeds::Seeds}::locks]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.locks
  (self : seeds.Seeds) (view : Array Std.U8 64#usize)
  (keepers : Slice Std.Usize) :
  Result seeds.Locks
  := do
  let batches ← seeds.Seeds.batches self 0#u32
  let count := Slice.len keepers
  let room ← seeds.Room.keys view count
  let i ← seeds.LIMBS * count
  let sums ← seeds.Sums.new i
  let i1 := alloc.vec.Vec.len batches
  let (self1, sums1) ←
    seeds.Seeds.locks_loop0 { start := 0#usize, «end» := i1 } self keepers
      batches count room sums
  let (self2, sums2, own) ←
    seeds.Seeds.locks_loop1 { start := 0#usize, «end» := count } self1 keepers
      sums1 none
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let keys ← seeds.Seeds.points_of self2 sums2 s count
  let s1 ← lift (Array.to_slice view)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← seeds.Seeds.sums self2 false 0#u32 seeds.BLIND s1 s2 count
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let blinds ← seeds.Seeds.points_of self2 s3 s4 count
  let (v, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fe) keys.fields
  let (v1, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault field.Fe)
      blinds.fields
  ok { keys := v, blinds := v1, own }

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop body 3:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_sums_loop0_loop0_loop0_loop0.body
  (batches : alloc.vec.Vec seeds.Batch) (b : Std.Usize)
  (bits : Array Std.U64 4#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i1 ← Array.index_usize sum l
    let i2 ← Array.index_usize bits l
    let i3 ← i2 >>> i
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
        batches b
    let i4 ← Array.index_usize b1.live l
    let i5 ← lift (IScalar.hcast .U64 i4)
    let i6 ← lift (i3 &&& i5)
    let i7 ← lift (i6 &&& 1#u64)
    let i8 ← lift (core.num.U64.wrapping_add i1 i7)
    let a ← Array.update sum l i8
    ok (cont (iter1, a))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop 3:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_sums_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (batches : alloc.vec.Vec seeds.Batch)
  (b : Std.Usize) (bits : Array Std.U64 4#usize) (i : Std.Usize)
  (sum : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, sum1) => seeds.Seeds.bit_sums_loop0_loop0_loop0_loop0.body
      batches b bits i iter1 sum1)
    (iter, sum)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop body 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_sums_loop0_loop0_loop0.body
  (batches : alloc.vec.Vec seeds.Batch) (b : Std.Usize) (k : Std.Usize)
  (bits : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← params.SCORE_BITS * k
    let i2 ← i1 + i
    let (sum, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 4#usize)) v i2
    let sum1 ←
      seeds.Seeds.bit_sums_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := stream.LANES } batches b bits i sum
    let v1 := index_mut_back sum1
    ok (cont (iter1, v1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_sums_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (batches : alloc.vec.Vec seeds.Batch)
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) (b : Std.Usize) (k : Std.Usize)
  (bits : Array Std.U64 4#usize) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, v1) => seeds.Seeds.bit_sums_loop0_loop0_loop0.body batches b k
      bits iter1 v1)
    (iter, v)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_sums_loop0_loop0.body
  (active : Std.Usize) (slot : Std.Usize) (batches : alloc.vec.Vec seeds.Batch)
  (room : seeds.Room) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (seeds.Room × (alloc.vec.Vec (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, v))
  | some k =>
    let v1 := room.words
    let s := alloc.vec.Vec.deref v1
    let i ← k * active
    let i1 ← i + slot
    let i2 ← 16#usize * i1
    let i3 ← lift (UScalar.cast .U32 params.SCORE_BITS)
    let bits ← seeds.take s i2 i3
    let v2 ←
      seeds.Seeds.bit_sums_loop0_loop0_loop0
        { start := 0#usize, «end» := params.SCORE_BITS } batches v b k bits
    ok (cont (iter1, v2))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (active : Std.Usize)
  (slot : Std.Usize) (batches : alloc.vec.Vec seeds.Batch) (room : seeds.Room)
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) (b : Std.Usize) :
  Result (seeds.Room × (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, v1) => seeds.Seeds.bit_sums_loop0_loop0.body active slot
      batches room b iter1 v1)
    (iter, v)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_sums_loop0.body
  (self : seeds.Seeds) (active : Std.Usize) (slot : Std.Usize)
  (attempts : Std.Usize) (batches : alloc.vec.Vec seeds.Batch)
  (iter : core.ops.range.Range Std.Usize) (room : seeds.Room)
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seeds.Room ×
    (alloc.vec.Vec (Array Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
        batches b
    let room1 ← seeds.Seeds.read self b1 room
    let (room2, v1) ←
      seeds.Seeds.bit_sums_loop0_loop0 { start := 0#usize, «end» := attempts }
        active slot batches room1 v b
    ok (cont (iter1, room2, v1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (active : Std.Usize) (slot : Std.Usize) (attempts : Std.Usize)
  (batches : alloc.vec.Vec seeds.Batch) (room : seeds.Room)
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, room1, v1) => seeds.Seeds.bit_sums_loop0.body self active slot
      attempts batches iter1 room1 v1)
    (iter, room, v)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop body 6:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_sums_loop1_loop0_loop0.body
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) (k : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U16 13#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 13#usize))) (alloc.vec.Vec (Array Std.U16 13#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        13#usize)) out k
    let i1 ← Array.index_usize a i
    let i2 ← params.SCORE_BITS * k
    let i3 ← i2 + i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        4#usize)) v i3
    let i4 ← Array.index_usize a1 l
    let i5 ← lift (UScalar.cast .U16 i4)
    let i6 ← lift (core.num.U16.wrapping_add i1 i5)
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 13#usize)) out k
    let a3 ← Array.update a2 i i6
    let v1 := index_mut_back a3
    ok (cont (iter1, v1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop 6:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_sums_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (out : alloc.vec.Vec (Array Std.U16 13#usize)) (k : Std.Usize)
  (i : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U16 13#usize))
  := do
  loop
    (fun (iter1, out1) => seeds.Seeds.bit_sums_loop1_loop0_loop0.body v k i
      iter1 out1)
    (iter, out)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop body 5:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_sums_loop1_loop0.body
  (v : alloc.vec.Vec (Array Std.U64 4#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U16 13#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 13#usize))) (alloc.vec.Vec (Array Std.U16 13#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      seeds.Seeds.bit_sums_loop1_loop0_loop0
        { start := 0#usize, «end» := stream.LANES } v out k i
    ok (cont (iter1, out1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop 5:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_sums_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (out : alloc.vec.Vec (Array Std.U16 13#usize)) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U16 13#usize))
  := do
  loop
    (fun (iter1, out1) => seeds.Seeds.bit_sums_loop1_loop0.body v k iter1 out1)
    (iter, out)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop body 4:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_sums_loop1.body
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U16 13#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U16 13#usize))) (alloc.vec.Vec (Array Std.U16 13#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let out1 ←
      seeds.Seeds.bit_sums_loop1_loop0
        { start := 0#usize, «end» := params.SCORE_BITS } v out k
    ok (cont (iter1, out1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]: loop 4:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_sums_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (out : alloc.vec.Vec (Array Std.U16 13#usize)) :
  Result (alloc.vec.Vec (Array Std.U16 13#usize))
  := do
  loop
    (fun (iter1, out1) => seeds.Seeds.bit_sums_loop1.body v iter1 out1)
    (iter, out)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_sums]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.bit_sums
  (self : seeds.Seeds) (input : Slice Std.U8) (active : Std.Usize)
  (slot : Std.Usize) (attempts : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U16 13#usize))
  := do
  let batches ← seeds.Seeds.batches self 0#u32
  let i ← active * attempts
  let room ← seeds.Room.bits input i
  let a := Array.repeat 4#usize 0#u64
  let i1 ← params.SCORE_BITS * attempts
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU64) a
      i1
  let i2 := alloc.vec.Vec.len batches
  let v1 ←
    seeds.Seeds.bit_sums_loop0 { start := 0#usize, «end» := i2 } self active
      slot attempts batches room v
  let a1 := Array.repeat 13#usize 0#u16
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 13#usize core.clone.CloneU16) a1
      attempts
  seeds.Seeds.bit_sums_loop1 { start := 0#usize, «end» := attempts } v1 out

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop body 3:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_points_loop0_loop0_loop0_loop0.body
  (weights : Array Std.I64 4#usize) (bits : Array Std.U64 4#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (low : Array Std.U64 4#usize) (high : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × (Array Std.U64 4#usize)) ((Array Std.U64 4#usize) × (Array
    Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some l =>
    let i1 ← Array.index_usize bits l
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    let set ← core.num.U64.wrapping_neg i3
    let i4 ← Array.index_usize low l
    let i5 ← Array.index_usize weights l
    let i6 ← lift (IScalar.hcast .U32 i5)
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← lift (set &&& i7)
    let i9 ← lift (core.num.U64.wrapping_add i4 i8)
    let a ← Array.update low l i9
    let i10 ← Array.index_usize high l
    let i11 ← Array.index_usize weights l
    let i12 ← i11 >>> 32#i32
    let i13 ← lift (IScalar.hcast .U64 i12)
    let i14 ← lift (set &&& i13)
    let i15 ← lift (core.num.U64.wrapping_add i10 i14)
    let a1 ← Array.update high l i15
    ok (cont (iter1, a, a1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop 3:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_points_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Array Std.I64 4#usize)
  (bits : Array Std.U64 4#usize) (i : Std.Usize) (low : Array Std.U64 4#usize)
  (high : Array Std.U64 4#usize) :
  Result ((Array Std.U64 4#usize) × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, low1, high1) =>
      seeds.Seeds.bit_points_loop0_loop0_loop0_loop0.body weights bits i iter1
      low1 high1)
    (iter, low, high)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop body 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_points_loop0_loop0_loop0.body
  (a : Std.Usize) (weights : Array Std.I64 4#usize)
  (bits : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize)) × (alloc.vec.Vec (Array Std.U64 4#usize)))
    ((alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec (Array Std.U64
    4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let i1 ← params.SCORE_BITS * a
    let i2 ← i1 + i
    let (low, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 4#usize)) v i2
    let i3 ← params.SCORE_BITS * a
    let i4 ← i3 + i
    let (high, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 4#usize)) v1 i4
    let (low1, high1) ←
      seeds.Seeds.bit_points_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := stream.LANES } weights bits i low high
    let v2 := index_mut_back1 high1
    let v3 := index_mut_back low1
    ok (cont (iter1, v3, v2))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop 2:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_points_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) (a : Std.Usize)
  (weights : Array Std.I64 4#usize) (bits : Array Std.U64 4#usize) :
  Result ((alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec (Array
    Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, v2, v3) => seeds.Seeds.bit_points_loop0_loop0_loop0.body a
      weights bits iter1 v2 v3)
    (iter, v, v1)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop body 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_points_loop0_loop0.body
  (self : seeds.Seeds) (actives : Slice Std.Usize) (attempt : Std.Usize)
  (batches : alloc.vec.Vec seeds.Batch) (active : Std.Usize)
  (room : seeds.Room) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize)) × (alloc.vec.Vec (Array Std.U64 4#usize))) (seeds.Room ×
    (alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec (Array Std.U64
    4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, v, v1))
  | some a =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
        batches b
    let i ← Slice.index_usize actives a
    let weights ← seeds.Seeds.lacking self b1 i
    let v2 := room.words
    let s := alloc.vec.Vec.deref v2
    let i1 ← attempt * active
    let i2 ← i1 + a
    let i3 ← 16#usize * i2
    let i4 ← lift (UScalar.cast .U32 params.SCORE_BITS)
    let bits ← seeds.take s i3 i4
    let (v3, v4) ←
      seeds.Seeds.bit_points_loop0_loop0_loop0
        { start := 0#usize, «end» := params.SCORE_BITS } v v1 a weights bits
    ok (cont (iter1, v3, v4))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop 1:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_points_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (actives : Slice Std.Usize) (attempt : Std.Usize)
  (batches : alloc.vec.Vec seeds.Batch) (active : Std.Usize)
  (room : seeds.Room) (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) (b : Std.Usize) :
  Result (seeds.Room × (alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec
    (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, v2, v3) => seeds.Seeds.bit_points_loop0_loop0.body self
      actives attempt batches active room b iter1 v2 v3)
    (iter, v, v1)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop body 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_points_loop0.body
  (self : seeds.Seeds) (actives : Slice Std.Usize) (attempt : Std.Usize)
  (batches : alloc.vec.Vec seeds.Batch) (active : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room : seeds.Room)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seeds.Room ×
    (alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec (Array Std.U64
    4#usize))) ((alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec (Array
    Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some b =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seeds.Batch)
        batches b
    let room1 ← seeds.Seeds.read self b1 room
    let (room2, v2, v3) ←
      seeds.Seeds.bit_points_loop0_loop0 { start := 0#usize, «end» := active }
        self actives attempt batches active room1 v v1 b
    ok (cont (iter1, room2, v2, v3))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop 0:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_points_loop0
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (actives : Slice Std.Usize) (attempt : Std.Usize)
  (batches : alloc.vec.Vec seeds.Batch) (active : Std.Usize)
  (room : seeds.Room) (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result ((alloc.vec.Vec (Array Std.U64 4#usize)) × (alloc.vec.Vec (Array
    Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, room1, v2, v3) => seeds.Seeds.bit_points_loop0.body self
      actives attempt batches active iter1 room1 v2 v3)
    (iter, room, v, v1)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop body 6:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_points_loop1_loop0_loop0.body
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) (a : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some l =>
    let i1 ← params.SCORE_BITS * a
    let i2 ← i1 + i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        4#usize)) v i2
    let low ← Array.index_usize a1 l
    let i3 ← params.SCORE_BITS * a
    let i4 ← i3 + i
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        4#usize)) v1 i4
    let high ← Array.index_usize a2 l
    let i5 ← lift (UScalar.hcast .I128 low)
    let i6 ← lift (core.num.I128.wrapping_add sum i5)
    let i7 ← lift (UScalar.hcast .I64 high)
    let i8 ← lift (IScalar.cast .I128 i7)
    let i9 ← i8 <<< 32#i32
    let sum1 ← lift (core.num.I128.wrapping_add i6 i9)
    ok (cont (iter1, sum1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop 6:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_points_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) (a : Std.Usize) (i : Std.Usize)
  (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => seeds.Seeds.bit_points_loop1_loop0_loop0.body v v1 a
      i iter1 sum1)
    (iter, sum)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop body 5:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_points_loop1_loop0.body
  (self : seeds.Seeds) (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize)) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array field.Fe 13#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    field.Fe 13#usize))) (seeds.Seeds × (alloc.vec.Vec (Array field.Fe
    13#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let sum ←
      seeds.Seeds.bit_points_loop1_loop0_loop0
        { start := 0#usize, «end» := stream.LANES } v v1 a i 0#i128
    let f ← field.Fe.signed sum
    let f1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f self.unscale
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        field.Fe 13#usize)) out a
    let a2 ← Array.update a1 i f1
    let v2 := index_mut_back a2
    ok (cont (iter1, v2))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop 5:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_points_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize))
  (out : alloc.vec.Vec (Array field.Fe 13#usize)) (a : Std.Usize) :
  Result (seeds.Seeds × (alloc.vec.Vec (Array field.Fe 13#usize)))
  := do
  loop
    (fun (iter1, out1) => seeds.Seeds.bit_points_loop1_loop0.body self v v1 a
      iter1 out1)
    (iter, out)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop body 4:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop_body]
def _root_.pingo.seeds.Seeds.bit_points_loop1.body
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (out : alloc.vec.Vec (Array field.Fe 13#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seeds.Seeds ×
    (alloc.vec.Vec (Array field.Fe 13#usize))) (alloc.vec.Vec (Array field.Fe
    13#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let (self1, out1) ←
      seeds.Seeds.bit_points_loop1_loop0
        { start := 0#usize, «end» := params.SCORE_BITS } self v v1 out a
    ok (cont (iter1, self1, out1))

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]: loop 4:
    Source: 'glaze/shared/src/seeds.rs' -/
@[rust_loop]
def _root_.pingo.seeds.Seeds.bit_points_loop1
  (iter : core.ops.range.Range Std.Usize) (self : seeds.Seeds)
  (v : alloc.vec.Vec (Array Std.U64 4#usize))
  (v1 : alloc.vec.Vec (Array Std.U64 4#usize))
  (out : alloc.vec.Vec (Array field.Fe 13#usize)) :
  Result (alloc.vec.Vec (Array field.Fe 13#usize))
  := do
  loop
    (fun (iter1, self1, out1) => seeds.Seeds.bit_points_loop1.body v v1 iter1
      self1 out1)
    (iter, self, out)

/-- [pingo::seeds::{pingo::seeds::Seeds}::bit_points]:
    Source: 'glaze/shared/src/seeds.rs' -/
def _root_.pingo.seeds.Seeds.bit_points
  (self : seeds.Seeds) (input : Slice Std.U8) (actives : Slice Std.Usize)
  (attempt : Std.Usize) :
  Result (alloc.vec.Vec (Array field.Fe 13#usize))
  := do
  let batches ← seeds.Seeds.batches self 0#u32
  let active := Slice.len actives
  let i ← attempt + 1#usize
  let i1 ← active * i
  let room ← seeds.Room.bits input i1
  let a := Array.repeat 4#usize 0#u64
  let i2 ← params.SCORE_BITS * active
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU64) a
      i2
  let a1 := Array.repeat 4#usize 0#u64
  let i3 ← params.SCORE_BITS * active
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 4#usize core.clone.CloneU64) a1
      i3
  let i4 := alloc.vec.Vec.len batches
  let (v2, v3) ←
    seeds.Seeds.bit_points_loop0 { start := 0#usize, «end» := i4 } self actives
      attempt batches active room v v1
  let a2 := Array.repeat 13#usize field.Fe.ZERO
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 13#usize
      field.Fe.Insts.CoreCloneClone) a2 active
  seeds.Seeds.bit_points_loop1 { start := 0#usize, «end» := active } self v2 v3
    out

end pingo
