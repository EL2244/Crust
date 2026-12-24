-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::stock::{impl core::cmp::PartialEq<frazil_robust::stock::Mark> for frazil_robust::stock::Mark}::eq]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Mark.Insts.CoreCmpPartialEqMark.eq
  (self : stock.Mark) (other : stock.Mark) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [frazil_robust::stock::{impl core::cmp::PartialEq<frazil_robust::stock::Mark> for frazil_robust::stock::Mark}]
    Source: 'frazil-robust/src/stock.rs' -/
@[reducible]
impl_def stock.Mark.Insts.CoreCmpPartialEqMark : core.cmp.PartialEq stock.Mark
  stock.Mark := {
  eq := stock.Mark.Insts.CoreCmpPartialEqMark.eq
  ne := core.cmp.PartialEq.ne.trait_default
    stock.Mark.Insts.CoreCmpPartialEqMark
}

/-- [frazil_robust::stock::begins]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.begins
  (digest : Array Std.U8 64#usize) (first : Slice Std.U8) : Result Bool := do
  let i := Slice.len first
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
      { «end» := i }
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s first

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::batch]: loop body 0:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.stock.Stock.batch_loop.body
  (v : alloc.vec.Vec stock.Held) (first : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let b1 := core.option.Option.is_none out
    if b1
    then
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
          v b
      let b2 ← stock.begins h.digest first
      if b2
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::batch]: loop 0:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_robust.stock.Stock.batch_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Held)
  (first : Slice Std.U8) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => stock.Stock.batch_loop.body v first iter1 out1)
    (iter, out)

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::batch]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.batch
  (self : stock.Stock) (first : Slice Std.U8) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self
  stock.Stock.batch_loop { start := 0#usize, «end» := i } self first none

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::count]: loop body 0:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.stock.Stock.count_loop0.body
  (v : alloc.vec.Vec (Option stock.Ready))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    3#usize)) (Array Std.Usize 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        stock.Ready)) v i
    let b := core.option.Option.is_some o1
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← Array.index_usize out 0#usize
    let i3 ← i2 + i1
    let a ← Array.update out 0#usize i3
    ok (cont (iter1, a))

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::count]: loop 0:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_robust.stock.Stock.count_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option stock.Ready)) (out : Array Std.Usize 3#usize) :
  Result (Array Std.Usize 3#usize)
  := do
  loop
    (fun (iter1, out1) => stock.Stock.count_loop0.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::count]: loop body 1:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.stock.Stock.count_loop1.body
  (v : alloc.vec.Vec (Option (items.Kit × stock.Mark)))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    3#usize)) (Array Std.Usize 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (items.Kit × stock.Mark))) v i
    let b := core.option.Option.is_some o1
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← Array.index_usize out 1#usize
    let i3 ← i2 + i1
    let a ← Array.update out 1#usize i3
    ok (cont (iter1, a))

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::count]: loop 1:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_robust.stock.Stock.count_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option (items.Kit × stock.Mark)))
  (out : Array Std.Usize 3#usize) :
  Result (Array Std.Usize 3#usize)
  := do
  loop
    (fun (iter1, out1) => stock.Stock.count_loop1.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::count]: loop body 2:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.stock.Stock.count_loop2.body
  (v : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.Usize 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    3#usize)) (Array Std.Usize 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← Array.index_usize out 2#usize
    let i3 ← i2 + i1
    let a ← Array.update out 2#usize i3
    ok (cont (iter1, a))

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::count]: loop 2:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_robust.stock.Stock.count_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (out : Array Std.Usize 3#usize) :
  Result (Array Std.Usize 3#usize)
  := do
  loop
    (fun (iter1, out1) => stock.Stock.count_loop2.body v iter1 out1)
    (iter, out)

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::count]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.count
  (self : stock.Stock) (b : Std.Usize) : Result (Array Std.Usize 3#usize) := do
  let held ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held) self
      b
  let out := Array.repeat 3#usize 0#usize
  let i := alloc.vec.Vec.len held.attempts
  let out1 ←
    stock.Stock.count_loop0 { start := 0#usize, «end» := i } held.attempts out
  let i1 := alloc.vec.Vec.len held.kits
  let out2 ←
    stock.Stock.count_loop1 { start := 0#usize, «end» := i1 } held.kits out1
  let i2 := alloc.vec.Vec.len held.coins
  stock.Stock.count_loop2 { start := 0#usize, «end» := i2 } held.coins out2

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::sweep]: loop body 0:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.stock.Stock.sweep_loop.body
  (self : stock.Stock) (b : Std.Usize) :
  Result (ControlFlow (stock.Stock × Std.Usize) (alloc.vec.Vec stock.Held))
  := do
  let i := alloc.vec.Vec.len self
  if b < i
  then
    let a ← stock.Stock.count self b
    let a1 := Array.repeat 3#usize 0#usize
    let b1 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a a1
    if b1
    then
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
          self b
      if h.waits
      then let b2 ← b + 1#usize
           ok (cont (self, b2))
      else let (_, v) ← alloc.vec.Vec.remove Global self b
           ok (cont (v, b))
    else let b2 ← b + 1#usize
         ok (cont (self, b2))
  else ok (done self)

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::sweep]: loop 0:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_robust.stock.Stock.sweep_loop
  (self : stock.Stock) (b : Std.Usize) :
  Result (alloc.vec.Vec stock.Held)
  := do
  loop
    (fun (self1, b1) => stock.Stock.sweep_loop.body self1 b1)
    (self, b)

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::sweep]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.sweep (self : stock.Stock) : Result stock.Stock := do
  let v ← stock.Stock.sweep_loop self 0#usize
  ok v

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::kit]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.kit
  (self : stock.Stock) («name» : frazil.view.Name) :
  Result (Option ((items.Kit × stock.Mark) × stock.Held))
  := do
  let s ← lift (Array.to_slice «name».batch)
  let o ← stock.Stock.batch self s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let held ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
        self val
    let s1 := alloc.vec.Vec.deref held.kits
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option
        (items.Kit × stock.Mark))) s1 «name».index
    match o1 with
    | none => ok none
    | some o2 =>
      match o2 with
      | none => ok none
      | some x => ok (some (x, held))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((items.Kit × stock.Mark) × stock.Held) residual

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::attempt]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.attempt
  (self : stock.Stock) («name» : frazil.view.Name) :
  Result (Option (stock.Ready × stock.Held))
  := do
  let s ← lift (Array.to_slice «name».batch)
  let o ← stock.Stock.batch self s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let held ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
        self val
    let s1 := alloc.vec.Vec.deref held.attempts
    let o1 ←
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option
        stock.Ready)) s1 «name».index
    match o1 with
    | none => ok none
    | some o2 =>
      match o2 with
      | none => ok none
      | some x => ok (some (x, held))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (stock.Ready × stock.Held) residual

/-- [frazil_robust::stock::remark_kit]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.remark_kit
  (place : Option (items.Kit × stock.Mark)) (mark : stock.Mark) :
  Result (Option (items.Kit × stock.Mark))
  := do
  match place with
  | none => ok none
  | some x => let (k, _) := x
              ok (some (k, mark))

/-- [frazil_robust::stock::{frazil_robust::stock::Held}::mark_kit]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Held.mark_kit
  (self : stock.Held) (index : Std.Usize) (mark : Option stock.Mark) :
  Result stock.Held
  := do
  let i := alloc.vec.Vec.len self.kits
  if index < i
  then
    match mark with
    | none =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          (items.Kit × stock.Mark))) self.kits index
      let v := index_mut_back none
      ok { self with kits := v }
    | some mark1 =>
      let (o, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          (items.Kit × stock.Mark))) self.kits index
      let o1 ← stock.remark_kit o mark1
      let v := index_mut_back o1
      ok { self with kits := v }
  else ok self

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::mark_kit]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.mark_kit
  (self : stock.Stock) («name» : frazil.view.Name) (mark : Option stock.Mark) :
  Result stock.Stock
  := do
  let s ← lift (Array.to_slice «name».batch)
  let o ← stock.Stock.batch self s
  match o with
  | none => ok self
  | some b =>
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        stock.Held) self b
    let h1 ← stock.Held.mark_kit h «name».index mark
    let v := index_mut_back h1
    ok v

/-- [frazil_robust::stock::remark_attempt]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.remark_attempt
  (place : Option stock.Ready) (mark : stock.Mark) :
  Result (Option stock.Ready)
  := do
  match place with
  | none => ok none
  | some x => ok (some { x with mark })

/-- [frazil_robust::stock::{frazil_robust::stock::Held}::mark_attempt]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Held.mark_attempt
  (self : stock.Held) (index : Std.Usize) (mark : Option stock.Mark) :
  Result stock.Held
  := do
  let i := alloc.vec.Vec.len self.attempts
  if index < i
  then
    match mark with
    | none =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          stock.Ready)) self.attempts index
      let v := index_mut_back none
      ok { self with attempts := v }
    | some mark1 =>
      let (o, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          stock.Ready)) self.attempts index
      let o1 ← stock.remark_attempt o mark1
      let v := index_mut_back o1
      ok { self with attempts := v }
  else ok self

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::mark_attempt]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.mark_attempt
  (self : stock.Stock) («name» : frazil.view.Name) (mark : Option stock.Mark) :
  Result stock.Stock
  := do
  let s ← lift (Array.to_slice «name».batch)
  let o ← stock.Stock.batch self s
  match o with
  | none => ok self
  | some b =>
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        stock.Held) self b
    let h1 ← stock.Held.mark_attempt h «name».index mark
    let v := index_mut_back h1
    ok v

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::kit_mark]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.kit_mark
  (self : stock.Stock) («name» : frazil.view.Name) :
  Result (Option stock.Mark)
  := do
  let o ← stock.Stock.kit self «name»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let ((_, m), _) := p
    ok (some m)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      stock.Mark residual

/-- [frazil_robust::stock::marked]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.marked
  (held : Option stock.Mark) (mark : stock.Mark) : Result Bool := do
  match held with
  | none => ok false
  | some x => stock.Mark.Insts.CoreCmpPartialEqMark.eq x mark

/-- [frazil_robust::stock::{impl core::default::Default for frazil_robust::stock::Stock}::default]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.Insts.CoreDefaultDefault.default : Result stock.Stock := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default stock.Held
  ok v

/-- [frazil_robust::stock::{frazil_robust::stock::Held}::spend_coin]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Held.spend_coin
  (self : stock.Held) (index : Std.Usize) : Result stock.Held := do
  let i := alloc.vec.Vec.len self.coins
  if index < i
  then
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        self.coins index
    let v := index_mut_back false
    ok { self with coins := v }
  else ok self

/-- [frazil_robust::stock::{frazil_robust::stock::Stock}::spend]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Stock.spend
  (self : stock.Stock) (b : Std.Usize) (kind : Std.U8) (index : Std.Usize) :
  Result stock.Stock
  := do
  match kind with
  | 0#uscalar =>
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        stock.Held) self b
    let h1 ← stock.Held.mark_attempt h index none
    let v := index_mut_back h1
    ok v
  | 1#uscalar =>
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        stock.Held) self b
    let h1 ← stock.Held.mark_kit h index none
    let v := index_mut_back h1
    ok v
  | 2#uscalar =>
    let (h, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        stock.Held) self b
    let h1 ← stock.Held.spend_coin h index
    let v := index_mut_back h1
    ok v
  | _ => let (h, v) ← alloc.vec.Vec.remove Global self b
         core.mem.drop h
         ok v

/-- [frazil_robust::stock::sent]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.sent (place : Option stock.Ready) : Result Bool := do
  match place with
  | none => ok false
  | some x => stock.Mark.Insts.CoreCmpPartialEqMark.eq x.mark stock.Mark.Sent

/-- [frazil_robust::stock::{frazil_robust::stock::Held}::spend_sent]: loop body 0:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.stock.Held.spend_sent_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option stock.Ready)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option stock.Ready))) (alloc.vec.Vec (Option stock.Ready)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        stock.Ready)) v a
    let b ← stock.sent o1
    if b
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          stock.Ready)) v a
      let v1 := index_mut_back none
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [frazil_robust::stock::{frazil_robust::stock::Held}::spend_sent]: loop 0:
    Source: 'frazil-robust/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_robust.stock.Held.spend_sent_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option stock.Ready)) :
  Result (alloc.vec.Vec (Option stock.Ready))
  := do
  loop
    (fun (iter1, v1) => stock.Held.spend_sent_loop.body iter1 v1)
    (iter, v)

/-- [frazil_robust::stock::{frazil_robust::stock::Held}::spend_sent]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Held.spend_sent (self : stock.Held) : Result stock.Held := do
  let i := alloc.vec.Vec.len self.attempts
  let v ←
    stock.Held.spend_sent_loop { start := 0#usize, «end» := i } self.attempts
  ok { self with attempts := v }

/-- [frazil_robust::stock::{impl core::clone::Clone for frazil_robust::stock::Mark}::clone]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Mark.Insts.CoreCloneClone.clone
  (self : stock.Mark) : Result stock.Mark := do
  ok self

/-- Trait implementation: [frazil_robust::stock::{impl core::clone::Clone for frazil_robust::stock::Mark}]
    Source: 'frazil-robust/src/stock.rs' -/
@[reducible]
def _root_.frazil_robust.stock.Mark.Insts.CoreCloneClone : core.clone.Clone stock.Mark := {
  clone := stock.Mark.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_robust::stock::{impl core::marker::Copy for frazil_robust::stock::Mark}]
    Source: 'frazil-robust/src/stock.rs' -/
@[reducible]
def _root_.frazil_robust.stock.Mark.Insts.CoreMarkerCopy : core.marker.Copy stock.Mark := {
  cloneInst := stock.Mark.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil_robust::stock::{impl core::marker::StructuralPartialEq for frazil_robust::stock::Mark}]
    Source: 'frazil-robust/src/stock.rs' -/
@[reducible]
def _root_.frazil_robust.stock.Mark.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq stock.Mark := {
}

/-- [frazil_robust::stock::{impl core::cmp::Eq for frazil_robust::stock::Mark}::assert_fields_are_eq]:
    Source: 'frazil-robust/src/stock.rs' -/
def _root_.frazil_robust.stock.Mark.Insts.CoreCmpEq.assert_fields_are_eq
  (self : stock.Mark) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_robust::stock::{impl core::cmp::Eq for frazil_robust::stock::Mark}]
    Source: 'frazil-robust/src/stock.rs' -/
@[reducible]
def _root_.frazil_robust.stock.Mark.Insts.CoreCmpEq : core.cmp.Eq stock.Mark := {
  partialEqInst := stock.Mark.Insts.CoreCmpPartialEqMark
  assert_fields_are_eq := stock.Mark.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [frazil_robust::stock::{impl core::default::Default for frazil_robust::stock::Stock}]
    Source: 'frazil-robust/src/stock.rs' -/
@[reducible]
def _root_.frazil_robust.stock.Stock.Insts.CoreDefaultDefault : core.default.Default stock.Stock
  := {
  default := stock.Stock.Insts.CoreDefaultDefault.default
}

end frazil_robust
