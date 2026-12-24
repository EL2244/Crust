-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngine.Types
import Rust.LargeEngine.Ext
import Rust.LargeEngine.Funs.Base
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : Ext]

/-- [large_engine::points::double]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.double
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← Array.index_usize a 7#usize
  let top ← baseBaseInst.neg i
  let i1 ← Array.index_usize a 0#usize
  let i2 ← baseBaseInst.add i1 top
  let i3 ← Array.index_usize a 1#usize
  let i4 ← Array.index_usize a 2#usize
  let i5 ← baseBaseInst.add i4 top
  let i6 ← Array.index_usize a 3#usize
  let i7 ← baseBaseInst.add i6 top
  let i8 ← Array.index_usize a 4#usize
  let i9 ← Array.index_usize a 5#usize
  let i10 ← Array.index_usize a 6#usize
  ok (Array.make 8#usize [ top, i2, i3, i5, i7, i8, i9, i10 ])

/-- [large_engine::points::mul]: loop body 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.mul_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (b : Array Std.U64 8#usize) (shifted : Array Std.U64 8#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let i ← Array.index_usize out d
    let i1 ← Array.index_usize shifted d
    let i2 ← Array.index_usize b c
    let i3 ← baseBaseInst.mul i1 i2
    let i4 ← baseBaseInst.add i i3
    let a ← Array.update out d i4
    ok (cont (iter1, a))

/-- [large_engine::points::mul]: loop 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.mul_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U64 8#usize)
  (out : Array Std.U64 8#usize) (shifted : Array Std.U64 8#usize)
  (c : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => points.mul_loop0_loop0.body baseBaseInst b shifted c
      iter1 out1)
    (iter, out)

/-- [large_engine::points::mul]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.mul_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (b : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) (shifted : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U64 8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let r ← baseBaseInst.RING
    let i ← base.Ring.planes r
    let out1 ←
      points.mul_loop0_loop0 baseBaseInst { start := 0#usize, «end» := i } b
        out shifted c
    let shifted1 ← points.double baseBaseInst shifted
    ok (cont (iter1, out1, shifted1))

/-- [large_engine::points::mul]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.mul_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U64 8#usize)
  (out : Array Std.U64 8#usize) (shifted : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1, shifted1) => points.mul_loop0.body baseBaseInst b iter1
      out1 shifted1)
    (iter, out, shifted)

/-- [large_engine::points::mul]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.mul
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  let r ← baseBaseInst.RING
  let i ← base.Ring.planes r
  points.mul_loop0 baseBaseInst { start := 0#usize, «end» := i } b out a

/-- [large_engine::points::sub]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.sub_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize a c
    let i1 ← Array.index_usize b c
    let i2 ← baseBaseInst.neg i1
    let i3 ← baseBaseInst.add i i2
    let a1 ← Array.update out c i3
    ok (cont (iter1, a1))

/-- [large_engine::points::sub]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.sub_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (b : Array Std.U64 8#usize) (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => points.sub_loop.body baseBaseInst a b iter1 out1)
    (iter, out)

/-- [large_engine::points::sub]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.sub
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Array Std.U64 8#usize) (b : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  let r ← baseBaseInst.RING
  let i ← base.Ring.planes r
  points.sub_loop baseBaseInst { start := 0#usize, «end» := i } a b out

/-- [large_engine::points::constant]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.constant (a : Std.U64) : Result (Array Std.U64 8#usize) := do
  ok
    (Array.make 8#usize [ a, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64 ])

/-- [large_engine::points::inverse]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.inverse_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize)
  (square : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U64 8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let square1 ← points.mul baseBaseInst square square
    let out1 ← points.mul baseBaseInst out square1
    ok (cont (iter1, out1, square1))

/-- [large_engine::points::inverse]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.inverse_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize)
  (square : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1, square1) => points.inverse_loop0.body baseBaseInst iter1
      out1 square1)
    (iter, out, square)

/-- [large_engine::points::inverse]: loop body 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.inverse_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let a1 ← points.constant 2#u64
    let a2 ← points.mul baseBaseInst a out
    let a3 ← points.sub baseBaseInst a1 a2
    let out1 ← points.mul baseBaseInst out a3
    ok (cont (iter1, out1))

/-- [large_engine::points::inverse]: loop 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.inverse_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 8#usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => points.inverse_loop1.body baseBaseInst a iter1 out1)
    (iter, out)

/-- [large_engine::points::inverse]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.inverse
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (a : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let r ← baseBaseInst.RING
  let b ←
    core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing r
      base.Ring.Huge
  massert b
  let r1 ← baseBaseInst.RING
  let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq r1 base.Ring.Q
  if b1
  then
    let i ← Array.index_usize a 0#usize
    let i1 ← baseBaseInst.inverse i
    points.constant i1
  else
    let out ← points.constant 1#u64
    let out1 ←
      points.inverse_loop0 baseBaseInst { start := 1#usize, «end» := 8#usize }
        out a
    let r2 ← baseBaseInst.RING
    let b2 ← base.Ring.Insts.CoreCmpPartialEqRing.eq r2 base.Ring.Bit
    let i ← if b2
            then ok 0#usize
            else ok 6#usize
    points.inverse_loop1 baseBaseInst { start := 0#usize, «end» := i } a out1

/-- [large_engine::points::traces]: loop body 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.traces_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 15#usize) (column : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    15#usize) × (Array Std.U64 8#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize out k
    let i1 ← Array.index_usize column c
    let i2 ← baseBaseInst.add i i1
    let a ← Array.update out k i2
    let column1 ← points.double baseBaseInst column
    ok (cont (iter1, a, column1))

/-- [large_engine::points::traces]: loop 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.traces_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 15#usize)
  (k : Std.Usize) (column : Array Std.U64 8#usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, out1, column1) => points.traces_loop0_loop0.body baseBaseInst
      k iter1 out1 column1)
    (iter, out, column)

/-- [large_engine::points::traces]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.traces_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 15#usize)
  (power : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    15#usize) × (Array Std.U64 8#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let r ← baseBaseInst.RING
    let i ← base.Ring.planes r
    let out1 ←
      points.traces_loop0_loop0 baseBaseInst { start := 0#usize, «end» := i }
        out k power
    let power1 ← points.double baseBaseInst power
    ok (cont (iter1, out1, power1))

/-- [large_engine::points::traces]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.traces_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 15#usize)
  (power : Array Std.U64 8#usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, out1, power1) => points.traces_loop0.body baseBaseInst iter1
      out1 power1)
    (iter, out, power)

/-- [large_engine::points::traces]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.traces
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word) :
  Result (Array Std.U64 15#usize)
  := do
  let out := Array.repeat 15#usize 0#u64
  let power ← points.constant 1#u64
  points.traces_loop0 baseBaseInst { start := 0#usize, «end» := 15#usize } out
    power

/-- [large_engine::points::IN]
    Source: 'large-engine/src/points.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.points.IN : Array (Array Std.U64 8#usize) 4#usize :=
  Array.make 4#usize [
    Array.make 8#usize [
      3476627176237639216#u64, 11997644755649384676#u64,
      6749083484874920942#u64, 12478014058485720151#u64,
      8098182675772839156#u64, 13566555097470181537#u64,
      8102496332164412485#u64, 16837088848111677560#u64
      ],
    Array.make 8#usize [
      12988675856523743016#u64, 7719979888525375110#u64,
      1849440406602624794#u64, 8978956359042408388#u64,
      13116405167341403841#u64, 5311855014885784498#u64,
      10929532105100402263#u64, 13493889719066733199#u64
      ],
    Array.make 8#usize [
      15813401787629394448#u64, 10839901880143713959#u64,
      15652558938510430426#u64, 970375145299099080#u64,
      9098040141240468622#u64, 9599731304843715351#u64,
      16315719850982110829#u64, 16068244713574892152#u64
      ],
    Array.make 8#usize [
      4614783327028326553#u64, 6335961623100629487#u64,
      12642405317431127070#u64, 14466142584591875613#u64,
      6580860163064391613#u64, 8415346730219421846#u64,
      1545739859172177655#u64, 8941008940375351937#u64
      ]
    ]

/-- [large_engine::points::OUT]
    Source: 'large-engine/src/points.rs' -/
@[global_simps, irreducible]
def _root_.large_engine.points.OUT : Array (Array Std.U64 8#usize) 4#usize :=
  Array.make 4#usize [
    Array.make 8#usize [
      1#u64, 11834079339380554147#u64, 11918195485921807741#u64,
      8526500092435829224#u64, 10046300674727053412#u64,
      14998228153931739407#u64, 11333757480768495080#u64,
      1323161222717908694#u64
      ],
    Array.make 8#usize [
      1#u64, 11986102412039607817#u64, 15546144501887507216#u64,
      14918925122685875289#u64, 16979097339213572497#u64,
      6011698602307361419#u64, 1477961527098293382#u64, 9002404463760050498#u64
      ],
    Array.make 8#usize [
      1#u64, 11703391690563912568#u64, 5655749253002761569#u64,
      10920868932589946359#u64, 8512509175418566440#u64,
      18407452966118984161#u64, 8735065010224246320#u64,
      9221246060283332440#u64
      ],
    Array.make 8#usize [
      1#u64, 9562715273567789451#u64, 10904752190528749685#u64,
      8795028152852033411#u64, 5116278358314234766#u64,
      18313673410966851906#u64, 11799539356100395691#u64,
      10299087683692232983#u64
      ]
    ]

/-- [large_engine::points::{impl core::clone::Clone for large_engine::points::Terms}::clone]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.Insts.CoreCloneClone.clone
  (self : points.Terms) : Result points.Terms := do
  ok self

/-- Trait implementation: [large_engine::points::{impl core::clone::Clone for large_engine::points::Terms}]
    Source: 'large-engine/src/points.rs' -/
@[reducible]
def _root_.large_engine.points.Terms.Insts.CoreCloneClone : core.clone.Clone points.Terms := {
  clone := points.Terms.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [large_engine::points::{impl core::marker::Copy for large_engine::points::Terms}]
    Source: 'large-engine/src/points.rs' -/
@[reducible]
def _root_.large_engine.points.Terms.Insts.CoreMarkerCopy : core.marker.Copy points.Terms := {
  cloneInst := points.Terms.Insts.CoreCloneClone
}

/-- Trait implementation: [large_engine::points::{impl core::marker::StructuralPartialEq for large_engine::points::Terms}]
    Source: 'large-engine/src/points.rs' -/
@[reducible]
def _root_.large_engine.points.Terms.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq points.Terms := {
}

/-- [large_engine::points::{impl core::cmp::PartialEq<large_engine::points::Terms> for large_engine::points::Terms}::eq]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.Insts.CoreCmpPartialEqTerms.eq
  (self : points.Terms) (other : points.Terms) : Result Bool := do
  if self.n = other.n
  then
    if self.f = other.f
    then
      if self.slots = other.slots
      then
        if self.base = other.base
        then
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            self.numbers other.numbers
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [large_engine::points::{impl core::cmp::PartialEq<large_engine::points::Terms> for large_engine::points::Terms}]
    Source: 'large-engine/src/points.rs' -/
@[reducible]
impl_def points.Terms.Insts.CoreCmpPartialEqTerms : core.cmp.PartialEq
  points.Terms points.Terms := {
  eq := points.Terms.Insts.CoreCmpPartialEqTerms.eq
  ne := core.cmp.PartialEq.ne.trait_default
    points.Terms.Insts.CoreCmpPartialEqTerms
}

/-- [large_engine::points::{impl core::cmp::Eq for large_engine::points::Terms}::assert_fields_are_eq]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.Insts.CoreCmpEq.assert_fields_are_eq
  (self : points.Terms) : Result Unit := do
  ok ()

/-- Trait implementation: [large_engine::points::{impl core::cmp::Eq for large_engine::points::Terms}]
    Source: 'large-engine/src/points.rs' -/
@[reducible]
def _root_.large_engine.points.Terms.Insts.CoreCmpEq : core.cmp.Eq points.Terms := {
  partialEqInst := points.Terms.Insts.CoreCmpPartialEqTerms
  assert_fields_are_eq := points.Terms.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [large_engine::points::{large_engine::points::Terms}::new]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.Terms.new_loop.body
  (numbers : Array Std.U8 256#usize) (j : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 256#usize) × Std.Usize) (Array Std.U8
    256#usize))
  := do
  if j < 256#usize
  then
    let i ← lift (UScalar.cast .U8 j)
    let a ← Array.update numbers j i
    let j1 ← j + 1#usize
    ok (cont (a, j1))
  else ok (done numbers)

/-- [large_engine::points::{large_engine::points::Terms}::new]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.Terms.new_loop
  (numbers : Array Std.U8 256#usize) (j : Std.Usize) :
  Result (Array Std.U8 256#usize)
  := do
  loop
    (fun (numbers1, j1) => points.Terms.new_loop.body numbers1 j1)
    (numbers, j)

/-- [large_engine::points::{large_engine::points::Terms}::new]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.new
  (n : Std.Usize) (f : Std.Usize) (slots : Std.Usize) :
  Result points.Terms
  := do
  let numbers := Array.repeat 256#usize 0#u8
  let numbers1 ← points.Terms.new_loop numbers 0#usize
  ok { n, f, slots, base := slots, numbers := numbers1 }

/-- [large_engine::points::{large_engine::points::Terms}::degree]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.degree (self : points.Terms) : Result Std.Usize := do
  let i ← self.f + self.slots
  i - 1#usize

/-- [large_engine::points::{large_engine::points::Terms}::number]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.number
  (self : points.Terms) (rank : Std.Usize) : Result Std.Usize := do
  let i ← rank % 256#usize
  let i1 ← Array.index_usize self.numbers i
  ok (UScalar.cast .Usize i1)

/-- [large_engine::points::{large_engine::points::Terms}::valid]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.Terms.valid_loop.body
  (a : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (small : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done small)
  | some i =>
    let i1 ← i - 1#usize
    let i2 ← Array.index_usize a i1
    let i3 ← Array.index_usize a i
    ok (cont (iter1, small && (i2 < i3)))

/-- [large_engine::points::{large_engine::points::Terms}::valid]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.Terms.valid_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 256#usize)
  (small : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, small1) => points.Terms.valid_loop.body a iter1 small1)
    (iter, small)

/-- [large_engine::points::{large_engine::points::Terms}::valid]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.valid (self : points.Terms) : Result Bool := do
  let small : Bool ←
    if self.n <= 256#usize
    then if self.f <= 256#usize
         then ok (self.slots <= 256#usize)
         else ok false
    else ok false
  let i ← if small
          then ok self.n
          else ok 0#usize
  let small1 ←
    points.Terms.valid_loop { start := 1#usize, «end» := i } self.numbers small
  let sizes : Bool ←
    if small1
    then
      if self.f >= 1#usize
      then
        if self.slots >= 1#usize
        then
          if self.base >= 2#usize
          then ok (self.slots <= self.base)
          else ok false
        else ok false
      else ok false
    else ok false
  if sizes
  then
    let i1 ← points.Terms.degree self
    let i2 ← 2#usize * i1
    if self.n > i2
    then
      let i3 ← self.n - 1#usize
      let i4 ← points.Terms.number self i3
      let i5 ← self.base + i4
      if i5 < 256#usize
      then let i6 ← self.n + self.base
           ok (i6 <= 256#usize)
      else ok false
    else ok false
  else ok false

/-- [large_engine::points::{large_engine::points::Terms}::whole]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.whole (self : points.Terms) : Result Bool := do
  let t ← points.Terms.new self.n self.f self.slots
  points.Terms.Insts.CoreCmpPartialEqTerms.eq self t

/-- [large_engine::points::{large_engine::points::Terms}::among]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.Terms.among_loop.body
  (i : Std.Usize) (members : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 256#usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    256#usize) × Bool) ((Array Std.U8 256#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, good))
  | some i1 =>
    let i2 ← Slice.index_usize members i1
    let (iter2, b) ←
      if i2 < i
      then
        do
        let b1 : Bool ←
          if i1 = 0#usize
          then ok true
          else
            do
            let i3 ← i1 - 1#usize
            let i4 ← Slice.index_usize members i3
            let i5 ← Slice.index_usize members i1
            ok (i4 < i5)
        ok (iter1, b1)
      else ok (iter1, false)
    let i3 ← Slice.index_usize members i1
    let i4 ← lift (UScalar.cast .U8 i3)
    let a1 ← Array.update a i1 i4
    ok (cont (iter2, a1, good && b))

/-- [large_engine::points::{large_engine::points::Terms}::among]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.Terms.among_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (members : Slice Std.Usize) (a : Array Std.U8 256#usize) (good : Bool) :
  Result ((Array Std.U8 256#usize) × Bool)
  := do
  loop
    (fun (iter1, a1, good1) => points.Terms.among_loop.body i members iter1 a1
      good1)
    (iter, a, good)

/-- [large_engine::points::{large_engine::points::Terms}::among]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.among
  (self : points.Terms) (members : Slice Std.Usize) (slots : Std.Usize) :
  Result points.Terms
  := do
  let i := Slice.len members
  let b ← points.Terms.whole self
  let good : Bool ←
    if b
    then
      do
      let b1 ← points.Terms.valid self
      if b1
      then let i1 := Slice.len members
           ok (i1 <= self.n)
      else ok false
    else ok false
  let i1 ← if good
           then ok (Slice.len members)
           else ok 0#usize
  let (a, good1) ←
    points.Terms.among_loop { start := 0#usize, «end» := i1 } self.n members
      self.numbers good
  let i2 := Slice.len members
  let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 256#usize
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
      { start := i3 }
  let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
  let (i4, a1) ←
    if good1
    then let a2 := index_mut_back s1
         ok (self.f, a2)
    else let a2 := index_mut_back s1
         ok (0#usize, a2)
  if i = self.n
  then
    if slots = self.slots
    then
      if good1
      then ok self
      else ok { self with n := i, f := i4, slots, numbers := a1 }
    else ok { self with n := i, f := i4, slots, numbers := a1 }
  else ok { self with n := i, f := i4, slots, numbers := a1 }

/-- [large_engine::points::{large_engine::points::Terms}::ends]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.ends
  (self : points.Terms) (a : Std.Usize) (b : Std.Usize) :
  Result (Array Std.U8 2#usize)
  := do
  let i ← points.Terms.number self a
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← points.Terms.number self b
  let i3 ← lift (UScalar.cast .U8 i2)
  ok (Array.make 2#usize [ i1, i3 ])

/-- [large_engine::points::{large_engine::points::Terms}::most]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.most
  (n : Std.Usize) (f : Std.Usize) : Result points.Terms := do
  let i ← n + 1#usize
  let i1 ← 2#usize * f
  let i2 ← lift (core.num.Usize.saturating_sub i i1)
  let i3 ← i2 / 2#usize
  let i4 ← lift (core.num.Usize.saturating_sub 256#usize n)
  let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i3 i4
  points.Terms.new n f i5

/-- [large_engine::points::{large_engine::points::Terms}::values]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.values
  (self : points.Terms) (ring : base.Ring) : Result Std.Usize := do
  let i ← base.Ring.lanes ring
  self.slots * i

/-- [large_engine::points::{large_engine::points::Terms}::encode]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.encode
  (self : points.Terms) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (UScalar.cast .U8 self.n)
  let i1 ← lift (UScalar.cast .U8 self.f)
  let i2 ← lift (UScalar.cast .U8 self.slots)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i, i1, i2 ] : Array Std.U8
      3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let b ← points.Terms.whole self
  if b
  then ok ret
  else
    let i3 ← lift (UScalar.cast .U8 self.base)
    let ret1 ← alloc.vec.Vec.push ret i3
    let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize self.n 256#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.numbers
        { «end» := i4 }
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s

/-- [large_engine::points::digits]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.digits_loop.body
  (a : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← lift (UScalar.cast .U64 a)
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u64)
    let a1 ← Array.update out c i2
    ok (cont (iter1, a1))

/-- [large_engine::points::digits]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.digits_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => points.digits_loop.body a iter1 out1)
    (iter, out)

/-- [large_engine::points::digits]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.digits (a : Std.Usize) : Result (Array Std.U64 8#usize) := do
  let out := Array.repeat 8#usize 0#u64
  points.digits_loop { start := 0#usize, «end» := 8#usize } a out

/-- [large_engine::points::{large_engine::points::Terms}::slot]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.slot
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : points.Terms) (s : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let r ← baseBaseInst.RING
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Q
  if b
  then
    let i ← lift (UScalar.cast .U64 s)
    let i1 ← baseBaseInst.neg i
    points.constant i1
  else points.digits s

/-- [large_engine::points::{large_engine::points::Terms}::point]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.Terms.point
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (self : points.Terms) (j : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let r ← baseBaseInst.RING
  let b ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Q
  if b
  then
    let i ← points.Terms.number self j
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 + 1#u64
    points.constant i2
  else
    let i ← points.Terms.number self j
    let i1 ← self.base + i
    points.digits i1

/-- [large_engine::points::lagrange]: loop body 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.lagrange_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (nodes : Slice (Array Std.U64 8#usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (product : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some k =>
    if k != i
    then
      let a ← Slice.index_usize nodes i
      let a1 ← Slice.index_usize nodes k
      let a2 ← points.sub baseBaseInst a a1
      let product1 ← points.mul baseBaseInst product a2
      ok (cont (iter1, product1))
    else ok (cont (iter1, product))

/-- [large_engine::points::lagrange]: loop 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.lagrange_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize)) (i : Std.Usize)
  (product : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, product1) => points.lagrange_loop0_loop0.body baseBaseInst
      nodes i iter1 product1)
    (iter, product)

/-- [large_engine::points::lagrange]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.lagrange_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (nodes : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (below : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some i =>
    let product ← points.constant 1#u64
    let product1 ←
      points.lagrange_loop0_loop0 baseBaseInst { start := 0#usize, «end» := n }
        nodes i product
    let a ← points.inverse baseBaseInst product1
    let below1 ← alloc.vec.Vec.push below a
    ok (cont (iter1, below1))

/-- [large_engine::points::lagrange]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.lagrange_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (below : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, below1) => points.lagrange_loop0.body baseBaseInst nodes n
      iter1 below1)
    (iter, below)

/-- [large_engine::points::lagrange]: loop body 3:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.lagrange_loop1_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) (n : Std.Usize) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (after : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done after)
  | some k =>
    let i ← n - k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) after i
    let a1 ← Slice.index_usize «at» x
    let i1 ← n - 1#usize
    let i2 ← i1 - k
    let a2 ← Slice.index_usize nodes i2
    let a3 ← points.sub baseBaseInst a1 a2
    let a4 ← points.mul baseBaseInst a a3
    let i3 ← n - 1#usize
    let i4 ← i3 - k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 8#usize)) after i4
    let after1 := index_mut_back a4
    ok (cont (iter1, after1))

/-- [large_engine::points::lagrange]: loop 3:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.lagrange_loop1_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (after : alloc.vec.Vec (Array Std.U64 8#usize)) (x : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, after1) => points.lagrange_loop1_loop0.body baseBaseInst nodes
      «at» n x iter1 after1)
    (iter, after)

/-- [large_engine::points::lagrange]: loop body 4:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.lagrange_loop1_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize))
  (below : alloc.vec.Vec (Array Std.U64 8#usize))
  (after : alloc.vec.Vec (Array Std.U64 8#usize)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize))
  (before : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize)) × (Array Std.U64 8#usize)) (alloc.vec.Vec (Array Std.U64
    8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) below i
    let i1 ← i + 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) after i1
    let a2 ← points.mul baseBaseInst before a1
    let a3 ← points.mul baseBaseInst a a2
    let out1 ← alloc.vec.Vec.push out a3
    let a4 ← Slice.index_usize «at» x
    let a5 ← Slice.index_usize nodes i
    let a6 ← points.sub baseBaseInst a4 a5
    let before1 ← points.mul baseBaseInst before a6
    ok (cont (iter1, out1, before1))

/-- [large_engine::points::lagrange]: loop 4:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.lagrange_loop1_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize))
  (below : alloc.vec.Vec (Array Std.U64 8#usize))
  (out : alloc.vec.Vec (Array Std.U64 8#usize))
  (after : alloc.vec.Vec (Array Std.U64 8#usize)) (x : Std.Usize)
  (before : Array Std.U64 8#usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1, before1) => points.lagrange_loop1_loop1.body
      baseBaseInst nodes «at» below after x iter1 out1 before1)
    (iter, out, before)

/-- [large_engine::points::lagrange]: loop body 2:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.lagrange_loop1.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (below : alloc.vec.Vec (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U64 8#usize))
  (after : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize)) × (alloc.vec.Vec (Array Std.U64 8#usize))) (alloc.vec.Vec
    (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let after1 ←
      points.lagrange_loop1_loop0 baseBaseInst { start := 0#usize, «end» := n }
        nodes «at» n after x
    let before ← points.constant 1#u64
    let out1 ←
      points.lagrange_loop1_loop1 baseBaseInst { start := 0#usize, «end» := n }
        nodes «at» below out after1 x before
    ok (cont (iter1, out1, after1))

/-- [large_engine::points::lagrange]: loop 2:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.lagrange_loop1
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) (n : Std.Usize)
  (below : alloc.vec.Vec (Array Std.U64 8#usize))
  (out : alloc.vec.Vec (Array Std.U64 8#usize))
  (after : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, out1, after1) => points.lagrange_loop1.body baseBaseInst nodes
      «at» n below iter1 out1 after1)
    (iter, out, after)

/-- [large_engine::points::lagrange]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.lagrange
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (nodes : Slice (Array Std.U64 8#usize))
  («at» : Slice (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  let r ← baseBaseInst.RING
  let b ←
    core.cmp.PartialEq.ne.trait_default base.Ring.Insts.CoreCmpPartialEqRing r
      base.Ring.Huge
  massert b
  let n := Slice.len nodes
  let i := Slice.len nodes
  let below := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) i
  let below1 ←
    points.lagrange_loop0 baseBaseInst { start := 0#usize, «end» := n } nodes n
      below
  let i1 := Slice.len «at»
  let i2 ← n * i1
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) i2
  let a ← points.constant 1#u64
  let i3 ← n + 1#usize
  let after ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU64) a
      i3
  let i4 := Slice.len «at»
  points.lagrange_loop1 baseBaseInst { start := 0#usize, «end» := i4 } nodes
    «at» n below1 out after

/-- [large_engine::points::expand]: loop body 2:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.expand_loop0_loop0_loop0.body
  (cols : Std.Usize) (w : Std.Usize) (i : Std.Usize)
  (column : Array Std.U64 8#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × base.Matrix)
    base.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let i1 ← Array.index_usize column d
    let i2 ← i / cols
    let i3 ← i2 * w
    let i4 ← i3 + d
    let i5 ← i4 * cols
    let i6 ← i5 * w
    let i7 ← i % cols
    let i8 ← i7 * w
    let i9 ← i6 + i8
    let i10 ← i9 + c
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out.at i10
    let v := index_mut_back i1
    ok (cont (iter1, { out with «at» := v }))

/-- [large_engine::points::expand]: loop 2:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.expand_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cols : Std.Usize) (w : Std.Usize)
  (out : base.Matrix) (i : Std.Usize) (column : Array Std.U64 8#usize)
  (c : Std.Usize) :
  Result base.Matrix
  := do
  loop
    (fun (iter1, out1) => points.expand_loop0_loop0_loop0.body cols w i column
      c iter1 out1)
    (iter, out)

/-- [large_engine::points::expand]: loop body 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.expand_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (cols : Std.Usize) (w : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Matrix)
  (column : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × base.Matrix × (Array
    Std.U64 8#usize)) base.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      points.expand_loop0_loop0_loop0 { start := 0#usize, «end» := w } cols w
        out i column c
    let column1 ← points.double baseBaseInst column
    ok (cont (iter1, out1, column1))

/-- [large_engine::points::expand]: loop 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.expand_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (cols : Std.Usize) (w : Std.Usize)
  (out : base.Matrix) (i : Std.Usize) (column : Array Std.U64 8#usize) :
  Result base.Matrix
  := do
  loop
    (fun (iter1, out1, column1) => points.expand_loop0_loop0.body baseBaseInst
      cols w i iter1 out1 column1)
    (iter, out, column)

/-- [large_engine::points::expand]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.expand_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (elements : Slice (Array Std.U64 8#usize)) (cols : Std.Usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Matrix) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × base.Matrix)
    base.Matrix)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let column ← Slice.index_usize elements i
    let out1 ←
      points.expand_loop0_loop0 baseBaseInst { start := 0#usize, «end» := w }
        cols w out i column
    ok (cont (iter1, out1))

/-- [large_engine::points::expand]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.expand_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (elements : Slice (Array Std.U64 8#usize)) (cols : Std.Usize) (w : Std.Usize)
  (out : base.Matrix) :
  Result base.Matrix
  := do
  loop
    (fun (iter1, out1) => points.expand_loop0.body baseBaseInst elements cols w
      iter1 out1)
    (iter, out)

/-- [large_engine::points::expand]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.expand
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (elements : Slice (Array Std.U64 8#usize)) (cols : Std.Usize) :
  Result base.Matrix
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let i := Slice.len elements
  let i1 ← i / cols
  let i2 ← i1 * w
  let i3 ← cols * w
  let out ← base.Matrix.new i2 i3
  let i4 := Slice.len elements
  points.expand_loop0 baseBaseInst { start := 0#usize, «end» := i4 } elements
    cols w out

/-- [large_engine::points::lane_in]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.lane_in_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ← Array.index_usize points.IN b
    let i ← Array.index_usize a c
    let i1 ← baseBaseInst.of i
    let a1 ← Array.update out c i1
    ok (cont (iter1, a1))

/-- [large_engine::points::lane_in]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.lane_in_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => points.lane_in_loop.body baseBaseInst b iter1 out1)
    (iter, out)

/-- [large_engine::points::lane_in]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.lane_in
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (b : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out ← points.constant 1#u64
  let r ← baseBaseInst.RING
  let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Q
  let i ← if b1
          then ok 0#usize
          else ok 8#usize
  points.lane_in_loop baseBaseInst { start := 0#usize, «end» := i } b out

/-- [large_engine::points::lane_out]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.lane_out_loop.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ← Array.index_usize points.OUT b
    let i ← Array.index_usize a c
    let i1 ← baseBaseInst.of i
    let a1 ← Array.update out c i1
    ok (cont (iter1, a1))

/-- [large_engine::points::lane_out]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.lane_out_loop
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => points.lane_out_loop.body baseBaseInst b iter1 out1)
    (iter, out)

/-- [large_engine::points::lane_out]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.lane_out
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (b : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  let out ← points.constant 1#u64
  let r ← baseBaseInst.RING
  let b1 ← base.Ring.Insts.CoreCmpPartialEqRing.eq r base.Ring.Q
  let i ← if b1
          then ok 0#usize
          else ok 8#usize
  points.lane_out_loop baseBaseInst { start := 0#usize, «end» := i } b out

/-- [large_engine::points::lower]: loop body 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.lower_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (power : Array Std.U64 8#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i2 ← Array.index_usize power c
    if i2 != 0#u64
    then
      let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst out c
      let s1 ←
        base.Planes.plane baseBaseInst { planes := i, count := i1, data := v }
          k
      let i3 ← Array.index_usize power c
      let s2 ← baseBaseInst.add_scaled s s1 i3
      let out1 := plane_mut_back s2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [large_engine::points::lower]: loop 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.lower_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (power : Array Std.U64 8#usize)
  (out : base.Planes B Clause0_Word) (k : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, out1) => points.lower_loop0_loop0.body baseBaseInst i i1 v
      power k iter1 out1)
    (iter, out)

/-- [large_engine::points::lower]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.lower_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (power : Array Std.U64 8#usize) (out : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (base.Planes B Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let out1 ←
      points.lower_loop0_loop0 baseBaseInst { start := 0#usize, «end» := w } i
        i1 v power out k
    let power1 ← points.double baseBaseInst power
    ok (cont (iter1, power1, out1))

/-- [large_engine::points::lower]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.lower_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (w : Std.Usize)
  (power : Array Std.U64 8#usize) (out : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, power1, out1) => points.lower_loop0.body baseBaseInst i i1 v w
      iter1 power1 out1)
    (iter, power, out)

/-- [large_engine::points::lower]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.lower
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (long : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let power ← points.constant 1#u64
  let out ← base.Planes.new baseBaseInst w long.count
  let i ← 2#usize * w
  let i1 ← i - 1#usize
  points.lower_loop0 baseBaseInst { start := 0#usize, «end» := i1 } long.planes
    long.count long.data w power out

/-- [large_engine::points::add_product]: loop body 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.add_product_loop0_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (y : base.Planes B Clause0_Word) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (long : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some d =>
    let i2 ← c + d
    let (s, plane_mut_back) ← base.Planes.plane_mut baseBaseInst long i2
    let s1 ←
      base.Planes.plane baseBaseInst { planes := i, count := i1, data := v } c
    let s2 ← base.Planes.plane baseBaseInst y d
    let s3 ← baseBaseInst.add_product s s1 s2
    let long1 := plane_mut_back s3
    ok (cont (iter1, long1))

/-- [large_engine::points::add_product]: loop 1:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.add_product_loop0_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (y : base.Planes B Clause0_Word)
  (long : base.Planes B Clause0_Word) (c : Std.Usize) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, long1) => points.add_product_loop0_loop0.body baseBaseInst i
      i1 v y c iter1 long1)
    (iter, long)

/-- [large_engine::points::add_product]: loop body 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop_body]
def _root_.large_engine.points.add_product_loop0.body
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec Clause0_Word)
  (y : base.Planes B Clause0_Word) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (long : base.Planes B Clause0_Word) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (base.Planes B
    Clause0_Word)) (base.Planes B Clause0_Word))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some c =>
    let long1 ←
      points.add_product_loop0_loop0 baseBaseInst
        { start := 0#usize, «end» := w } i i1 v y long c
    ok (cont (iter1, long1))

/-- [large_engine::points::add_product]: loop 0:
    Source: 'large-engine/src/points.rs' -/
@[rust_loop]
def _root_.large_engine.points.add_product_loop0
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Clause0_Word) (y : base.Planes B Clause0_Word)
  (w : Std.Usize) (long : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  loop
    (fun (iter1, long1) => points.add_product_loop0.body baseBaseInst i i1 v y
      w iter1 long1)
    (iter, long)

/-- [large_engine::points::add_product]:
    Source: 'large-engine/src/points.rs' -/
def _root_.large_engine.points.add_product
  {B : Type} {Clause0_Word : Type} (baseBaseInst : base.Base B Clause0_Word)
  (out : base.Planes B Clause0_Word) (x : base.Planes B Clause0_Word)
  (y : base.Planes B Clause0_Word) :
  Result (base.Planes B Clause0_Word)
  := do
  let r ← baseBaseInst.RING
  let w ← base.Ring.planes r
  let i ← 2#usize * w
  let i1 ← i - 1#usize
  let long ← base.Planes.new baseBaseInst i1 x.count
  let long1 ←
    points.add_product_loop0 baseBaseInst { start := 0#usize, «end» := w }
      x.planes x.count x.data y w long
  let p ← points.lower baseBaseInst long1
  base.Planes.add_scaled baseBaseInst out p 1#u64

end large_engine
