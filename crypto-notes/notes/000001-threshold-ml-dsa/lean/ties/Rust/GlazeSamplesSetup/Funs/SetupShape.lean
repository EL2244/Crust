-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesSetup.Types
import Rust.Std.Extra.IsqrtWords
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::setup::shape::SQUARED]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.SQUARED : Std.Usize := 4#usize

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::source]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.source
  (self : setup.shape.Shape) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← setup.shape.SQUARED * moulin_mpc.layout.SLOTS
  i1 + i

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::masks]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.masks (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.keyed self.form
  i + params.TIE_LANES

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::grows]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.grows
  (self : setup.shape.Shape) (a : Std.Usize) (b : Std.Usize) :
  Result Bool
  := do
  glaze_lasting.setup.transfers.grows a b

/-- [glaze_lasting_samples::setup::shape::PER_PAIR]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.shape.PER_PAIR : Result Std.Usize := params.BASE / 4#usize

/-- [glaze_lasting_samples::setup::shape::WIDE]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.WIDE : Std.Usize := 5#usize

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::handed_for]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.handed_for
  (self : setup.shape.Shape) (h : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let b ← setup.shape.Shape.grows self h j
  if b
  then let i ← setup.shape.PER_PAIR
       setup.shape.WIDE * i
  else let i ← 1#usize + setup.shape.WIDE
       i * params.BASE

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::handed]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.shape.Shape.handed_loop.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    if j != h
    then
      let i2 ←
        setup.shape.Shape.handed_for
          { form := f, threshold := i, parties := i1 } h j
      let count1 ← count + i2
      ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::handed]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.shape.Shape.handed_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (h : Std.Usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => setup.shape.Shape.handed_loop.body f i i1 h iter1
      count1)
    (iter, count)

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::handed]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.setup.shape.Shape.handed
  (self : setup.shape.Shape) (h : Std.Usize) : Result Std.Usize := do
  setup.shape.Shape.handed_loop { start := 0#usize, «end» := self.parties }
    self.form self.threshold self.parties h 0#usize

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::triangle]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.triangle
  (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.dealt self.form
  let i1 ← params.Form.keyed self.form
  i - i1

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::first_group]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.first_group
  (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.keyed self.form
  let i1 ← 2#usize * i
  let i2 ← setup.shape.Shape.triangle self
  let i3 ← i1 + i2
  let i4 ← core.num.Usize.div_ceil i3 moulin_mpc.layout.SLOTS
  setup.shape.SQUARED + i4

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::grouped]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.grouped
  (self : setup.shape.Shape) (j : Std.Usize) (h : Std.Usize) (s : Std.Usize)
  (c : Std.Usize) :
  Result Std.Usize
  := do
  let (low, high) ← if j < h
                    then ok (j, h)
                    else ok (h, j)
  let i ← 2#usize * self.parties
  let i1 ← i - low
  let i2 ← i1 - 1#usize
  let i3 ← low * i2
  let i4 ← i3 / 2#usize
  let i5 ← i4 + high
  let i6 ← i5 - low
  let i7 ← i6 - 1#usize
  let i8 ← setup.shape.PER_PAIR
  let i9 ← i7 * i8
  let «at» ← i9 + s
  let i10 ← setup.shape.Shape.first_group self
  let i11 ← «at» / moulin_mpc.layout.SLOTS
  let i12 ← 9#usize * i11
  let i13 ← i10 + i12
  let i14 ← i13 + c
  let i15 ← moulin_mpc.layout.SLOTS * i14
  let i16 ← «at» % moulin_mpc.layout.SLOTS
  i15 + i16

/-- [glaze_lasting_samples::setup::shape::LIFT]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.LIFT : Std.Usize := 10#usize

/-- [glaze_lasting_samples::setup::shape::DEAL]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.DEAL : Std.Usize := 11#usize

/-- [glaze_lasting_samples::setup::shape::LISTS]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.LISTS : Std.Usize := 12#usize

/-- [glaze_lasting_samples::setup::shape::PROVES]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.shape.PROVES : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 15#usize, 18#usize ]

/-- [glaze_lasting_samples::setup::shape::TOSS]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.TOSS : Std.Usize := 19#usize

/-- [glaze_lasting_samples::setup::shape::CLAIMS]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.CLAIMS : Std.Usize := 20#usize

/-- [glaze_lasting_samples::setup::shape::TOSS_B]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.TOSS_B : Std.Usize := 21#usize

/-- [glaze_lasting_samples::setup::shape::TIED]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.TIED : Std.Usize := 22#usize

/-- [glaze_lasting_samples::setup::shape::LAST]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.shape.LAST : Std.Usize := 23#usize

/-- [glaze_lasting_samples::setup::shape::SEVEN_WIDTHS]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.shape.SEVEN_WIDTHS : Std.I128 := 13254327155855343#i128

/-- [glaze_lasting_samples::setup::shape::TAGGED]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.shape.TAGGED : Result Std.Usize := 64#usize + glaze_lasting.pairs.TAG

/-- [glaze_lasting_samples::setup::shape::OPENED]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.shape.OPENED : Result Std.Usize := do
  let i ← params.OWN_LANES * wide.BYTES
  let i1 ← glaze_lasting.zq.bytes params.TOSSED
  i + i1

/-- [glaze_lasting_samples::setup::shape::{impl core::clone::Clone for glaze_lasting_samples::setup::shape::Shape}::clone]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.Insts.CoreCloneClone.clone
  (self : setup.shape.Shape) : Result setup.shape.Shape := do
  let f ← params.Form.Insts.CoreCloneClone.clone self.form
  let i ← lift (core.clone.impls.CloneUsize.clone self.threshold)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.parties)
  ok { form := f, threshold := i, parties := i1 }

/-- Trait implementation: [glaze_lasting_samples::setup::shape::{impl core::clone::Clone for glaze_lasting_samples::setup::shape::Shape}]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.setup.shape.Shape.Insts.CoreCloneClone : core.clone.Clone setup.shape.Shape
  := {
  clone := setup.shape.Shape.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::layout]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.shape.Shape.layout_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some c =>
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ c, c ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs1))

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::layout]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.shape.Shape.layout_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => setup.shape.Shape.layout_loop0.body iter1 pairs1)
    (iter, pairs)

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::layout]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.shape.Shape.layout_loop1.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some x =>
    let i ← x / 20#usize
    let i1 ← 9#usize * i
    let «at» ← first + i1
    let i2 ← x % 20#usize
    let i3 ← i2 / setup.shape.WIDE
    let i4 ← «at» + i3
    let i5 ← «at» + 4#usize
    let i6 ← x % setup.shape.WIDE
    let i7 ← i5 + i6
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ i4, i7 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs1))

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::layout]: loop 1:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.shape.Shape.layout_loop1
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs1) => setup.shape.Shape.layout_loop1.body first iter1
      pairs1)
    (iter, pairs)

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::layout]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.layout
  (self : setup.shape.Shape) : Result moulin_mpc.layout.Layout := do
  let first ← setup.shape.Shape.first_group self
  let s ← lift (Array.to_slice (Array.make 1#usize [ 1#usize ]))
  let s1 ← moulin_mpc.mac.Stacks.new s
  let pairs ← moulin_mpc.mac.Stacks.pairs s1
  let i ← self.parties - 1#usize
  let i1 ← self.parties * i
  let i2 ← i1 / 2#usize
  let i3 ← setup.shape.PER_PAIR
  let i4 ← i2 * i3
  let groups ← core.num.Usize.div_ceil i4 moulin_mpc.layout.SLOTS
  let pairs1 ←
    setup.shape.Shape.layout_loop0
      { start := setup.shape.SQUARED, «end» := first } pairs
  let i5 ← 20#usize * groups
  let pairs2 ←
    setup.shape.Shape.layout_loop1 { start := 0#usize, «end» := i5 } first
      pairs1
  let i6 ← 9#usize * groups
  let i7 ← first + i6
  let s2 := alloc.vec.Vec.deref pairs2
  let i8 ← params.Form.keyed self.form
  let i9 ← 2#usize * i8
  let s3 ←
    lift (Array.to_slice
      (Array.make 1#usize [
        (3#usize, ({ start := 0#usize, «end» := i9 } : core.ops.range.Range
        Std.Usize))
        ]))
  let i10 ← setup.shape.Shape.triangle self
  let i11 ← i10 / 16000#usize
  moulin_mpc.layout.Layout.new i7 s2 s3 3#usize i11

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::near]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.near
  (self : setup.shape.Shape) (d : Std.Usize) (j : Std.Usize) :
  Result Bool
  := do
  let i ← j + self.parties
  let i1 ← d % self.parties
  let i2 ← i - i1
  let i3 ← i2 % self.parties
  ok (i3 < self.threshold)

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::dealt_by]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.shape.Shape.dealt_by_loop.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (d : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let b ←
      setup.shape.Shape.near { form := f, threshold := i, parties := i1 } x d
    if b
    then
      let i2 ← lift (UScalar.cast .U32 x)
      let out1 ← alloc.vec.Vec.push out i2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::dealt_by]: loop 0:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.shape.Shape.dealt_by_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (d : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => setup.shape.Shape.dealt_by_loop.body f i i1 d iter1
      out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::dealt_by]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.dealt_by
  (self : setup.shape.Shape) (d : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← params.Form.dealt self.form
  let i1 ← i / self.parties
  let i2 ← i1 * self.threshold
  let i3 ← i2 + self.threshold
  let out := alloc.vec.Vec.with_capacity Std.U32 i3
  let i4 ← params.Form.dealt self.form
  setup.shape.Shape.dealt_by_loop { start := 0#usize, «end» := i4 } self.form
    self.threshold self.parties d out

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::sums]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.sums (self : setup.shape.Shape) : Result Std.Usize := do
  if self.parties > self.threshold
  then params.Form.dealt self.form
  else ok 0#usize

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::transfers]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.transfers
  (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.digit self.form
  params.COLUMNS * i

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::places]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.places
  (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.keyed self.form
  let i1 ← i + params.TIE_LANES
  let i2 ← i1 + 1#usize
  i2 + params.TOSSED

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::trees]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.trees
  (self : setup.shape.Shape) : Result (Array Std.Usize 2#usize) := do
  let depths ← params.Form.impl.depths self.form
  let i ← Array.index_usize depths 0#usize
  let i1 ← glaze_lasting.trees.message_bytes i
  let i2 ← params.COLUMNS * i1
  let i3 ← Array.index_usize depths 1#usize
  let i4 ← glaze_lasting.trees.message_bytes i3
  let i5 ← params.COLUMNS * i4
  ok (Array.make 2#usize [ i2, i5 ])

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::differences]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.differences
  (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.long self.form
  let i1 ← lift (UScalar.cast .Usize params.DIFFERENCE_BITS)
  let i2 ← i * i1
  i2 / 8#usize

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::keys]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.keys (self : setup.shape.Shape) : Result Std.Usize := do
  let a ← setup.shape.Shape.trees self
  let i ← Array.index_usize a 0#usize
  let a1 ← setup.shape.Shape.trees self
  let i1 ← Array.index_usize a1 1#usize
  let i2 ← i + i1
  let i3 ← 2#usize * params.COLUMNS
  let i4 ← setup.shape.Shape.differences self
  let i5 ← params.OWN_LANES * wide.BYTES
  let i6 ← i4 + i5
  let i7 ← i3 * i6
  i2 + i7

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::proves]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.proves
  (self : setup.shape.Shape) (round : Std.Usize) (a : Std.Usize)
  (b : Std.Usize) :
  Result Bool
  := do
  let b1 ← setup.shape.Shape.grows self a b
  let i ← lift (UScalar.cast_fromBool .Usize b1)
  let i1 ← Array.index_usize setup.shape.PROVES i
  ok (round = i1)

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::turn]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.turn
  (self : setup.shape.Shape) (round : Std.Usize) (grower : Bool) :
  Result Std.Usize
  := do
  if setup.shape.DEAL <= round
  then
    let i ← Array.index_usize setup.shape.PROVES 1#usize
    if round < i
    then
      let i1 ← round - setup.shape.DEAL
      let i2 ← setup.shape.Shape.transfers self
      glaze_lasting.setup.transfers.bytes i1 grower i2
    else ok 0#usize
  else ok 0#usize

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::linked]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.linked
  (self : setup.shape.Shape) (round : Std.Usize) (a : Std.Usize)
  (b : Std.Usize) :
  Result Std.Usize
  := do
  let b1 ← setup.shape.Shape.grows self a b
  let i ← setup.shape.Shape.turn self round b1
  let b2 ← setup.shape.Shape.proves self round a b
  let i1 ← if b2
           then setup.shape.Shape.keys self
           else ok 0#usize
  let inner1 ← i + i1
  if inner1 > 0#usize
  then inner1 + glaze_lasting.pairs.TAG
  else ok 0#usize

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::span]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.span
  (self : setup.shape.Shape) (round : Std.Usize) (a : Std.Usize)
  (b : Std.Usize) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  let size ← setup.shape.Shape.linked self round a b
  let b1 ← setup.shape.Shape.proves self round a b
  if b1
  then
    let i := Slice.len bytes
    let i1 ← «at» + 2#usize
    if i < i1
    then ok none
    else
      let «from» ← «at» + 2#usize
      let i2 ← Slice.index_usize bytes «at»
      let i3 ← «at» + 1#usize
      let i4 ← Slice.index_usize bytes i3
      let i5 ←
        lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i2, i4 ]))
      let i6 ← lift (UScalar.cast .Usize i5)
      let size1 ← size + i6
      let i7 ← «from» + size1
      let i8 := Slice.len bytes
      if i7 <= i8
      then let i9 ← «from» + size1
           ok (some («from», i9))
      else ok none
  else
    let i ← «at» + size
    let i1 := Slice.len bytes
    if i <= i1
    then let i2 ← «at» + size
         ok (some («at», i2))
    else ok none

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::common]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.common
  (self : setup.shape.Shape) (round : Std.Usize) : Result Bool := do
  if round < setup.shape.DEAL
  then ok true
  else
    if round = setup.shape.LISTS
    then ok true
    else ok (setup.shape.TOSS <= round)

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::bound]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.bound (self : setup.shape.Shape) : Result Std.I128 := do
  let n ← lift (UScalar.hcast .I128 self.parties)
  let i ← lift (UScalar.cast .U64 self.parties)
  let i1 ← i <<< 32#i32
  let i2 ← core.num.U64.isqrt i1
  let i3 ← lift (UScalar.hcast .I128 i2)
  let root ← i3 + 1#i128
  let i4 ← params.Form.keyed self.form
  let i5 ← lift (UScalar.cast .U64 i4)
  let i6 ← i5 - 1#u64
  let i7 ← core.num.U64.isqrt i6
  let i8 ← lift (UScalar.hcast .I128 i7)
  let length ← i8 + 1#i128
  let i9 ← setup.shape.SEVEN_WIDTHS * root
  let i10 ← i9 >>> 16#i32
  let i11 ← moulin_core.field.P
  let i12 ← lift (UScalar.hcast .I128 i11)
  let i13 ← i12 + 1#i128
  let i14 ← n * i13
  let i15 ← i14 / 2#i128
  let i16 ← i10 + i15
  let i17 ← 14#i128 * length
  let i18 ← params.TIE_BITS - 1#u32
  let i19 ← i17 <<< i18
  i16 + i19

/-- [glaze_lasting_samples::setup::shape::listed]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.listed (bytes : Std.Usize) : Result moulin_mpc.wire.Field := do
  let v ← moulin_core.pack.Vector.bytes bytes
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Listed s

/-- [glaze_lasting_samples::setup::shape::{glaze_lasting_samples::setup::shape::Shape}::fields]:
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
def _root_.glaze_lasting_samples.setup.shape.Shape.fields
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.shape.Shape) (round : Std.Usize)
  (layout : moulin_mpc.layout.Layout) :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  let i ← setup.shape.TAGGED
  let v ← moulin_core.pack.Vector.bytes i
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let hashes ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Handed s
  match round.val with
  | 0 => moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
  | 1 =>
    let f ← moulin_mpc.rounds.commitments 3#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.Upload layout self.parties (alloc.vec.Vec.new
      moulin_mpc.wire.Field)
  | 2 =>
    let f ← moulin_mpc.rounds.toss 1#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.JointKey layout self.parties (alloc.vec.Vec.new
      moulin_mpc.wire.Field)
  | 3 =>
    moulin_mpcengineEngineInst.fields moulin_mpc.engine.Step.Multiply layout
      self.parties
  | 4 =>
    let i1 ← params.Form.dealt self.form
    let i2 ← setup.shape.Shape.masks self
    let i3 ← i2 - 1#usize
    let i4 ← 3#usize * i3
    let i5 ← i1 + i4
    let f ← moulin_mpc.wire.Field.values i5
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 10 =>
    let i1 ← params.Form.dealt self.form
    let f ← moulin_mpc.wire.Field.values i1
    let f1 ← moulin_mpc.rounds.commitments 2#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ f, f1 ] : Array
        moulin_mpc.wire.Field 2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 12 =>
    let i1 ← setup.shape.Shape.places self
    let i2 ←
      samples.bytes glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus
        i1
    let f ← setup.shape.listed i2
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | _ =>
    if 5#usize <= round
    then
      if round < 10#usize
      then
        let i1 ← round - 5#usize
        moulin_mpc.rounds.final_check moulin_mpcengineEngineInst i1 layout
          self.parties
      else
        if 11#usize <= round
        then
          if round < 19#usize
          then ok (alloc.vec.Vec.new moulin_mpc.wire.Field)
          else
            match round.val with
            | 19 =>
              let f ← moulin_mpc.rounds.toss 4#u8
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                  moulin_mpc.wire.Field 1#usize))
              ok (alloc.slice.Slice.into_vec y)
            | 20 =>
              let i1 ← setup.shape.OPENED
              let f ← setup.shape.listed i1
              let i2 ← 3#usize * params.TIE_LANES
              let v1 ← moulin_core.pack.Vector.integers i2 44#u32
              let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
              let f1 ←
                moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s1
              let y ←
                lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ]
                  : Array moulin_mpc.wire.Field 3#usize))
              ok (alloc.slice.Slice.into_vec y)
            | 21 =>
              let f ← moulin_mpc.rounds.toss 5#u8
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                  moulin_mpc.wire.Field 1#usize))
              ok (alloc.slice.Slice.into_vec y)
            | 22 =>
              let f ←
                moulin_mpc.rounds.check_commit moulin_mpc.labels.Echo.KeyCommit
              let i1 ← glaze_lasting.zq.bytes 1#usize
              let f1 ← setup.shape.listed i1
              let y ←
                lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ]
                  : Array moulin_mpc.wire.Field 3#usize))
              ok (alloc.slice.Slice.into_vec y)
            | _ =>
              let f ←
                moulin_mpc.rounds.check_open moulin_mpc.labels.Echo.KeyOpen
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                  moulin_mpc.wire.Field 1#usize))
              ok (alloc.slice.Slice.into_vec y)
        else
          match round.val with
          | 19 =>
            let f ← moulin_mpc.rounds.toss 4#u8
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                moulin_mpc.wire.Field 1#usize))
            ok (alloc.slice.Slice.into_vec y)
          | 20 =>
            let i1 ← setup.shape.OPENED
            let f ← setup.shape.listed i1
            let i2 ← 3#usize * params.TIE_LANES
            let v1 ← moulin_core.pack.Vector.integers i2 44#u32
            let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
            let f1 ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s1
            let y ←
              lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ] :
                Array moulin_mpc.wire.Field 3#usize))
            ok (alloc.slice.Slice.into_vec y)
          | 21 =>
            let f ← moulin_mpc.rounds.toss 5#u8
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                moulin_mpc.wire.Field 1#usize))
            ok (alloc.slice.Slice.into_vec y)
          | 22 =>
            let f ←
              moulin_mpc.rounds.check_commit moulin_mpc.labels.Echo.KeyCommit
            let i1 ← glaze_lasting.zq.bytes 1#usize
            let f1 ← setup.shape.listed i1
            let y ←
              lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ] :
                Array moulin_mpc.wire.Field 3#usize))
            ok (alloc.slice.Slice.into_vec y)
          | _ =>
            let f ← moulin_mpc.rounds.check_open moulin_mpc.labels.Echo.KeyOpen
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                moulin_mpc.wire.Field 1#usize))
            ok (alloc.slice.Slice.into_vec y)
    else
      if 11#usize <= round
      then
        if round < 19#usize
        then ok (alloc.vec.Vec.new moulin_mpc.wire.Field)
        else
          match round.val with
          | 19 =>
            let f ← moulin_mpc.rounds.toss 4#u8
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                moulin_mpc.wire.Field 1#usize))
            ok (alloc.slice.Slice.into_vec y)
          | 20 =>
            let i1 ← setup.shape.OPENED
            let f ← setup.shape.listed i1
            let i2 ← 3#usize * params.TIE_LANES
            let v1 ← moulin_core.pack.Vector.integers i2 44#u32
            let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
            let f1 ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s1
            let y ←
              lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ] :
                Array moulin_mpc.wire.Field 3#usize))
            ok (alloc.slice.Slice.into_vec y)
          | 21 =>
            let f ← moulin_mpc.rounds.toss 5#u8
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                moulin_mpc.wire.Field 1#usize))
            ok (alloc.slice.Slice.into_vec y)
          | 22 =>
            let f ←
              moulin_mpc.rounds.check_commit moulin_mpc.labels.Echo.KeyCommit
            let i1 ← glaze_lasting.zq.bytes 1#usize
            let f1 ← setup.shape.listed i1
            let y ←
              lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ] :
                Array moulin_mpc.wire.Field 3#usize))
            ok (alloc.slice.Slice.into_vec y)
          | _ =>
            let f ← moulin_mpc.rounds.check_open moulin_mpc.labels.Echo.KeyOpen
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                moulin_mpc.wire.Field 1#usize))
            ok (alloc.slice.Slice.into_vec y)
      else
        match round.val with
        | 19 =>
          let f ← moulin_mpc.rounds.toss 4#u8
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
              moulin_mpc.wire.Field 1#usize))
          ok (alloc.slice.Slice.into_vec y)
        | 20 =>
          let i1 ← setup.shape.OPENED
          let f ← setup.shape.listed i1
          let i2 ← 3#usize * params.TIE_LANES
          let v1 ← moulin_core.pack.Vector.integers i2 44#u32
          let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
          let f1 ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s1
          let y ←
            lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ] :
              Array moulin_mpc.wire.Field 3#usize))
          ok (alloc.slice.Slice.into_vec y)
        | 21 =>
          let f ← moulin_mpc.rounds.toss 5#u8
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
              moulin_mpc.wire.Field 1#usize))
          ok (alloc.slice.Slice.into_vec y)
        | 22 =>
          let f ←
            moulin_mpc.rounds.check_commit moulin_mpc.labels.Echo.KeyCommit
          let i1 ← glaze_lasting.zq.bytes 1#usize
          let f1 ← setup.shape.listed i1
          let y ←
            lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ] :
              Array moulin_mpc.wire.Field 3#usize))
          ok (alloc.slice.Slice.into_vec y)
        | _ =>
          let f ← moulin_mpc.rounds.check_open moulin_mpc.labels.Echo.KeyOpen
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
              moulin_mpc.wire.Field 1#usize))
          ok (alloc.slice.Slice.into_vec y)

end glaze_lasting_samples
