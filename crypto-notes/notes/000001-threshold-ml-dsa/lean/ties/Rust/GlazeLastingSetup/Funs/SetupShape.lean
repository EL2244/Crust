-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingSetup.Types
import Rust.Std.Extra.IsqrtWords
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::setup::shape::SEVEN_WIDTHS]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.shape.SEVEN_WIDTHS : Std.I128 := 13254327155855343#i128

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::triangle]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.triangle
  (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.dealt self.form
  let i1 ← params.Form.keyed self.form
  i - i1

/-- [glaze_lasting::setup::shape::SQUARED]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.shape.SQUARED : Std.Usize := 4#usize

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::first_group]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.first_group
  (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.keyed self.form
  let i1 ← 2#usize * i
  let i2 ← setup.shape.Shape.triangle self
  let i3 ← i1 + i2
  let i4 ← core.num.Usize.div_ceil i3 moulin_mpc.layout.SLOTS
  setup.shape.SQUARED + i4

/-- [glaze_lasting::setup::shape::PER_PAIR]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.shape.PER_PAIR : Result Std.Usize := params.BASE / 4#usize

/-- [glaze_lasting::setup::shape::WIDE]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.shape.WIDE : Std.Usize := 5#usize

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::layout]: loop body 0:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.shape.Shape.layout_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs1)
  | some c =>
    let pairs2 ←
      alloc.vec.Vec.push pairs1 (Array.make 2#usize [ c, c ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs2))

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::layout]: loop 0:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.shape.Shape.layout_loop0
  (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs2) => setup.shape.Shape.layout_loop0.body iter1 pairs2)
    (iter, pairs1)

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::layout]: loop body 1:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.shape.Shape.layout_loop1.body
  (first : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs1 : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs1)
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
    let pairs2 ←
      alloc.vec.Vec.push pairs1 (Array.make 2#usize [ i4, i7 ] : Array
        Std.Usize 2#usize)
    ok (cont (iter1, pairs2))

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::layout]: loop 1:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.shape.Shape.layout_loop1
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (pairs1 : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, pairs2) => setup.shape.Shape.layout_loop1.body first iter1
      pairs2)
    (iter, pairs1)

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::layout]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.layout
  (self : setup.shape.Shape) : Result moulin_mpc.layout.Layout := do
  let first ← setup.shape.Shape.first_group self
  let s ← lift (Array.to_slice (Array.make 1#usize [ 1#usize ]))
  let s1 ← moulin_mpc.mac.Stacks.new s
  let pairs1 ← moulin_mpc.mac.Stacks.pairs s1
  let i ← self.parties - 1#usize
  let i1 ← self.parties * i
  let i2 ← i1 / 2#usize
  let i3 ← setup.shape.PER_PAIR
  let i4 ← i2 * i3
  let groups ← core.num.Usize.div_ceil i4 moulin_mpc.layout.SLOTS
  let pairs2 ←
    setup.shape.Shape.layout_loop0
      { start := setup.shape.SQUARED, «end» := first } pairs1
  let i5 ← 20#usize * groups
  let pairs3 ←
    setup.shape.Shape.layout_loop1 { start := 0#usize, «end» := i5 } first
      pairs2
  let i6 ← 9#usize * groups
  let i7 ← first + i6
  let s2 := alloc.vec.Vec.deref pairs3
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

/-- [glaze_lasting::setup::shape::{impl core::clone::Clone for glaze_lasting::setup::shape::Shape}::clone]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.Insts.CoreCloneClone.clone
  (self : setup.shape.Shape) : Result setup.shape.Shape := do
  let f ← params.Form.Insts.CoreCloneClone.clone self.form
  let i ← lift (core.clone.impls.CloneUsize.clone self.threshold)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.parties)
  ok { form := f, threshold := i, parties := i1 }

/-- [glaze_lasting::setup::shape::listed]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.listed
  (residues : Std.Usize) : Result moulin_mpc.wire.Field := do
  let i ← zq.bytes residues
  let v ← moulin_core.pack.Vector.bytes i
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Listed s

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::masks]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.masks (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.keyed self.form
  i + params.TIE_LANES

/-- [glaze_lasting::setup::shape::HASHED]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.shape.HASHED : Result Std.Usize := 64#usize + pairs.TAG

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::fields]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.fields
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.shape.Shape) (round : Std.Usize)
  (layout1 : moulin_mpc.layout.Layout) :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  let i ← setup.shape.HASHED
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
      moulin_mpc.engine.Step.Upload layout1 self.parties (alloc.vec.Vec.new
      moulin_mpc.wire.Field)
  | 2 =>
    let f ← moulin_mpc.rounds.toss 1#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.JointKey layout1 self.parties (alloc.vec.Vec.new
      moulin_mpc.wire.Field)
  | 3 =>
    moulin_mpcengineEngineInst.fields moulin_mpc.engine.Step.Multiply layout1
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
  | 19 =>
    let f ← moulin_mpc.rounds.toss 4#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 20 =>
    let f ← setup.shape.listed params.WIDTH
    let i1 ← 3#usize * params.TIE_LANES
    let v1 ← moulin_core.pack.Vector.integers i1 44#u32
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
    let f1 ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s1
    let y ←
      lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ] : Array
        moulin_mpc.wire.Field 3#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 21 =>
    let f ← moulin_mpc.rounds.toss 5#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 22 =>
    let f ← moulin_mpc.rounds.check_commit moulin_mpc.labels.Echo.KeyCommit
    let i1 ← params.OPENED
    let f1 ← setup.shape.listed i1
    let y ←
      lift (Std.Array.to_slice (Array.make 3#usize [ f, f1, hashes ] : Array
        moulin_mpc.wire.Field 3#usize))
    ok (alloc.slice.Slice.into_vec y)
  | _ =>
    if 5#usize <= round
    then
      if round < 10#usize
      then
        let i1 ← round - 5#usize
        moulin_mpc.rounds.final_check moulin_mpcengineEngineInst i1 layout1
          self.parties
      else
        if 11#usize <= round
        then
          if round < 19#usize
          then ok (alloc.vec.Vec.new moulin_mpc.wire.Field)
          else
            let f ← moulin_mpc.rounds.check_open moulin_mpc.labels.Echo.KeyOpen
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                moulin_mpc.wire.Field 1#usize))
            ok (alloc.slice.Slice.into_vec y)
        else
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
          let f ← moulin_mpc.rounds.check_open moulin_mpc.labels.Echo.KeyOpen
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
              moulin_mpc.wire.Field 1#usize))
          ok (alloc.slice.Slice.into_vec y)
      else
        let f ← moulin_mpc.rounds.check_open moulin_mpc.labels.Echo.KeyOpen
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
            moulin_mpc.wire.Field 1#usize))
        ok (alloc.slice.Slice.into_vec y)

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::sums]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.sums (self : setup.shape.Shape) : Result Std.Usize := do
  if self.parties > self.threshold
  then params.Form.dealt self.form
  else ok 0#usize

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::grows]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.grows
  (self : setup.shape.Shape) (a : Std.Usize) (b : Std.Usize) :
  Result Bool
  := do
  setup.transfers.grows a b

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::handed_for]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.handed_for
  (self : setup.shape.Shape) (h : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let b ← setup.shape.Shape.grows self h j
  if b
  then let i ← setup.shape.PER_PAIR
       setup.shape.WIDE * i
  else let i ← 1#usize + setup.shape.WIDE
       i * params.BASE

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::handed]: loop body 0:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.shape.Shape.handed_loop.body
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

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::handed]: loop 0:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.shape.Shape.handed_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (h : Std.Usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => setup.shape.Shape.handed_loop.body f i i1 h iter1
      count1)
    (iter, count)

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::handed]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[reducible]
def _root_.glaze_lasting.setup.shape.Shape.handed
  (self : setup.shape.Shape) (h : Std.Usize) : Result Std.Usize := do
  setup.shape.Shape.handed_loop { start := 0#usize, «end» := self.parties }
    self.form self.threshold self.parties h 0#usize

/-- [glaze_lasting::setup::shape::DEAL]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.shape.DEAL : Std.Usize := 11#usize

/-- [glaze_lasting::setup::shape::LIFT]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.shape.LIFT : Std.Usize := 10#usize

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::near]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.near
  (self : setup.shape.Shape) (d : Std.Usize) (j : Std.Usize) :
  Result Bool
  := do
  let i ← j + self.parties
  let i1 ← d % self.parties
  let i2 ← i - i1
  let i3 ← i2 % self.parties
  ok (i3 < self.threshold)

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::transfers]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.transfers
  (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.impl.digit self.form
  params.COLUMNS * i

/-- [glaze_lasting::setup::shape::PROVES]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.shape.PROVES : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 15#usize, 18#usize ]

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::turn]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.turn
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
      setup.transfers.bytes i1 grower i2
    else ok 0#usize
  else ok 0#usize

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::trees]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.trees (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.impl.digit self.form
  let i1 ← trees.message_bytes i
  params.COLUMNS * i1

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::places]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.places
  (self : setup.shape.Shape) : Result Std.Usize := do
  let i ← params.Form.rows self.form
  i + 3#usize

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::linked]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.linked
  (self : setup.shape.Shape) (round : Std.Usize) (a : Std.Usize)
  (b : Std.Usize) :
  Result Std.Usize
  := do
  let grower ← setup.shape.Shape.grows self a b
  let inner ← setup.shape.Shape.turn self round grower
  let i ← lift (UScalar.cast_fromBool .Usize grower)
  let i1 ← Array.index_usize setup.shape.PROVES i
  let inner1 ←
    if round = i1
    then
      do
      let i2 ← setup.shape.Shape.trees self
      let i3 ← setup.shape.Shape.places self
      let i4 ← params.COLUMNS * i3
      let i5 ← zq.bytes i4
      let i6 ← i2 + i5
      inner + i6
    else ok inner
  if inner1 > 0#usize
  then inner1 + pairs.TAG
  else ok 0#usize

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::dealt_by]: loop body 0:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.shape.Shape.dealt_by_loop.body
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

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::dealt_by]: loop 0:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.shape.Shape.dealt_by_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (d : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => setup.shape.Shape.dealt_by_loop.body f i i1 d iter1
      out1)
    (iter, out)

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::dealt_by]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.dealt_by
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

/-- [glaze_lasting::setup::shape::LAST]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.shape.LAST : Std.Usize := 23#usize

/-- [glaze_lasting::setup::shape::TOSS]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.shape.TOSS : Std.Usize := 19#usize

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::source]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.source
  (self : setup.shape.Shape) (i : Std.Usize) : Result Std.Usize := do
  let i1 ← setup.shape.SQUARED * moulin_mpc.layout.SLOTS
  i1 + i

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::grouped]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.grouped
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

/-- [glaze_lasting::setup::shape::{glaze_lasting::setup::shape::Shape}::bound]:
    Source: 'glaze/lasting/src/setup/shape.rs' -/
def _root_.glaze_lasting.setup.shape.Shape.bound (self : setup.shape.Shape) : Result Std.I128 := do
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

/-- Trait implementation: [glaze_lasting::setup::shape::{impl core::clone::Clone for glaze_lasting::setup::shape::Shape}]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
@[reducible]
def _root_.glaze_lasting.setup.shape.Shape.Insts.CoreCloneClone : core.clone.Clone setup.shape.Shape
  := {
  clone := setup.shape.Shape.Insts.CoreCloneClone.clone
}

end glaze_lasting
