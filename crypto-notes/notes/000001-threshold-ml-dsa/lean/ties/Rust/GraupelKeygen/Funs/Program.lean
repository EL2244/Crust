-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Draws
import Rust.GraupelKeygen.Funs.Layout
import Rust.GraupelKeygen.Funs.Placement
import Rust.GraupelKeygen.Funs.Slots
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::program::CANDIDATE_BITS]
    Source: 'graupel/keygen/src/program.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.program.CANDIDATE_BITS : Std.Usize := 44#usize

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::new]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Tests.new
  (program1 : moulin_mpc.program.Program) (sources : moulin_mpc.program.Wires)
  (sound : Bool) :
  Result (program.Tests × moulin_mpc.program.Program × Bool)
  := do
  let (w, program2, sound1) ← moulin_mpc.gadgets.bits program1 sources sound
  let candidates ← slots.runs w program.CANDIDATE_BITS
  let ranges ← moulin_mpc.gadgets.Comparisons.new
  let ends ← moulin_mpc.gadgets.Comparisons.new
  let a := Array.repeat 2#usize 0#usize
  ok
    ({
       candidates,
       pairs := (alloc.vec.Vec.new moulin_mpc.program.Wires),
       ranges,
       in_range := moulin_mpc.program.Opened.NOWHERE,
       chosen := a,
       masked := moulin_mpc.program.Opened.NOWHERE,
       ends
     }, program2, sound1)

/-- [graupel_keygen::program::inverse_roots]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.inverse_roots_loop0.body
  (program1 : moulin_mpc.program.Program) (sources : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (squares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, squares))
  | some i =>
    let w ← moulin_mpc.program.Program.at program1 sources i
    let i1 ← lift (UScalar.cast .Usize w)
    let square ← moulin_mpc.layout.Layout.square program1.layout i1
    let f ← moulin_mpc.program.Program.opened_product program1 square
    let squares1 ← alloc.vec.Vec.push squares f
    ok (cont (iter1, squares1))

/-- [graupel_keygen::program::inverse_roots]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.inverse_roots_loop0
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program) (sources : moulin_mpc.program.Wires)
  (squares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, squares1) => program.inverse_roots_loop0.body program1 sources
      iter1 squares1)
    (iter, squares)

/-- [graupel_keygen::program::inverse_roots]: loop body 1:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.inverse_roots_loop1.body
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sound)
  | some i =>
    if sound
    then
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.field.Fp) inverses i
      let sound1 ←
        core.cmp.PartialEq.ne.trait_default
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
          moulin_core.field.Fp.ZERO
      ok (cont (iter1, sound1))
    else ok (cont (iter1, false))

/-- [graupel_keygen::program::inverse_roots]: loop 1:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.inverse_roots_loop1
  (iter : core.ops.range.Range Std.Usize) (sound : Bool)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) :
  Result Bool
  := do
  loop
    (fun (iter1, sound1) => program.inverse_roots_loop1.body inverses iter1
      sound1)
    (iter, sound)

/-- [graupel_keygen::program::inverse_roots]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.inverse_roots
  (program1 : moulin_mpc.program.Program) (sources : moulin_mpc.program.Wires)
  (sound : Bool) :
  Result (moulin_mpc.program.Stored × moulin_mpc.program.Program × Bool)
  := do
  let i ← moulin_mpc.program.Wires.impl.len sources
  let squares := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let i1 ← moulin_mpc.program.Wires.impl.len sources
  let (program2, squares1) ←
    program.inverse_roots_loop0 { start := 0#usize, «end» := i1 } program1
      sources squares
  let s := alloc.vec.Vec.deref squares1
  let inverses ← moulin_core.field.Fp.inverse_roots s
  let i2 := alloc.vec.Vec.len inverses
  let sound1 ←
    program.inverse_roots_loop1 { start := 0#usize, «end» := i2 } sound
      inverses
  let s1 := alloc.vec.Vec.deref inverses
  let (s2, program3) ← moulin_mpc.program.Program.store program2 s1
  ok (s2, program3, sound1)

/-- [graupel_keygen::program::{graupel_keygen::program::Thinning}::new]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Thinning.new
  (program1 : moulin_mpc.program.Program) (placement1 : placement.Placement)
  (step : Std.Usize) (sound : Bool) :
  Result (program.Thinning × moulin_mpc.program.Program × Bool)
  := do
  let i ← draws.places.MAIN * step
  let (twins, program2) ←
    placement.Placement.impl.twins placement1 program1 layout.BY_SIGNS i
      draws.places.MAIN
  let w ← Array.index_usize twins 0#usize
  let w1 ← Array.index_usize twins 1#usize
  let w2 ← Array.index_usize twins 0#usize
  let (s, program3, sound1) ← program.inverse_roots program2 w2 sound
  ok ({ sources := w, masks := w1, inverses := s }, program3, sound1)

/-- [graupel_keygen::program::half_sums]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.half_sums
  (program1 : moulin_mpc.program.Program) (sources : moulin_mpc.program.Wires)
  (sound : Bool) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program × Bool)
  := do
  let (both, program2, sound1) ← moulin_mpc.gadgets.bits program1 sources sound
  let i ← moulin_mpc.program.Wires.impl.len sources
  let count ← i / 2#usize
  let ones ← moulin_mpc.program.Program.ones program2 count
  let w ← moulin_mpc.program.Wires.slice both 0#usize count
  let f ← moulin_mpc.program.Factor.ONE
  let i1 ← 2#usize * count
  let w1 ← moulin_mpc.program.Wires.slice both count i1
  let f1 ← moulin_mpc.program.Factor.ONE
  let f2 ←
    moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
  let f3 ← moulin_mpc.program.Factor.number f2
  let s ←
    lift (Array.to_slice
      (Array.make 3#usize [
        ({ wires := w, factor := f } : moulin_mpc.program.Input),
        ({ wires := w1, factor := f1 } : moulin_mpc.program.Input),
        ({ wires := ones, factor := f3 } : moulin_mpc.program.Input)
        ]))
  let (w2, program3) ← moulin_mpc.program.Program.lanes program2 s
  ok (w2, program3, sound1)

/-- [graupel_keygen::program::LOCK_PRODUCTS]
    Source: 'graupel/keygen/src/program.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.program.LOCK_PRODUCTS : Result Std.Usize := slots.POINTS * slots.ROW

/-- [graupel_keygen::program::POLYNOMIALS]
    Source: 'graupel/keygen/src/program.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.program.POLYNOMIALS : Std.Usize := 11#usize

/-- [graupel_keygen::program::CANDIDATES]
    Source: 'graupel/keygen/src/program.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.program.CANDIDATES : Std.Usize := 6#usize

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::new]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.new
  (program1 : moulin_mpc.program.Program) (placement1 : placement.Placement) :
  Result ((core.result.Result program.Secrets moulin_mpc.error.Abort) ×
    moulin_mpc.program.Program)
  := do
  let locks ← draws.places.LOCK_KEYS * draws.places.LOCK_KEY
  let i ← 2#usize * draws.places.MAIN
  let (sources, program2) ←
    placement.Placement.impl.free placement1 program1 layout.SOURCES 0#usize i
  let (sk, program3, sound) ← program.half_sums program2 sources true
  let i1 ← 2#usize * draws.places.MAIN
  let i2 ← 2#usize * draws.places.OPENING
  let (sources1, program4) ←
    placement.Placement.impl.free placement1 program3 layout.SOURCES i1 i2
  let (ok1, program5, sound1) ← program.half_sums program4 sources1 sound
  let i3 ← draws.places.MAIN + draws.places.OPENING
  let i4 ← 2#usize * i3
  let i5 ← 2#usize * locks
  let (sources2, program6) ←
    placement.Placement.impl.free placement1 program5 layout.SOURCES i4 i5
  let (g, program7, sound2) ← program.half_sums program6 sources2 sound1
  let i6 ← draws.places.MAIN + draws.places.OPENING
  let i7 ← i6 + locks
  let i8 ← 2#usize * i7
  let i9 ← program.CANDIDATES * program.CANDIDATE_BITS
  let (sources3, program8) ←
    placement.Placement.impl.free placement1 program7 layout.SOURCES i8 i9
  let (tests, program9, sound3) ← program.Tests.new program8 sources3 sound2
  let (first, program10, sound4) ←
    program.Thinning.new program9 placement1 0#usize sound3
  let (second, program11, sound5) ←
    program.Thinning.new program10 placement1 1#usize sound4
  let (third, program12, sound6) ←
    program.Thinning.new program11 placement1 2#usize sound5
  let r ← moulin_mpc.gadgets.formed sound6
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i10 ← program.LOCK_PRODUCTS
    let i11 ← draws.places.LOCK_KEYS * i10
    let i12 ← program.POLYNOMIALS * draws.places.GAMMA
    let count ← i11 + i12
    let v ← placement.Placement.rows placement1
    let m ← slots.maps
    let (w, program13) ←
      placement.Placement.impl.free placement1 program12 layout.SQUARES 0#usize
        layout.SQUARE_MASKS
    let m1 ← moulin_mpc.gadgets.Masks.new w
    let (a, program14) ←
      placement.Placement.impl.twins placement1 program13 layout.PRODUCTS
        0#usize count
    let (a1, program15) ←
      placement.Placement.impl.twins placement1 program14 layout.TRITS 0#usize
        layout.TRIT_TWINS
    ok (core.result.Result.Ok
      {
        round := 0#usize,
        sets := v,
        maps := m,
        squares := m1,
        products := a,
        thinning := (Array.make 3#usize [ first, second, third ]),
        trit_twins := a1,
        trits := moulin_mpc.gadgets.Trits.NONE,
        sk,
        ok := ok1,
        g,
        lock_products := (alloc.vec.Vec.new moulin_mpc.program.Wires),
        square_points := moulin_mpc.program.Wires.NONE,
        correlation := moulin_mpc.program.Wires.NONE,
        a := moulin_mpc.program.Wires.NONE,
        a_squares := moulin_mpc.program.Wires.NONE,
        norm_squares := moulin_mpc.program.Wires.NONE,
        tests
      }, program15)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        program.Secrets (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, program12)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::keep]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.keep
  (self : program.Secrets) (program1 : moulin_mpc.program.Program) :
  Result (moulin_mpc.mac.Rows × moulin_mpc.mac.Rows)
  := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets layout.LONG
  let r ← moulin_mpc.mac.Placed.keep p program1
  let p1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets layout.SMALL
  let r1 ← moulin_mpc.mac.Placed.keep p1 program1
  ok (r, r1)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tie]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.tie
  (self : program.Secrets) (program1 : moulin_mpc.program.Program)
  (first : Std.Usize) (values : moulin_mpc.program.Wires) :
  Result (program.Secrets × moulin_mpc.program.Program)
  := do
  let (p, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets layout.LONG
  let (p1, program2) ←
    moulin_mpc.mac.Placed.carry_in_row p program1 first values
  let v := index_mut_back p1
  ok ({ self with sets := v }, program2)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tie_square]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.tie_square
  (self : program.Secrets) (program1 : moulin_mpc.program.Program) :
  Result (program.Secrets × moulin_mpc.program.Program)
  := do
  let i ← moulin_mpc.program.Wires.impl.len self.square_points
  let i1 ← i / slots.POINTS
  let points ← slots.runs self.square_points i1
  let s := alloc.vec.Vec.deref points
  let (square, program2) ← slots.from_points_main program1 self.maps s
  let r ← draws.places.SK2
  let (self1, program3) ← program.Secrets.tie self program2 r.start square
  let (masks, m) ←
    moulin_mpc.gadgets.Masks.take self1.squares draws.places.MAIN
  let (w, program4) ← moulin_mpc.program.Program.square program3 square masks
  ok ({ self1 with squares := m, norm_squares := w }, program4)

/-- [graupel_keygen::program::SECOND_WEIGHT]
    Source: 'graupel/keygen/src/program.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.program.SECOND_WEIGHT : Std.I64 := 36#i64

/-- [graupel_keygen::program::FIRST_PART]
    Source: 'graupel/keygen/src/program.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.program.FIRST_PART : Std.Usize := 5#usize

/-- [graupel_keygen::program::correlation]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.correlation_loop0.body
  (products : moulin_mpc.program.Wires) (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Input)) (alloc.vec.Vec moulin_mpc.program.Input))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some b =>
    let i ←
      if b < program.FIRST_PART
      then ok 1#i64
      else ok program.SECOND_WEIGHT
    let weight ← moulin_core.field.Fp.from_i64 i
    let i1 ← draws.places.GAMMA * b
    let i2 ← b + 1#usize
    let i3 ← draws.places.GAMMA * i2
    let wires ← moulin_mpc.program.Wires.slice products i1 i3
    let f ← moulin_mpc.program.Factor.number weight
    let inputs1 ←
      alloc.vec.Vec.push inputs ({ wires, factor := f } :
        moulin_mpc.program.Input)
    ok (cont (iter1, inputs1))

/-- [graupel_keygen::program::correlation]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.correlation_loop0
  (iter : core.ops.range.Range Std.Usize) (products : moulin_mpc.program.Wires)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (alloc.vec.Vec moulin_mpc.program.Input)
  := do
  loop
    (fun (iter1, inputs1) => program.correlation_loop0.body products iter1
      inputs1)
    (iter, inputs)

/-- [graupel_keygen::program::correlation]: loop body 1:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.correlation_loop1.body
  (program1 : moulin_mpc.program.Program) (half : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (slots1 : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots1)
  | some k =>
    if k < draws.places.GAMMA
    then
      let w ← moulin_mpc.program.Program.at program1 half k
      let slots2 ← alloc.vec.Vec.push slots1 w
      ok (cont (iter1, slots2))
    else
      let i ← slots.ROW - 1#usize
      let k1 ← i - k
      let w ← moulin_mpc.program.Program.at program1 half k1
      let slots2 ← alloc.vec.Vec.push slots1 w
      ok (cont (iter1, slots2))

/-- [graupel_keygen::program::correlation]: loop 1:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.correlation_loop1
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program) (half : moulin_mpc.program.Wires)
  (slots1 : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, slots2) => program.correlation_loop1.body program1 half iter1
      slots2)
    (iter, slots1)

/-- [graupel_keygen::program::correlation]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.correlation
  (program1 : moulin_mpc.program.Program) (products : moulin_mpc.program.Wires)
  :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let inputs :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Input program.POLYNOMIALS
  let inputs1 ←
    program.correlation_loop0
      { start := 0#usize, «end» := program.POLYNOMIALS } products inputs
  let s := alloc.vec.Vec.deref inputs1
  let (half, program2) ← moulin_mpc.program.Program.lanes program1 s
  let slots1 := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire slots.ROW
  let slots2 ←
    program.correlation_loop1 { start := 0#usize, «end» := slots.ROW } program2
      half slots1
  let s1 := alloc.vec.Vec.deref slots2
  let (slots3, program3) ← moulin_mpc.program.Program.list program2 s1
  let (w, program4) ←
    moulin_mpc.program.Program.map program3 slots3
      moulin_mpc.maps.Map.InverseNtt
  let w1 ← moulin_mpc.program.Wires.slice w 0#usize draws.places.GAMMA
  ok (w1, program4)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::square_keys]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.square_keys
  (self : program.Secrets) (program1 : moulin_mpc.program.Program) :
  Result (program.Secrets × moulin_mpc.program.Program)
  := do
  let (self1, program2) ←
    program.Secrets.tie self program1 draws.places.SK.start self.sk
  let (points, program3) ← slots.points_main program2 self1.maps self.sk
  let s := alloc.vec.Vec.deref points
  let (points1, program4) ← moulin_mpc.program.Program.concat program3 s
  let i ← moulin_mpc.program.Wires.impl.len points1
  let (masks, m) ← moulin_mpc.gadgets.Masks.take self1.squares i
  let (w, program5) ← moulin_mpc.program.Program.square program4 points1 masks
  let (a, program6) ← program.correlation program5 self1.correlation
  let r ← draws.places.A
  let (self2, program7) ←
    program.Secrets.tie { self1 with squares := m, square_points := w }
      program6 r.start a
  let i1 ← draws.places.GAMMA - 1#usize
  let (masks1, m1) ← moulin_mpc.gadgets.Masks.take self2.squares i1
  let w1 ← moulin_mpc.program.Wires.slice a 1#usize draws.places.GAMMA
  let (w2, program8) ← moulin_mpc.program.Program.square program7 w1 masks1
  ok ({ self2 with squares := m1, a, a_squares := w2 }, program8)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::product_masks]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.product_masks
  (self : program.Secrets) (first : Std.Usize) (count : Std.Usize) :
  Result (Array moulin_mpc.program.Wires 2#usize)
  := do
  let w ← Array.index_usize self.products 0#usize
  let i ← first + count
  let w1 ← moulin_mpc.program.Wires.slice w first i
  let w2 ← Array.index_usize self.products 1#usize
  let i1 ← first + count
  let w3 ← moulin_mpc.program.Wires.slice w2 first i1
  ok (Array.make 2#usize [ w1, w3 ])

/-- [graupel_keygen::program::correlation_products]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.correlation_products_loop.body
  (program1 : moulin_mpc.program.Program) (slots1 : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec moulin_mpc.program.Wire)
  (right : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire) × (alloc.vec.Vec moulin_mpc.program.Wire))
    ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec
    moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right))
  | some i =>
    let i1 ← i / draws.places.GAMMA
    let i2 ← slots.ROW * i1
    let i3 ← i % draws.places.GAMMA
    let i4 ← i2 + i3
    let w ← moulin_mpc.program.Program.at program1 slots1 i4
    let left1 ← alloc.vec.Vec.push left w
    let i5 ← i / draws.places.GAMMA
    let i6 ← slots.ROW * i5
    let i7 ← i6 + slots.ROW
    let i8 ← i7 - 1#usize
    let i9 ← i % draws.places.GAMMA
    let i10 ← i8 - i9
    let w1 ← moulin_mpc.program.Program.at program1 slots1 i10
    let right1 ← alloc.vec.Vec.push right w1
    ok (cont (iter1, left1, right1))

/-- [graupel_keygen::program::correlation_products]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.correlation_products_loop
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program) (slots1 : moulin_mpc.program.Wires)
  (left : alloc.vec.Vec moulin_mpc.program.Wire)
  (right : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wire) × (alloc.vec.Vec
    moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, left1, right1) => program.correlation_products_loop.body
      program1 slots1 iter1 left1 right1)
    (iter, left, right)

/-- [graupel_keygen::program::correlation_products]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.correlation_products
  (program1 : moulin_mpc.program.Program) (s : moulin_mpc.program.Wires)
  (masks : Array moulin_mpc.program.Wires 2#usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let (slots1, program2) ←
    moulin_mpc.program.Program.map program1 s moulin_mpc.maps.Map.Ntt
  let i ← program.POLYNOMIALS * draws.places.GAMMA
  let (left, right) ←
    program.correlation_products_loop { start := 0#usize, «end» := i } program2
      slots1 (alloc.vec.Vec.new moulin_mpc.program.Wire) (alloc.vec.Vec.new
      moulin_mpc.program.Wire)
  let s1 := alloc.vec.Vec.deref left
  let (left1, program3) ← moulin_mpc.program.Program.list program2 s1
  let s2 := alloc.vec.Vec.deref right
  let (right1, program4) ← moulin_mpc.program.Program.list program3 s2
  let w ← Array.index_usize masks 0#usize
  let w1 ← Array.index_usize masks 1#usize
  moulin_mpc.program.Program.product program4 left1 right1 w w1

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tie_signing_key]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.tie_signing_key
  (self : program.Secrets) (program1 : moulin_mpc.program.Program) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × program.Secrets ×
    moulin_mpc.program.Program)
  := do
  let (r, program2) ← moulin_mpc.gadgets.Trits.trits self.trits program1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, program3) ← moulin_mpc.gadgets.fips_key program2 val
    let r1 ← draws.places.S
    let (self1, program4) ← program.Secrets.tie self program3 r1.start s
    let i ← program.LOCK_PRODUCTS
    let i1 ← draws.places.LOCK_KEYS * i
    let i2 ← program.POLYNOMIALS * draws.places.GAMMA
    let masks ← program.Secrets.product_masks self1 i1 i2
    let (w, program5) ← program.correlation_products program4 s masks
    ok (core.result.Result.Ok (), { self1 with correlation := w }, program5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self, program2)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tie_locks]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.Secrets.tie_locks_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Secrets)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Secrets ×
    moulin_mpc.program.Program) (program.Secrets × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some j =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.lock_products j
    let v ← slots.runs w slots.ROW
    let s := alloc.vec.Vec.deref v
    let (product, program2) ← slots.from_points_small program1 self.maps s
    let r ← draws.places.G_OK
    let i ← draws.places.OPENING * j
    let i1 ← r.start + i
    let (self1, program3) ← program.Secrets.tie self program2 i1 product
    ok (cont (iter1, self1, program3))

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tie_locks]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.Secrets.tie_locks_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Secrets)
  (program1 : moulin_mpc.program.Program) :
  Result (program.Secrets × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.Secrets.tie_locks_loop.body iter1
      self1 program2)
    (iter, self, program1)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tie_locks]:
    Source: 'graupel/keygen/src/program.rs' -/
@[reducible]
def _root_.graupel_keygen.program.Secrets.tie_locks
  (self : program.Secrets) (program1 : moulin_mpc.program.Program) :
  Result (program.Secrets × moulin_mpc.program.Program)
  := do
  program.Secrets.tie_locks_loop
    { start := 0#usize, «end» := draws.places.LOCK_KEYS } self program1

/-- [graupel_keygen::program::STRIDE]
    Source: 'graupel/keygen/src/program.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.program.STRIDE : Std.Usize := 16#usize

/-- [graupel_keygen::program::spread]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.spread_loop.body
  (program1 : moulin_mpc.program.Program) (key : moulin_mpc.program.Wires)
  (zero : moulin_mpc.program.Wire) (iter : core.ops.range.Range Std.Usize)
  (wires : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wires)
  | some «at» =>
    let component ← «at» / slots.ROW
    let i ← «at» % slots.ROW
    if i < program.STRIDE
    then
      let i1 ← program.STRIDE * component
      let i2 ← i1 + i
      let zero1 ← moulin_mpc.program.Program.at program1 key i2
      let wires1 ← alloc.vec.Vec.push wires zero1
      ok (cont (iter1, wires1))
    else let wires1 ← alloc.vec.Vec.push wires zero
         ok (cont (iter1, wires1))

/-- [graupel_keygen::program::spread]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.spread_loop
  (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program) (key : moulin_mpc.program.Wires)
  (zero : moulin_mpc.program.Wire)
  (wires : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, wires1) => program.spread_loop.body program1 key zero iter1
      wires1)
    (iter, wires)

/-- [graupel_keygen::program::spread]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.spread
  (program1 : moulin_mpc.program.Program) (key : moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty moulin_mpc.program.Term))
  let (zero, program2) ← moulin_mpc.program.Program.sum program1 s
  let wires :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire draws.places.OPENING
  let wires1 ←
    program.spread_loop { start := 0#usize, «end» := draws.places.OPENING }
      program2 key zero wires
  let s1 := alloc.vec.Vec.deref wires1
  moulin_mpc.program.Program.list program2 s1

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::multiply_locks]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.Secrets.multiply_locks_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec moulin_mpc.mac.Placed) (m : slots.Maps)
  (m1 : moulin_mpc.gadgets.Masks) (a : Array moulin_mpc.program.Wires 2#usize)
  (a1 : Array program.Thinning 3#usize)
  (a2 : Array moulin_mpc.program.Wires 2#usize) (t : moulin_mpc.gadgets.Trits)
  (w : moulin_mpc.program.Wires) (w1 : moulin_mpc.program.Wires)
  (w2 : moulin_mpc.program.Wires) (w3 : moulin_mpc.program.Wires)
  (w4 : moulin_mpc.program.Wires) (w5 : moulin_mpc.program.Wires)
  (w6 : moulin_mpc.program.Wires) (w7 : moulin_mpc.program.Wires)
  (t1 : program.Tests) (g : moulin_mpc.program.Wires)
  (ok_points : moulin_mpc.program.Wires)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec moulin_mpc.program.Wires)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wires) × moulin_mpc.program.Program) ((alloc.vec.Vec
    moulin_mpc.program.Wires) × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, program1))
  | some j =>
    let i1 ← draws.places.LOCK_KEY * j
    let i2 ← j + 1#usize
    let i3 ← draws.places.LOCK_KEY * i2
    let w8 ← moulin_mpc.program.Wires.slice g i1 i3
    let (key, program2) ← program.spread program1 w8
    let (points, program3) ← slots.points_small program2 m key
    let s := alloc.vec.Vec.deref points
    let (points1, program4) ← moulin_mpc.program.Program.concat program3 s
    let i4 ← program.LOCK_PRODUCTS
    let i5 ← i4 * j
    let i6 ← program.LOCK_PRODUCTS
    let masks ←
      program.Secrets.product_masks
        {
          round := i,
          sets := v,
          maps := m,
          squares := m1,
          products := a,
          thinning := a1,
          trit_twins := a2,
          trits := t,
          sk := w,
          ok := w1,
          g := w2,
          lock_products := v1,
          square_points := w3,
          correlation := w4,
          a := w5,
          a_squares := w6,
          norm_squares := w7,
          tests := t1
        } i5 i6
    let w9 ← Array.index_usize masks 0#usize
    let w10 ← Array.index_usize masks 1#usize
    let (w11, program5) ←
      moulin_mpc.program.Program.product program4 points1 ok_points w9 w10
    let v2 ← alloc.vec.Vec.push v1 w11
    ok (cont (iter1, v2, program5))

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::multiply_locks]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.Secrets.multiply_locks_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec moulin_mpc.mac.Placed) (m : slots.Maps)
  (m1 : moulin_mpc.gadgets.Masks) (a : Array moulin_mpc.program.Wires 2#usize)
  (a1 : Array program.Thinning 3#usize)
  (a2 : Array moulin_mpc.program.Wires 2#usize) (t : moulin_mpc.gadgets.Trits)
  (w : moulin_mpc.program.Wires) (w1 : moulin_mpc.program.Wires)
  (w2 : moulin_mpc.program.Wires) (v1 : alloc.vec.Vec moulin_mpc.program.Wires)
  (w3 : moulin_mpc.program.Wires) (w4 : moulin_mpc.program.Wires)
  (w5 : moulin_mpc.program.Wires) (w6 : moulin_mpc.program.Wires)
  (w7 : moulin_mpc.program.Wires) (t1 : program.Tests)
  (program1 : moulin_mpc.program.Program) (g : moulin_mpc.program.Wires)
  (ok_points : moulin_mpc.program.Wires) :
  Result ((alloc.vec.Vec moulin_mpc.program.Wires) ×
    moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, v2, program2) => program.Secrets.multiply_locks_loop.body i v
      m m1 a a1 a2 t w w1 w2 w3 w4 w5 w6 w7 t1 g ok_points iter1 v2 program2)
    (iter, v1, program1)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::multiply_locks]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.multiply_locks
  (self : program.Secrets) (program1 : moulin_mpc.program.Program) :
  Result (program.Secrets × moulin_mpc.program.Program)
  := do
  let r ← draws.places.OK
  let (self1, program2) ← program.Secrets.tie self program1 r.start self.ok
  let r1 ← draws.places.G
  let (self2, program3) ← program.Secrets.tie self1 program2 r1.start self.g
  let (points, program4) ← slots.points_small program3 self2.maps self.ok
  let s := alloc.vec.Vec.deref points
  let (ok_points, program5) ← moulin_mpc.program.Program.concat program4 s
  let (v, program6) ←
    program.Secrets.multiply_locks_loop
      { start := 0#usize, «end» := draws.places.LOCK_KEYS } self2.round
      self2.sets self2.maps self2.squares self2.products self2.thinning
      self2.trit_twins self2.trits self2.sk self2.ok self2.g
      self2.lock_products self2.square_points self2.correlation self2.a
      self2.a_squares self2.norm_squares self2.tests program5 self.g ok_points
  ok ({ self2 with lock_products := v }, program6)

/-- [graupel_keygen::program::{graupel_keygen::program::Thinning}::apply]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Thinning.apply
  (self : program.Thinning) (program1 : moulin_mpc.program.Program)
  (x : moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let (signed, program2) ←
    moulin_mpc.program.Program.times_sign program1 self.sources self.inverses x
      self.masks
  let f ← moulin_mpc.program.HALF
  let f1 ← moulin_mpc.program.HALF
  moulin_mpc.program.Program.combine program2 x f signed f1

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::key_steps]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.key_steps
  (self : program.Secrets) (program1 : moulin_mpc.program.Program) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × program.Secrets ×
    moulin_mpc.program.Program)
  := do
  let (i, v, t, program2) ←
    match self.round.val with
    | 1 =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sets)
      let (program3, s1) ← moulin_mpc.mac.link_keys program1 s
      let w ← Array.index_usize self.trit_twins 1#usize
      let w1 ← Array.index_usize self.trit_twins 0#usize
      let (t1, program4) ← moulin_mpc.gadgets.Trits.new program3 w w1
      let v1 := deref_mut_back s1
      ok (1#usize, v1, t1, program4)
    | 2 =>
      do
      let (t1, program3) ← moulin_mpc.gadgets.Trits.open self.trits program1
      ok (2#usize, self.sets, t1, program3)
    | _ => ok (self.round, self.sets, self.trits, program1)
  let (w, program3) ←
    if i <= 3#usize
    then
      do
      let i1 ← i - 1#usize
      let t1 ← Array.index_usize self.thinning i1
      program.Thinning.apply t1 program2 self.sk
    else ok (self.sk, program2)
  match i.val with
  | 1 =>
    let (self1, program4) ←
      program.Secrets.multiply_locks
        { self with round := 1#usize, sets := v, trits := t, sk := w } program3
    ok (core.result.Result.Ok (), self1, program4)
  | 2 =>
    let (self1, program4) ←
      program.Secrets.tie_locks
        { self with round := 2#usize, sets := v, trits := t, sk := w } program3
    ok (core.result.Result.Ok (), self1, program4)
  | 3 =>
    let (r, self1, program4) ←
      program.Secrets.tie_signing_key
        { self with round := 3#usize, sets := v, trits := t, sk := w } program3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok (), self1, program4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r1, self1, program4)
  | 4 =>
    let (self1, program4) ←
      program.Secrets.square_keys
        { self with round := 4#usize, sets := v, trits := t, sk := w } program3
    ok (core.result.Result.Ok (), self1, program4)
  | 5 =>
    let (self1, program4) ←
      program.Secrets.tie_square
        { self with round := 5#usize, sets := v, trits := t, sk := w } program3
    ok (core.result.Result.Ok (), self1, program4)
  | _ =>
    ok (core.result.Result.Ok (),
      { self with round := i, sets := v, trits := t, sk := w }, program3)

/-- [graupel_keygen::program::FIRST_WEIGHT]
    Source: 'graupel/keygen/src/program.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.program.FIRST_WEIGHT : Std.I64 := 171500#i64

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tested]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.Secrets.tested_loop0.body
  (self : program.Secrets) (program1 : moulin_mpc.program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec moulin_mpc.program.Term) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Term)) (program.Secrets × (alloc.vec.Vec
    moulin_mpc.program.Term)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, terms))
  | some i =>
    let w ← moulin_mpc.program.Program.at program1 self.norm_squares i
    let t ← moulin_mpc.program.Wire.times w moulin_core.field.Fp.ONE
    let terms1 ← alloc.vec.Vec.push terms t
    ok (cont (iter1, terms1))

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tested]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.Secrets.tested_loop0
  (iter : core.ops.range.Range Std.Usize) (self : program.Secrets)
  (program1 : moulin_mpc.program.Program)
  (terms : alloc.vec.Vec moulin_mpc.program.Term) :
  Result (program.Secrets × (alloc.vec.Vec moulin_mpc.program.Term))
  := do
  loop
    (fun (iter1, terms1) => program.Secrets.tested_loop0.body self program1
      iter1 terms1)
    (iter, terms)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tested]: loop body 1:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.Secrets.tested_loop1.body
  (w : moulin_mpc.program.Wires) (program1 : moulin_mpc.program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec moulin_mpc.program.Term) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Term)) (alloc.vec.Vec moulin_mpc.program.Term))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some i =>
    let w1 ← moulin_mpc.program.Program.at program1 w i
    let t ← moulin_mpc.program.Wire.times w1 moulin_core.field.Fp.ONE
    let terms1 ← alloc.vec.Vec.push terms t
    ok (cont (iter1, terms1))

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tested]: loop 1:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.Secrets.tested_loop1
  (iter : core.ops.range.Range Std.Usize) (w : moulin_mpc.program.Wires)
  (program1 : moulin_mpc.program.Program)
  (terms : alloc.vec.Vec moulin_mpc.program.Term) :
  Result (alloc.vec.Vec moulin_mpc.program.Term)
  := do
  loop
    (fun (iter1, terms1) => program.Secrets.tested_loop1.body w program1 iter1
      terms1)
    (iter, terms)

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::tested]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.tested
  (self : program.Secrets) (program1 : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let terms :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Term draws.places.MAIN
  let (self1, terms1) ←
    program.Secrets.tested_loop0
      { start := 0#usize, «end» := draws.places.MAIN } self program1 terms
  let s := alloc.vec.Vec.deref terms1
  let (norm, program2) ← moulin_mpc.program.Program.sum program1 s
  let w ← moulin_mpc.program.Program.at program2 self1.a 0#usize
  let f ← moulin_core.field.Fp.from_i64 program.FIRST_WEIGHT
  let t ← moulin_mpc.program.Wire.times w f
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ t ] : Array
      moulin_mpc.program.Term 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← draws.places.GAMMA - 1#usize
  let terms2 ←
    program.Secrets.tested_loop1 { start := 0#usize, «end» := i }
      self1.a_squares program2 ret
  let s1 := alloc.vec.Vec.deref terms2
  let (key, program3) ← moulin_mpc.program.Program.sum program2 s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ norm, key ]))
  moulin_mpc.program.Program.list program3 s2

/-- [graupel_keygen::program::CAPS]
    Source: 'graupel/keygen/src/program.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.program.CAPS : Result (Array Std.U64 2#usize) := do
  let i ← 15000#u64 * 15000#u64
  ok (Array.make 2#usize [ i, 82261899999#u64 ])

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::bits]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.Tests.bits_loop.body
  (self : program.Tests) (iter : core.ops.range.Range Std.Usize)
  (program1 : moulin_mpc.program.Program)
  (passed : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program1, passed))
  | some i =>
    let i1 ← self.masked.first + i
    let f ← moulin_mpc.program.Program.opened program1 i1
    let i2 ← moulin_core.field.Fp.value f
    let a ← program.CAPS
    let i3 ← Array.index_usize a i
    let i4 ← 2#usize * i
    let up ← moulin_mpc.gadgets.Comparisons.result self.ends i4
    let i5 ← 2#usize * i
    let i6 ← i5 + 1#usize
    let down ← moulin_mpc.gadgets.Comparisons.result self.ends i6
    let w ← moulin_mpc.program.Program.one program1
    let f1 ←
      if i2 < i3
      then ok moulin_core.field.Fp.ONE
      else ok moulin_core.field.Fp.ZERO
    let last ← moulin_mpc.program.Wire.times w f1
    let t ← moulin_mpc.program.Wire.times up moulin_core.field.Fp.ONE
    let f2 ←
      moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
    let t1 ← moulin_mpc.program.Wire.times down f2
    let s ← lift (Array.to_slice (Array.make 3#usize [ t, t1, last ]))
    let (w1, program2) ← moulin_mpc.program.Program.sum program1 s
    let passed1 ← alloc.vec.Vec.push passed w1
    ok (cont (iter1, program2, passed1))

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::bits]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.Tests.bits_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Tests)
  (program1 : moulin_mpc.program.Program)
  (passed : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, program2, passed1) => program.Tests.bits_loop.body self iter1
      program2 passed1)
    (iter, program1, passed)

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::bits]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Tests.bits
  (self : program.Tests) (program1 : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let passed := alloc.vec.Vec.with_capacity moulin_mpc.program.Wire 2#usize
  let (program2, passed1) ←
    program.Tests.bits_loop { start := 0#usize, «end» := 2#usize } self
      program1 passed
  let s := alloc.vec.Vec.deref passed1
  moulin_mpc.program.Program.list program2 s

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::compare_with_ends]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.Tests.compare_with_ends_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Tests)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Tests ×
    moulin_mpc.program.Program) (program.Tests × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some i =>
    let c ← Array.index_usize self.chosen i
    let i1 ← self.masked.first + i
    let o1 ← moulin_mpc.program.Program.opened program1 i1
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.candidates c
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.pairs c
    let i2 ← moulin_core.field.Fp.value o1
    let i3 ← i2 + 1#u64
    let (c1, program2) ←
      moulin_mpc.gadgets.Comparisons.push self.ends program1 w w1 i3
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.candidates c
    let w3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.pairs c
    let a ← program.CAPS
    let i4 ← Array.index_usize a i
    let f ← moulin_core.field.Fp.reduce i4
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub o1 f
    let i5 ← moulin_core.field.Fp.value f1
    let (c2, program3) ←
      moulin_mpc.gadgets.Comparisons.push c1 program2 w2 w3 i5
    ok (cont (iter1, { self with ends := c2 }, program3))

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::compare_with_ends]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.Tests.compare_with_ends_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Tests)
  (program1 : moulin_mpc.program.Program) :
  Result (program.Tests × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.Tests.compare_with_ends_loop.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::compare_with_ends]:
    Source: 'graupel/keygen/src/program.rs' -/
@[reducible]
def _root_.graupel_keygen.program.Tests.compare_with_ends
  (self : program.Tests) (program1 : moulin_mpc.program.Program) :
  Result (program.Tests × moulin_mpc.program.Program)
  := do
  program.Tests.compare_with_ends_loop { start := 0#usize, «end» := 2#usize }
    self program1

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::open_masked]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Tests.open_masked
  (self : program.Tests) (program1 : moulin_mpc.program.Program)
  (x : moulin_mpc.program.Wires) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × program.Tests ×
    moulin_mpc.program.Program)
  := do
  let s ←
    moulin_mpc.program.Program.opened_run program1 self.in_range.first
      program.CANDIDATES
  let opened ←
    alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
  let s1 := alloc.vec.Vec.deref opened
  let (first, sound) ← moulin_mpc.gadgets.first_one s1 0#usize true
  let s2 := alloc.vec.Vec.deref opened
  let i ← first + 1#usize
  let (second, sound1) ← moulin_mpc.gadgets.first_one s2 i sound
  let r ← moulin_mpc.gadgets.formed sound1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if second >= program.CANDIDATES
    then
      ok (core.result.Result.Err moulin_mpc.error.Abort.FewCandidates, self,
        program1)
    else
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.program.Wires) self.candidates first
      let (r0, program2) ←
        moulin_mpc.gadgets.numbers program1 w program.CANDIDATE_BITS
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.program.Wires) self.candidates second
      let (r1, program3) ←
        moulin_mpc.gadgets.numbers program2 w1 program.CANDIDATE_BITS
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ r0, r1 ]))
      let (r2, program4) ← moulin_mpc.program.Program.concat program3 s3
      let (masked, program5) ←
        moulin_mpc.program.Program.combine program4 x moulin_core.field.Fp.ONE
          r2 moulin_core.field.Fp.ONE
      let (o, program6) ← moulin_mpc.program.Program.open program5 masked
      ok (core.result.Result.Ok (),
        {
          self
            with
            chosen := (Array.make 2#usize [ first, second ]), masked := o
        }, program6)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self, program1)

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::open_ranges]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.Tests.open_ranges_loop.body
  (self : program.Tests) (iter : core.ops.range.Range Std.Usize)
  (results : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (program.Tests × (alloc.vec.Vec
    moulin_mpc.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, results))
  | some c =>
    let w ← moulin_mpc.gadgets.Comparisons.result self.ranges c
    let results1 ← alloc.vec.Vec.push results w
    ok (cont (iter1, results1))

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::open_ranges]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.Tests.open_ranges_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Tests)
  (results : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (program.Tests × (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  loop
    (fun (iter1, results1) => program.Tests.open_ranges_loop.body self iter1
      results1)
    (iter, results)

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::open_ranges]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Tests.open_ranges
  (self : program.Tests) (program1 : moulin_mpc.program.Program) :
  Result (program.Tests × moulin_mpc.program.Program)
  := do
  let results :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire program.CANDIDATES
  let (self1, results1) ←
    program.Tests.open_ranges_loop
      { start := 0#usize, «end» := program.CANDIDATES } self results
  let s := alloc.vec.Vec.deref results1
  let (results2, program2) ← moulin_mpc.program.Program.list program1 s
  let (o, program3) ← moulin_mpc.program.Program.open program2 results2
  ok ({ self1 with in_range := o }, program3)

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::compare_with_p]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.Tests.compare_with_p_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Tests)
  (program1 : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Tests ×
    moulin_mpc.program.Program) (program.Tests × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1))
  | some c =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.candidates c
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.pairs c
    let i ← moulin_core.field.P
    let (c1, program2) ←
      moulin_mpc.gadgets.Comparisons.push self.ranges program1 w w1 i
    ok (cont (iter1, { self with ranges := c1 }, program2))

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::compare_with_p]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.Tests.compare_with_p_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Tests)
  (program1 : moulin_mpc.program.Program) :
  Result (program.Tests × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program2) => program.Tests.compare_with_p_loop.body
      iter1 self1 program2)
    (iter, self, program1)

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::compare_with_p]:
    Source: 'graupel/keygen/src/program.rs' -/
@[reducible]
def _root_.graupel_keygen.program.Tests.compare_with_p
  (self : program.Tests) (program1 : moulin_mpc.program.Program) :
  Result (program.Tests × moulin_mpc.program.Program)
  := do
  program.Tests.compare_with_p_loop
    { start := 0#usize, «end» := program.CANDIDATES } self program1

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::pairs]: loop body 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.program.Tests.impl.pairs_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : program.Tests)
  (program1 : moulin_mpc.program.Program) (masks : moulin_mpc.gadgets.Masks) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Tests ×
    moulin_mpc.program.Program × moulin_mpc.gadgets.Masks) (program.Tests ×
    moulin_mpc.program.Program × moulin_mpc.gadgets.Masks))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program1, masks))
  | some c =>
    let i ← program.CANDIDATE_BITS / 2#usize
    let (taken, masks1) ← moulin_mpc.gadgets.Masks.take masks i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.candidates c
    let (w1, program2) ← moulin_mpc.gadgets.bit_pairs program1 w taken
    let v ← alloc.vec.Vec.push self.pairs w1
    ok (cont (iter1, { self with pairs := v }, program2, masks1))

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::pairs]: loop 0:
    Source: 'graupel/keygen/src/program.rs' -/
@[rust_loop]
def _root_.graupel_keygen.program.Tests.impl.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Tests)
  (program1 : moulin_mpc.program.Program) (masks : moulin_mpc.gadgets.Masks) :
  Result (program.Tests × moulin_mpc.program.Program ×
    moulin_mpc.gadgets.Masks)
  := do
  loop
    (fun (iter1, self1, program2, masks1) => program.Tests.impl.pairs_loop.body
      iter1 self1 program2 masks1)
    (iter, self, program1, masks)

/-- [graupel_keygen::program::{graupel_keygen::program::Tests}::pairs]:
    Source: 'graupel/keygen/src/program.rs' -/
@[reducible]
def _root_.graupel_keygen.program.Tests.impl.pairs
  (self : program.Tests) (program1 : moulin_mpc.program.Program)
  (masks : moulin_mpc.gadgets.Masks) :
  Result (program.Tests × moulin_mpc.program.Program ×
    moulin_mpc.gadgets.Masks)
  := do
  program.Tests.impl.pairs_loop
    { start := 0#usize, «end» := program.CANDIDATES } self program1 masks

/-- [graupel_keygen::program::{graupel_keygen::program::Secrets}::stage]:
    Source: 'graupel/keygen/src/program.rs' -/
def _root_.graupel_keygen.program.Secrets.stage
  (self : program.Secrets) (program1 : moulin_mpc.program.Program) :
  Result ((core.result.Result Bool moulin_mpc.error.Abort) × program.Secrets ×
    moulin_mpc.program.Program)
  := do
  let i ← self.round + 1#usize
  let (r, self1, program2) ←
    program.Secrets.key_steps { self with round := i } program1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self1.round.val with
    | 1 =>
      let (t, program3, m) ←
        program.Tests.impl.pairs self1.tests program2 self1.squares
      ok (core.result.Result.Ok true, { self1 with squares := m, tests := t },
        program3)
    | 7 =>
      let (t, program3) ← program.Tests.open_ranges self1.tests program2
      ok (core.result.Result.Ok true, { self1 with tests := t }, program3)
    | 8 =>
      let (tested, program3) ← program.Secrets.tested self1 program2
      let (r1, t, program4) ←
        program.Tests.open_masked self1.tests program3 tested
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok true, { self1 with tests := t }, program4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
        ok (r2, { self1 with tests := t }, program4)
    | 14 =>
      let b ← moulin_mpc.gadgets.Masks.spent self1.squares
      massert b
      let (bits, program3) ← program.Tests.bits self1.tests program2
      let i1 ← draws.places.SECRETS
      let (self2, program4) ← program.Secrets.tie self1 program3 i1 bits
      ok (core.result.Result.Ok true, self2, program4)
    | _ =>
      if 2#usize <= self1.round
      then
        if self1.round <= 6#usize
        then
          let (t, program3) ←
            if self1.round = 2#usize
            then program.Tests.compare_with_p self1.tests program2
            else ok (self1.tests, program2)
          let (c, program4, m) ←
            moulin_mpc.gadgets.Comparisons.round t.ranges program3
              self1.squares
          ok (core.result.Result.Ok true,
            { self1 with squares := m, tests := { t with ranges := c } },
            program4)
        else
          if 9#usize <= self1.round
          then
            if self1.round <= 13#usize
            then
              let (t, program3) ←
                if self1.round = 9#usize
                then program.Tests.compare_with_ends self1.tests program2
                else ok (self1.tests, program2)
              let (c, program4, m) ←
                moulin_mpc.gadgets.Comparisons.round t.ends program3
                  self1.squares
              ok (core.result.Result.Ok true,
                { self1 with squares := m, tests := { t with ends := c } },
                program4)
            else ok (core.result.Result.Ok false, self1, program2)
          else ok (core.result.Result.Ok false, self1, program2)
      else
        if 9#usize <= self1.round
        then
          if self1.round <= 13#usize
          then
            let (t, program3) ←
              if self1.round = 9#usize
              then program.Tests.compare_with_ends self1.tests program2
              else ok (self1.tests, program2)
            let (c, program4, m) ←
              moulin_mpc.gadgets.Comparisons.round t.ends program3
                self1.squares
            ok (core.result.Result.Ok true,
              { self1 with squares := m, tests := { t with ends := c } },
              program4)
          else ok (core.result.Result.Ok false, self1, program2)
        else ok (core.result.Result.Ok false, self1, program2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self1, program2)

end graupel_keygen
