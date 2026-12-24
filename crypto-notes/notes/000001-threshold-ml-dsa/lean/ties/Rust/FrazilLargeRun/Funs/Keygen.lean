-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLargeRun.Types
import Rust.FrazilLargeRun.Funs.AllocSrcSlice
import Rust.FrazilLargeRun.Funs.Batch
import Rust.FrazilLargeRun.Funs.CoreSrcSliceCmp
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.SliceEnds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::keygen::STACK]
    Source: 'frazil-large/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.keygen.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [frazil_large::keygen::TESTS]
    Source: 'frazil-large/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.frazil_large.keygen.TESTS : Std.Usize := 12#usize

/-- [frazil_large::keygen::MASKS]
    Source: 'frazil-large/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.keygen.MASKS : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 33#usize, 56#usize ]

/-- [frazil_large::keygen::KEEP]
    Source: 'frazil-large/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.keygen.KEEP : Array Std.U64 2#usize :=
  Array.make 2#usize [ 855175710492#u64, 977343669134#u64 ]

/-- [frazil_large::keygen::NINE]
    Source: 'frazil-large/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.keygen.NINE : Result (Array (Std.U64 × Std.U8) 16#usize) := do
  let i ← Array.index_usize keygen.KEEP 0#usize
  let i1 ← Array.index_usize keygen.KEEP 0#usize
  let i2 ← Array.index_usize keygen.KEEP 0#usize
  let i3 ← Array.index_usize keygen.KEEP 0#usize
  let i4 ← Array.index_usize keygen.KEEP 0#usize
  let i5 ← Array.index_usize keygen.KEEP 0#usize
  let i6 ← Array.index_usize keygen.KEEP 0#usize
  let i7 ← Array.index_usize keygen.KEEP 1#usize
  ok
    (Array.make 16#usize [
      (i, 7#u8), (i1, 7#u8), (i2, 7#u8), (i3, 8#u8), (i4, 8#u8), (i5, 8#u8),
      (i6, 7#u8), (i7, 8#u8), (0#u64, 8#u8), (0#u64, 0#u8), (0#u64, 1#u8),
      (0#u64, 2#u8), (0#u64, 3#u8), (0#u64, 4#u8), (0#u64, 5#u8), (0#u64, 6#u8)
      ])

/-- [frazil_large::keygen::wires]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.wires (p : profile.Profile) : Result Std.Usize := do
  let i ← lift (UScalar.cast_fromBool .Usize p.absent)
  let i1 ← 3#usize * i
  let step ← 1#usize + i1
  let i2 ← profile.Profile.values p
  let i3 ← core.num.Usize.div_ceil profile.BOTH i2
  let i4 ← core.num.Usize.div_ceil i3 step
  i4 * step

/-- [frazil_large::keygen::linear]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.linear
  (w : large_engine.program.Wire) : Result large_engine.program.Form := do
  let f ← large_engine.program.Form.Insts.CoreDefaultDefault.default
  ok { f with linear := (some w) }

/-- [frazil_large::keygen::lasting]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.lasting
  (c : batch.Builder) (p : profile.Profile)
  (packed : large_engine.program.Wire) (equal : large_engine.program.Wire) :
  Result (large_engine.program.Wire × batch.Builder)
  := do
  if p.absent
  then
    let f ← keygen.linear packed
    let (rows, p1) ←
      large_engine.program.Program.keep_values c f large_engine.program.To.Rows
    let i ← profile.BOTH / 4#usize
    let (equal1, p2) ← large_engine.program.Program.part p1 rows 0#usize i
    ok (equal1, p2)
  else ok (equal, c)

/-- [frazil_large::keygen::turned]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.turned
  (c : batch.Builder) (p : profile.Profile) (picks : large_engine.program.Wire)
  (key1 : large_engine.program.Wire) :
  Result (large_engine.program.Wire × batch.Builder)
  := do
  if p.absent
  then
    let i ← Array.index_usize profile.PLACES 0#usize
    let (first, p1) ← large_engine.program.Program.part c key1 0#usize i
    let f ← keygen.linear first
    let (w, p2) ←
      large_engine.program.Program.keep_values p1 f
        (large_engine.program.To.Same large_engine.program.Shape.OnePlain)
    ok (w, p2)
  else batch.Builder.turns c p picks key1

/-- [frazil_large::keygen::first]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.first_loop0.body
  (whole : large_engine.program.Wire) (iter : core.ops.range.Range Std.Usize)
  (p : large_engine.program.Program)
  (squares : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    large_engine.program.Program × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire))) (large_engine.program.Program × (alloc.vec.Vec
    (large_engine.program.Wire × large_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, squares))
  | some i =>
    let (one, p1) ← large_engine.program.Program.part p whole i 1#usize
    let squares1 ← alloc.vec.Vec.push squares (one, one)
    ok (cont (iter1, p1, squares1))

/-- [frazil_large::keygen::first]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.first_loop0
  (iter : core.ops.range.Range Std.Usize) (p : large_engine.program.Program)
  (whole : large_engine.program.Wire)
  (squares : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) :
  Result (large_engine.program.Program × (alloc.vec.Vec
    (large_engine.program.Wire × large_engine.program.Wire)))
  := do
  loop
    (fun (iter1, p1, squares1) => keygen.first_loop0.body whole iter1 p1
      squares1)
    (iter, p, squares)

/-- [frazil_large::keygen::first]: loop body 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.first_loop1.body
  (iter : core.ops.range.Range Std.Usize) (c : batch.Builder)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) (bits : alloc.vec.Vec large_engine.program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Builder ×
    (alloc.vec.Vec (large_engine.program.Wire × large_engine.program.Wire)) ×
    (alloc.vec.Vec large_engine.program.Wire)) (batch.Builder × (alloc.vec.Vec
    (large_engine.program.Wire × large_engine.program.Wire)) × (alloc.vec.Vec
    large_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, products, bits))
  | some i =>
    let i1 ← 64#usize - i
    let (lift1, p) ←
      large_engine.program.Program.lift c large_engine.base.Ring.Wide i1 none
        1#usize
    let i2 ← 1#u64 <<< i
    let (p1, c1) ← batch.Builder.weighed p lift1 i2
    let products1 ← alloc.vec.Vec.push products p1
    let bits1 ← alloc.vec.Vec.push bits lift1.bit
    ok (cont (iter1, c1, products1, bits1))

/-- [frazil_large::keygen::first]: loop 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.first_loop1
  (iter : core.ops.range.Range Std.Usize) (c : batch.Builder)
  (products : alloc.vec.Vec (large_engine.program.Wire ×
  large_engine.program.Wire)) (bits : alloc.vec.Vec large_engine.program.Wire)
  :
  Result (batch.Builder × (alloc.vec.Vec (large_engine.program.Wire ×
    large_engine.program.Wire)) × (alloc.vec.Vec large_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, products1, bits1) => keygen.first_loop1.body iter1 c1
      products1 bits1)
    (iter, c, products, bits)

/-- [frazil_large::keygen::first]: loop body 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.first_loop2.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : large_engine.program.Program)
  (masks : alloc.vec.Vec large_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    large_engine.program.Program × (alloc.vec.Vec large_engine.program.Wire))
    (large_engine.program.Program × (alloc.vec.Vec large_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, masks))
  | some _ =>
    let (w, p1) ←
      large_engine.program.Program.chosen p large_engine.base.Ring.Q
        large_engine.program.Shape.Lanes count 1#usize
    let masks1 ← alloc.vec.Vec.push masks w
    ok (cont (iter1, p1, masks1))

/-- [frazil_large::keygen::first]: loop 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.first_loop2
  (iter : core.ops.range.Range Std.Usize) (p : large_engine.program.Program)
  (count : Std.Usize) (masks : alloc.vec.Vec large_engine.program.Wire) :
  Result (large_engine.program.Program × (alloc.vec.Vec
    large_engine.program.Wire))
  := do
  loop
    (fun (iter1, p1, masks1) => keygen.first_loop2.body count iter1 p1 masks1)
    (iter, p, masks)

/-- [frazil_large::keygen::first]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.first
  (p : profile.Profile) :
  Result (core.result.Result (keygen.First × large_engine.program.Plan)
    seed_engine.Abort)
  := do
  let p1 ← large_engine.program.Program.new p.terms
  let count ← keygen.wires p
  let a ← keygen.NINE
  let s ← lift (Array.to_slice a)
  let v ← alloc.slice.Slice.to_vec (BuiltinClone (Std.U64 × Std.U8)) s
  let (fair, c) ← batch.Builder.bits p1 44#usize count
  let v1 ← frazil.tables.digits 4#usize
  let s1 := alloc.vec.Vec.deref v1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      large_engine.program.Wire) fair { «end» := 4#usize }
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      large_engine.program.Wire) fair { start := 4#usize }
  let (sums, c1) ←
    frazil.tables.alias batch.Builder.Insts.FrazilTablesGatesWire c
      { bits := 40#usize, cells := v } s1 s2 s3
  let (c2, products) ←
    batch.Builder.lift c1 (large_engine.base.Ring.Wide, 0#usize, count) sums
      none (alloc.vec.Vec.new (large_engine.program.Wire ×
      large_engine.program.Wire))
  let (packed, c3) ←
    batch.Builder.Insts.FrazilTablesGatesWire.keep c2 products none
  let f ← keygen.linear packed
  let (all, p2) ←
    large_engine.program.Program.keep_values c3 f large_engine.program.To.Equal
  let (equal, p3) ←
    large_engine.program.Program.part p2 all 0#usize profile.BOTH
  let (stored, c4) ← keygen.lasting p3 p packed equal
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ (equal, 1#u64) ]))
  let i ← core.num.U64.wrapping_neg 4#u64
  let (s5, p4) ← large_engine.program.Program.sum c4 s4 i
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let (s11, p5) ← large_engine.program.Program.part p4 s5 0#usize i1
  let i2 ← Array.index_usize profile.PLACES 0#usize
  let i3 ← Array.index_usize profile.PLACES 1#usize
  let (s21, p6) ← large_engine.program.Program.part p5 s5 i2 i3
  let s6 ← lift (Array.to_slice (Array.make 1#usize [ (s21, 12#u64) ]))
  let (twelve, p7) ← large_engine.program.Program.sum p6 s6 0#u64
  let s7 ← lift (Array.to_slice (Array.make 2#usize [ s11, twelve ]))
  let (w, p8) ← large_engine.program.Program.join p7 s7
  let f1 ← large_engine.program.Form.Insts.CoreDefaultDefault.default
  let (whole, p9) ←
    large_engine.program.Program.keep_values p8
      {
        f1
          with
          star :=
            (some { x := w, s := s5, period := 256#usize, runs := 11#usize })
      } (large_engine.program.To.Same large_engine.program.Shape.Equal)
  let (held, p10) ←
    large_engine.program.Program.part p9 whole 0#usize profile.GAMMA
  let (p11, squares) ←
    keygen.first_loop0 { start := 1#usize, «end» := profile.GAMMA } p10 whole
      (alloc.vec.Vec.new (large_engine.program.Wire ×
      large_engine.program.Wire))
  let f2 ← keygen.linear held
  let (gamma, p12) ←
    large_engine.program.Program.keep_values p11 f2
      (large_engine.program.To.Same large_engine.program.Shape.OnePlain)
  let f3 ← large_engine.program.Form.Insts.CoreDefaultDefault.default
  let (spread, p13) ←
    large_engine.program.Program.keep_values p12
      { f3 with products := squares } (large_engine.program.To.Same
      large_engine.program.Shape.OnePlain)
  let (c5, products1, bits) ←
    keygen.first_loop1 { start := 0#usize, «end» := 64#usize } p13
      (alloc.vec.Vec.new (large_engine.program.Wire ×
      large_engine.program.Wire)) (alloc.vec.Vec.new large_engine.program.Wire)
  let f4 ← large_engine.program.Form.Insts.CoreDefaultDefault.default
  let (rho, p14) ←
    large_engine.program.Program.keep_values c5
      { f4 with products := products1 } large_engine.program.To.Slots
  let (w1, p15) ←
    large_engine.program.Program.chosen p14 large_engine.base.Ring.Wide
      large_engine.program.Shape.Lanes count 1#usize
  let (w2, p16) ←
    large_engine.program.Program.chosen p15 large_engine.base.Ring.Wide
      large_engine.program.Shape.Equal keygen.TESTS 1#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ w1, w2 ] : Array
      large_engine.program.Wire 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (p17, masks) ←
    keygen.first_loop2 { start := 0#usize, «end» := 4#usize } p16 count ret
  let (w3, p18) ←
    large_engine.program.Program.chosen p17 large_engine.base.Ring.Q
      large_engine.program.Shape.Equal keygen.TESTS 1#usize
  let masks1 ← alloc.vec.Vec.push masks w3
  let (seed, p19) ←
    large_engine.program.Program.source p18 large_engine.base.Ring.Bit
      large_engine.program.Shape.OneWhole profile.WHOLE
  let r ← large_engine.program.Program.finish p19
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok
      ({ packed, equal, stored, gamma, spread, rho, bits, masks := masks1, seed
       }, val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.First × large_engine.program.Plan) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [frazil_large::keygen::second]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.second_loop.body
  (c : batch.Builder) (under : large_engine.program.Wire)
  (same : large_engine.program.Wire) (half : Std.Usize) :
  Result (ControlFlow (batch.Builder × large_engine.program.Wire ×
    large_engine.program.Wire × Std.Usize) (batch.Builder ×
    large_engine.program.Wire))
  := do
  if half > 1#usize
  then
    let (low, p) ← large_engine.program.Program.part c under 0#usize half
    let (high, p1) ← large_engine.program.Program.part p under half half
    let (equal, p2) ← large_engine.program.Program.part p1 same half half
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (equal, low) ] : Array
        (large_engine.program.Wire × large_engine.program.Wire) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (under1, c1) ←
      batch.Builder.Insts.FrazilTablesGatesWire.keep p2 ret (some high)
    let (c2, same1) ←
      if half > 2#usize
      then
        do
        let (low1, p3) ← large_engine.program.Program.part c1 same 0#usize half
        let y1 ←
          lift (Std.Array.to_slice (Array.make 1#usize [ (equal, low1) ] :
            Array (large_engine.program.Wire × large_engine.program.Wire)
            1#usize))
        let ret1 := alloc.slice.Slice.into_vec y1
        let (same2, c3) ←
          batch.Builder.Insts.FrazilTablesGatesWire.keep p3 ret1 none
        ok (c3, same2)
      else ok (c1, same)
    let half1 ← half / 2#usize
    ok (cont (c2, under1, same1, half1))
  else ok (done (c, under))

/-- [frazil_large::keygen::second]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.second_loop
  (c : batch.Builder) (under : large_engine.program.Wire)
  (same : large_engine.program.Wire) (half : Std.Usize) :
  Result (batch.Builder × large_engine.program.Wire)
  := do
  loop
    (fun (c1, under1, same1, half1) => keygen.second_loop.body c1 under1 same1
      half1)
    (c, under, same, half)

/-- [frazil_large::keygen::second]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.second
  (p : profile.Profile) :
  Result (core.result.Result ((Array large_engine.program.Wire 3#usize) ×
    large_engine.program.Plan) seed_engine.Abort)
  := do
  let p1 ← large_engine.program.Program.new p.terms
  let turns ← profile.Profile.turns p
  let i ← keygen.wires p
  let i1 ← 4#usize * i
  let (gap, p2) ←
    large_engine.program.Program.given p1 large_engine.base.Ring.Q
      large_engine.program.Shape.Lanes i1
  let (picks, p3) ←
    large_engine.program.Program.given p2 large_engine.base.Ring.Q
      large_engine.program.Shape.Lanes turns
  let (x, p4) ←
    large_engine.program.Program.given p3 large_engine.base.Ring.Bit
      large_engine.program.Shape.Lanes 128#usize
  let (y, p5) ←
    large_engine.program.Program.given p4 large_engine.base.Ring.Bit
      large_engine.program.Shape.Lanes 128#usize
  let f ← keygen.linear gap
  let (key1, p6) ←
    large_engine.program.Program.keep_values p5 f large_engine.program.To.Equal
  let (turned, c) ← keygen.turned p6 p picks key1
  let s ← lift (Array.to_slice (Array.make 1#usize [ x ]))
  let (other, c1) ← batch.Builder.Insts.FrazilTablesGatesWire.sum c s true
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ (y, other) ] : Array
      (large_engine.program.Wire × large_engine.program.Wire) 1#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let (under, c2) ← batch.Builder.Insts.FrazilTablesGatesWire.keep c1 ret none
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ x, y ]))
  let (same, c3) ← batch.Builder.Insts.FrazilTablesGatesWire.sum c2 s1 true
  let (c4, under1) ← keygen.second_loop c3 under same 64#usize
  let r ← large_engine.program.Program.finish c4
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok (Array.make 3#usize [ key1, turned, under1 ],
      val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array large_engine.program.Wire 3#usize) × large_engine.program.Plan)
      (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_large::keygen::parts]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.parts
  (p : profile.Profile) (number : Std.Usize) :
  Result (alloc.vec.Vec large_engine.list.Part)
  := do
  let d ← large_engine.points.Terms.degree p.terms
  match number.val with
  | 1 =>
    let i ← keygen.wires p
    let y ←
      lift (Std.Array.to_slice
        (Array.make 2#usize [
           { ring := large_engine.base.Ring.Wide, count := i, degree := d },
           {
             ring := large_engine.base.Ring.Wide,
             count := 1#usize,
             degree := p.terms.f
           }
           ] : Array large_engine.list.Part 2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 2 =>
    let y ←
      lift (Std.Array.to_slice
        (Array.make 3#usize [
           { ring := large_engine.base.Ring.Bit, count := 1#usize, degree := d
           },
           {
             ring := large_engine.base.Ring.Wide,
             count := keygen.TESTS,
             degree := d
           },
           {
             ring := large_engine.base.Ring.Q,
             count := keygen.TESTS,
             degree := d
           }
           ] : Array large_engine.list.Part 3#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 3 =>
    let y ←
      lift (Std.Array.to_slice
        (Array.make 1#usize [
           {
             ring := large_engine.base.Ring.Bit,
             count := profile.WHOLE,
             degree := p.terms.f
           }
           ] : Array large_engine.list.Part 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | _ =>
    let i ← Array.index_usize profile.PLACES 1#usize
    let i1 ← core.num.Usize.div_ceil i p.terms.slots
    let i2 ← d + p.terms.slots
    let i3 ← i2 - 1#usize
    let y ←
      lift (Std.Array.to_slice
        (Array.make 1#usize [
           { ring := large_engine.base.Ring.Q, count := i1, degree := i3 }
           ] : Array large_engine.list.Part 1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [frazil_large::keygen::view]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.view
  {B : Type} {Clause0_Clause0_Word : Type} (large_enginebaseHeldInst :
  large_engine.base.Held B Clause0_Clause0_Word) (x : large_engine.base.Data) :
  Result (core.result.Result (large_engine.base.Planes B Clause0_Clause0_Word)
    seed_engine.Abort)
  := do
  let o ← large_enginebaseHeldInst.view x
  core.option.Option.ok_or o seed_engine.Abort.Order

/-- [frazil_large::keygen::enter]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.enter_loop0.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some s =>
    let a1 ←
      large_engine.points.Terms.slot large_enginebaseBaseInst
        { n := i, f := i1, slots := i2, base := i3, numbers := a } s
    let slots1 ← alloc.vec.Vec.push slots a1
    ok (cont (iter1, slots1))

/-- [frazil_large::keygen::enter]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.enter_loop0
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (a : Array Std.U8 256#usize)
  (slots : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, slots1) => keygen.enter_loop0.body large_enginebaseBaseInst i
      i1 i2 i3 a iter1 slots1)
    (iter, slots)

/-- [frazil_large::keygen::enter]: loop body 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.enter_loop1_loop0.body
  (i : Std.Usize) (v : Std.Usize) (column : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some c =>
    let i1 ← Array.index_usize column c
    let i2 ← c * i
    let i3 ← i2 + v
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i3
    let v2 := index_mut_back i1
    ok (cont (iter1, v2))

/-- [frazil_large::keygen::enter]: loop 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.enter_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : Std.Usize) (column : Array Std.U64 8#usize)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v2) => keygen.enter_loop1_loop0.body i v1 column iter1 v2)
    (iter, v)

/-- [frazil_large::keygen::enter]: loop body 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.enter_loop1.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (lanes : Std.Usize)
  (weights : alloc.vec.Vec (Array Std.U64 8#usize)) (i : Std.Usize)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some v1 =>
    let i2 ← v1 / lanes
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        8#usize)) weights i2
    let i3 ← v1 % lanes
    let a1 ← large_engine.points.lane_in large_enginebaseBaseInst i3
    let column ← large_engine.points.mul large_enginebaseBaseInst a a1
    let v2 ←
      keygen.enter_loop1_loop0 { start := 0#usize, «end» := i } i1 v v1 column
    ok (cont (iter1, v2))

/-- [frazil_large::keygen::enter]: loop 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.enter_loop1
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize) (lanes : Std.Usize)
  (weights : alloc.vec.Vec (Array Std.U64 8#usize)) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => keygen.enter_loop1.body large_enginebaseBaseInst lanes
      weights i i1 iter1 v1)
    (iter, v)

/-- [frazil_large::keygen::enter]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.enter
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word) (terms : large_engine.points.Terms)
  (me : Std.Usize) :
  Result large_engine.base.Matrix
  := do
  let r ← large_enginebaseBaseInst.RING
  let lanes ← large_engine.base.Ring.lanes r
  let slots := alloc.vec.Vec.with_capacity (Array Std.U64 8#usize) terms.slots
  let slots1 ←
    keygen.enter_loop0 large_enginebaseBaseInst
      { start := 0#usize, «end» := terms.slots } terms.n terms.f terms.slots
      terms.base terms.numbers slots
  let s := alloc.vec.Vec.deref slots1
  let a ← large_engine.points.Terms.point large_enginebaseBaseInst terms me
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ a ]))
  let weights ← large_engine.points.lagrange large_enginebaseBaseInst s s1
  let r1 ← large_enginebaseBaseInst.RING
  let i ← large_engine.base.Ring.planes r1
  let i1 ← lanes * terms.slots
  let out ← large_engine.base.Matrix.new i i1
  let v ←
    keygen.enter_loop1 large_enginebaseBaseInst
      { start := 0#usize, «end» := out.cols } lanes weights out.rows 
      out.cols out.at
  ok { out with «at» := v }

/-- [frazil_large::keygen::value]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.value_loop.body
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (slots : large_engine.base.Planes B Clause0_Word) (v : Std.Usize)
  (t : Std.Usize) (row : Array Std.U64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize row c
    let i1 ← v / 4#usize
    let i2 ← 8#usize * i1
    let i3 ← i2 + c
    let s ← large_engine.base.Planes.plane large_enginebaseBaseInst slots i3
    let i4 ← large_enginebaseBaseInst.get s t
    let i5 ← large_enginebaseBaseInst.mul i i4
    let out1 ← large_enginebaseBaseInst.add out i5
    ok (cont (iter1, out1))

/-- [frazil_large::keygen::value]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.value_loop
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (iter : core.ops.range.Range Std.Usize)
  (slots : large_engine.base.Planes B Clause0_Word) (v : Std.Usize)
  (t : Std.Usize) (row : Array Std.U64 8#usize) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => keygen.value_loop.body large_enginebaseBaseInst slots
      v t row iter1 out1)
    (iter, out)

/-- [frazil_large::keygen::value]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.value
  {B : Type} {Clause0_Word : Type} (large_enginebaseBaseInst :
  large_engine.base.Base B Clause0_Word)
  (slots : large_engine.base.Planes B Clause0_Word) (v : Std.Usize)
  (t : Std.Usize) :
  Result Std.U64
  := do
  let i ← v % 4#usize
  let row ← large_engine.points.lane_out large_enginebaseBaseInst i
  keygen.value_loop large_enginebaseBaseInst
    { start := 0#usize, «end» := 8#usize } slots v t row 0#u64

/-- [frazil_large::keygen::after]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.after_loop.body
  (slots : Slice large_engine.base.Data)
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let d ← Slice.index_usize slots i
    let bytes1 ← large_engine.list.put d bytes
    ok (cont (iter1, bytes1))

/-- [frazil_large::keygen::after]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.after_loop
  (iter : core.ops.range.Range Std.Usize)
  (slots : Slice large_engine.base.Data) (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => keygen.after_loop.body slots iter1 bytes1)
    (iter, bytes)

/-- [frazil_large::keygen::after]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.after
  (view1 : Array Std.U8 64#usize) (number : Std.Usize)
  (slots : Slice large_engine.base.Data) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len slots
  let bytes ←
    keygen.after_loop { start := 0#usize, «end» := i } slots (alloc.vec.Vec.new
      Std.U8)
  let s ← lift (Array.to_slice view1)
  let i1 ← lift (UScalar.cast .U8 number)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s2 := alloc.vec.Vec.deref bytes
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-large/keygen") s3

/-- [frazil_large::keygen::stand_in]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.stand_in
  (p : profile.Profile) : Result (Array Std.U8 64#usize) := do
  let a ← profile.Profile.encode p
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  seed_engine.hash.digest (Rust.toStr "frazil-large/profile") s1

/-- [frazil_large::keygen::seed_of]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.seed_of_loop.body
  (slots : large_engine.base.Planes large_engine.base.Bit Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← 4#usize * c
    let i1 ← 4#usize * c
    let i2 ← i1 + 4#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i, «end» := i2 }
    let s1 ←
      large_engine.base.Planes.plane
        large_engine.base.Bit.Insts.Large_engineBaseBaseU64 slots c
    let i3 ← Slice.index_usize s1 0#usize
    let a ← lift (core.num.U64.to_le_bytes i3)
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := 4#usize }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s2
    let out1 := index_mut_back s3
    ok (cont (iter1, out1))

/-- [frazil_large::keygen::seed_of]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.seed_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (slots : large_engine.base.Planes large_engine.base.Bit Std.U64)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.seed_of_loop.body slots iter1 out1)
    (iter, out)

/-- [frazil_large::keygen::seed_of]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.seed_of
  (slots : large_engine.base.Planes large_engine.base.Bit Std.U64) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  keygen.seed_of_loop { start := 0#usize, «end» := 8#usize } slots out

/-- [frazil_large::keygen::group]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.group_loop.body
  (p : profile.Profile)
  (slots : large_engine.base.Planes large_engine.base.Q Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (profile.Profile × (Array (Array Std.U32 256#usize)
    6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, t))
  | some i =>
    let i1 ← i % p.terms.slots
    let s ←
      large_engine.base.Planes.plane
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 slots i1
    let i2 ← i / p.terms.slots
    let i3 ← Slice.index_usize s i2
    let i4 ← i / 256#usize
    let i5 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize t i4
    let a1 ← Array.update a i5 i3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [frazil_large::keygen::group]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.group_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (slots : large_engine.base.Planes large_engine.base.Q Std.U32)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (profile.Profile × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, t1) => keygen.group_loop.body p slots iter1 t1)
    (iter, t)

/-- [frazil_large::keygen::group]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.group
  (p : profile.Profile) (setup : Array Std.U8 64#usize)
  (view1 : Array Std.U8 64#usize) (rho : Array Std.U8 32#usize)
  (last : Slice large_engine.base.Data) :
  Result (core.result.Result key.Group seed_engine.Abort)
  := do
  let d ← Slice.index_usize last 0#usize
  let r ← keygen.view large_engine.base.Q.Insts.Large_engineBaseHeldU32 d
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 256#usize 0#u32
    let t := Array.repeat 6#usize a
    let i ← Array.index_usize profile.PLACES 1#usize
    let (p1, t1) ← keygen.group_loop { start := 0#usize, «end» := i } p val t
    let a1 ← keygen.after view1 5#usize last
    let o ← key.Group.new p1 (Array.make 2#usize [ setup, a1 ]) rho t1
    core.option.Option.ok_or o seed_engine.Abort.Test
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Group (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil_large::keygen::chosen]: loop body 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.chosen_loop0_loop0.body
  (count : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (lane : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lane)
  | some i2 =>
    let i3 ← i2 / count
    let i4 ← 4#usize * i3
    let i5 ← i4 + b
    let s ←
      large_engine.base.Planes.plane
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64
        { planes := i, count := i1, data := v } i5
    let i6 ← i2 % count
    let i7 ← Slice.index_usize s i6
    let i8 ← seed_engine.fq.reduce_word i7
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        lane.data i2
    let v1 := index_mut_back i8
    ok (cont (iter1, { lane with data := v1 }))

/-- [frazil_large::keygen::chosen]: loop 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.chosen_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U64) (b : Std.Usize)
  (lane : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  loop
    (fun (iter1, lane1) => keygen.chosen_loop0_loop0.body count i i1 v b iter1
      lane1)
    (iter, lane)

/-- [frazil_large::keygen::chosen]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.chosen_loop0.body
  (p : profile.Profile) (count : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec large_engine.base.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    large_engine.base.Data)) (alloc.vec.Vec large_engine.base.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let lane ←
      large_engine.base.Planes.new
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 p.terms.slots count
    let i2 ← p.terms.slots * count
    let lane1 ←
      keygen.chosen_loop0_loop0 { start := 0#usize, «end» := i2 } count i i1 v
        b lane
    let out1 ← alloc.vec.Vec.push out (large_engine.base.Data.Q lane1)
    ok (cont (iter1, out1))

/-- [frazil_large::keygen::chosen]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.chosen_loop0
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (out : alloc.vec.Vec large_engine.base.Data) :
  Result (alloc.vec.Vec large_engine.base.Data)
  := do
  loop
    (fun (iter1, out1) => keygen.chosen_loop0.body p count i i1 v iter1 out1)
    (iter, out)

/-- [frazil_large::keygen::chosen]: loop body 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.chosen_loop1.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (last : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done last)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v k
    let i1 ← seed_engine.fq.reduce_word i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        last.data k
    let v1 := index_mut_back i1
    ok (cont (iter1, { last with data := v1 }))

/-- [frazil_large::keygen::chosen]: loop 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.chosen_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (last : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  loop
    (fun (iter1, last1) => keygen.chosen_loop1.body v iter1 last1)
    (iter, last)

/-- [frazil_large::keygen::chosen]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.chosen
  (p : profile.Profile) (fresh : Array Std.U8 64#usize) (stored : Slice Std.U8)
  (request : Slice Std.U8) :
  Result (alloc.vec.Vec large_engine.base.Data)
  := do
  let count ← keygen.wires p
  let s ← lift (Array.to_slice fresh)
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ s, stored, request ]))
  let s2 ← seed_engine.hash.oracle (Rust.toStr "frazil-large/masks") s1
  let i ← 4#usize * p.terms.slots
  let r ←
    large_engine.base.Planes.new
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 i count
  let m ←
    large_engine.base.Planes.new
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 1#usize keygen.TESTS
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut r.data)
  let i1 ← 4#usize * p.terms.slots
  let i2 ← i1 * count
  let i3 ← Array.index_usize keygen.MASKS 0#usize
  let (s4, s5) ←
    large_engine.base.Wide.Insts.Large_engineBaseBaseU64.draw s2 s3 i2 i3
  let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut m.data)
  let i4 ← Array.index_usize keygen.MASKS 1#usize
  let (_, s7) ←
    large_engine.base.Wide.Insts.Large_engineBaseBaseU64.draw s4 s6
      keygen.TESTS i4
  let out := alloc.vec.Vec.with_capacity large_engine.base.Data 7#usize
  let last ←
    large_engine.base.Planes.new
      large_engine.base.Q.Insts.Large_engineBaseBaseU32 1#usize keygen.TESTS
  let v := deref_mut_back s5
  let p1 ←
    large_engine.base.Planes.Insts.CoreCloneClone.clone
      large_engine.base.Wide.Insts.CoreCloneClone
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 core.clone.CloneU64
      { r with data := v }
  let out1 ← alloc.vec.Vec.push out (large_engine.base.Data.Wide p1)
  let v1 := deref_mut_back1 s7
  let p2 ←
    large_engine.base.Planes.Insts.CoreCloneClone.clone
      large_engine.base.Wide.Insts.CoreCloneClone
      large_engine.base.Wide.Insts.Large_engineBaseBaseU64 core.clone.CloneU64
      { m with data := v1 }
  let out2 ← alloc.vec.Vec.push out1 (large_engine.base.Data.Wide p2)
  let out3 ←
    keygen.chosen_loop0 p { start := 0#usize, «end» := 4#usize } count 
      r.planes r.count v out2
  let last1 ←
    keygen.chosen_loop1 { start := 0#usize, «end» := keygen.TESTS } v1 last
  alloc.vec.Vec.push out3 (large_engine.base.Data.Q last1)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::new]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.new
  (p : profile.Profile) (kems : Slice (alloc.vec.Vec Std.U8))
  (keys : large_engine.keys.Keys) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let b ← profile.Profile.valid p
  if b
  then
    let b1 ← profile.Profile.fits p keys
    if b1
    then
      let b2 ← key.listed keys kems
      if b2
      then
        let a ← keygen.stand_in p
        let salt ← large_engine.keys.Salt.draw keys a fresh
        let a1 ← large_engine.keys.Salt.impl.bytes salt
        let s ← lift (Array.to_slice a1)
        let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let z ← key.keys_digest keys
        let a2 := Array.repeat 64#usize 0#u8
        let a3 := Array.repeat 2#usize 0#u64
        let a4 := Array.repeat 32#usize 0#u8
        ok (core.result.Result.Ok
          ({
             profile := p,
             caps := key.CAPS,
             without := 0#u64,
             keys := z,
             stage := (keygen.Stage.Salted salt),
             kept := none,
             view := a2,
             own := (alloc.vec.Vec.new large_engine.base.Data),
             shown := a3,
             rho := a4
           }, out))
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::waits_for_end]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.waits_for_end (self : keygen.Keygen) : Result Bool := do
  match self.stage with
  | keygen.Stage.Salted _ => ok false
  | keygen.Stage.First _ _ => ok false
  | keygen.Stage.Opened _ => ok false
  | keygen.Stage.Second _ _ => ok false
  | keygen.Stage.Listed i => match i.val with
                             | 4 => ok true
                             | _ => ok false
  | keygen.Stage.Ended => ok false

/-- [frazil_large::keygen::by_slot]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.by_slot_loop.body
  (slots : Std.Usize) (t : Array (Array Std.U32 256#usize) 6#usize)
  (s2 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let a ← Array.index_usize t i1
    let i3 ← Array.index_usize a i2
    let i4 ← Slice.index_usize s2 i
    let i5 ← mldsa.ring.add i3 i4
    let i6 ← i % slots
    let (s, plane_mut_back) ←
      large_engine.base.Planes.plane_mut
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 out i6
    let i7 ← i / slots
    let s1 ← Slice.update s i7 i5
    let p := plane_mut_back s1
    ok (cont (iter1, p))

/-- [frazil_large::keygen::by_slot]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.by_slot_loop
  (iter : core.ops.range.Range Std.Usize) (slots : Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) (s2 : Slice Std.U32)
  (out : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.by_slot_loop.body slots t s2 iter1 out1)
    (iter, out)

/-- [frazil_large::keygen::by_slot]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.by_slot
  (slots : Std.Usize) (t : Array (Array Std.U32 256#usize) 6#usize)
  (s2 : Slice Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  let i ← Array.index_usize profile.PLACES 1#usize
  let i1 ← core.num.Usize.div_ceil i slots
  let out ←
    large_engine.base.Planes.new
      large_engine.base.Q.Insts.Large_engineBaseBaseU32 slots i1
  let i2 ← Array.index_usize profile.PLACES 1#usize
  keygen.by_slot_loop { start := 0#usize, «end» := i2 } slots t s2 out

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::public_key]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.public_key
  (self : keygen.Keygen) (me : Std.Usize)
  (slots : Slice large_engine.base.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen)
  := do
  let d ← Slice.index_usize slots 0#usize
  let r ← keygen.view large_engine.base.Bit.Insts.Large_engineBaseHeldU64 d
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← keygen.seed_of val
    let (a1, whole) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 a
    match self.kept with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Test,
        { self with rho := a })
    | some kept =>
      if whole
      then
        let a2 := Array.repeat 256#usize 0#u32
        let s1 := Array.repeat 5#usize a2
        let a3 := Array.repeat 256#usize 0#u32
        let t := Array.repeat 6#usize a3
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut s1)
        let (s2, as_flattened_mut_back) ←
          core.slice.SliceArray.as_flattened_mut s
        let i ← Array.index_usize profile.PLACES 0#usize
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U32) kept.key.data { «end» := i }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s2 s3
        let s5 := as_flattened_mut_back s4
        let s11 := to_slice_mut_back s5
        let s6 ← lift (Array.to_slice s11)
        let (s7, to_slice_mut_back1) ← lift (Array.to_slice_mut t)
        let s8 ← mldsa.ring.Matrix.times a1 s6 s7
        let t1 := to_slice_mut_back1 s8
        let i1 ← Array.index_usize profile.PLACES 0#usize
        let s9 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U32) kept.key.data { start := i1 }
        let each ← keygen.by_slot self.profile.terms.slots t1 s9
        let m ←
          keygen.enter large_engine.base.Q.Insts.Large_engineBaseBaseU32
            self.profile.terms me
        let p ←
          large_engine.base.Matrix.times
            large_engine.base.Q.Insts.Large_engineBaseBaseU32 m each
        let y ←
          lift (Std.Array.to_slice
            (Array.make 1#usize [ large_engine.base.Data.Q p ] : Array
            large_engine.base.Data 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) s11
        let _ ←
          Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
            256#usize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) t1
        ok (core.result.Result.Ok (), { self with own := ret, rho := a })
      else
        ok (core.result.Result.Err seed_engine.Abort.Test,
          { self with rho := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::judge]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.judge_loop0.body
  (a : Array Std.U64 2#usize) (a1 : Array Std.U64 2#usize)
  (verdict : large_engine.base.Planes large_engine.base.Bit Std.U64)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some b =>
    let i ←
      keygen.value large_engine.base.Bit.Insts.Large_engineBaseBaseU64 verdict
        b 0#usize
    let i1 ← Array.index_usize a1 b
    let i2 ← Array.index_usize a b
    let i3 ← lift (UScalar.cast_fromBool .U64 (i1 < i2))
    let i4 ← lift (i ^^^ i3)
    ok (cont (iter1, good && (i4 = 1#u64)))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::judge]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.judge_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 2#usize)
  (a1 : Array Std.U64 2#usize)
  (verdict : large_engine.base.Planes large_engine.base.Bit Std.U64)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => keygen.Keygen.judge_loop0.body a a1 verdict iter1
      good1)
    (iter, good)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::judge]: loop body 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.judge_loop1.body
  (wide : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (long : large_engine.base.Planes large_engine.base.Q Std.U32)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k =>
    let s ←
      large_engine.base.Planes.plane
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 wide 0#usize
    let i ← Slice.index_usize s k
    let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i2 ← i % i1
    let s1 ←
      large_engine.base.Planes.plane
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 long 0#usize
    let i3 ← Slice.index_usize s1 k
    let i4 ← lift (UScalar.cast .U64 i3)
    ok (cont (iter1, good && (i2 = i4)))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::judge]: loop 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.judge_loop1
  (iter : core.ops.range.Range Std.Usize)
  (wide : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (long : large_engine.base.Planes large_engine.base.Q Std.U32) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => keygen.Keygen.judge_loop1.body wide long iter1
      good1)
    (iter, good)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::judge]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.judge
  (self : keygen.Keygen) (slots : Slice large_engine.base.Data) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen)
  := do
  let d ← Slice.index_usize slots 0#usize
  let r ← keygen.view large_engine.base.Bit.Insts.Large_engineBaseHeldU64 d
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let d1 ← Slice.index_usize slots 1#usize
    let r1 ←
      keygen.view large_engine.base.Wide.Insts.Large_engineBaseHeldU64 d1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let d2 ← Slice.index_usize slots 2#usize
      let r2 ← keygen.view large_engine.base.Q.Insts.Large_engineBaseHeldU32 d2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        match self.kept with
        | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
        | some kept =>
          let good ←
            keygen.Keygen.judge_loop0 { start := 0#usize, «end» := 2#usize }
              self.caps self.shown val true
          let i ← rule.TIE
          let b ← rule.holds self.without i
          let i1 ← if b
                   then ok keygen.TESTS
                   else ok 0#usize
          let good1 ←
            keygen.Keygen.judge_loop1 { start := 0#usize, «end» := i1 } val1
              val2 good
          let p ←
            large_engine.base.Planes.Insts.CoreCloneClone.clone
              large_engine.base.Bit.Insts.CoreCloneClone
              large_engine.base.Bit.Insts.Large_engineBaseBaseU64
              core.clone.CloneU64 kept.seed
          let y ←
            lift (Std.Array.to_slice
              (Array.make 1#usize [ large_engine.base.Data.Bit p ] : Array
              large_engine.base.Data 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          if good1
          then ok (core.result.Result.Ok (), { self with own := ret })
          else
            ok (core.result.Result.Err seed_engine.Abort.Test,
              { self with own := ret })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::tests]: loop body 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.tests_loop0_loop0_loop0.body
  (weights : alloc.vec.Vec Std.U32) (plane : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize plane i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        weights i
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.U64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::tests]: loop 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.tests_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec Std.U32)
  (plane : Slice Std.U64) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => keygen.Keygen.tests_loop0_loop0_loop0.body weights
      plane iter1 sum1)
    (iter, sum)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::tests]: loop body 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.tests_loop0_loop0.body
  (p : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (weights : alloc.vec.Vec Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (wide : large_engine.base.Planes large_engine.base.Wide Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Wide Std.U64))
    (large_engine.base.Planes large_engine.base.Wide Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some c =>
    let plane ←
      large_engine.base.Planes.plane
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 p c
    let sum ←
      keygen.Keygen.tests_loop0_loop0_loop0
        { start := 0#usize, «end» := profile.BOTH } weights plane 0#u64
    let (s, plane_mut_back) ←
      large_engine.base.Planes.plane_mut
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 wide c
    let s1 ← large_engine.base.Wide.Insts.Large_engineBaseBaseU64.put s k sum
    let wide1 := plane_mut_back s1
    ok (cont (iter1, wide1))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::tests]: loop 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.tests_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (p : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (weights : alloc.vec.Vec Std.U32)
  (wide : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (k : Std.Usize) :
  Result (large_engine.base.Planes large_engine.base.Wide Std.U64)
  := do
  loop
    (fun (iter1, wide1) => keygen.Keygen.tests_loop0_loop0.body p weights k
      iter1 wide1)
    (iter, wide)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::tests]: loop body 3:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.tests_loop0_loop1.body
  (p : large_engine.base.Planes large_engine.base.Q Std.U32)
  (weights : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64)
    ((large_engine.base.Planes large_engine.base.Q Std.U32) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, sum))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        p.data i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 + 4#u64
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        weights i
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (core.num.U64.wrapping_mul i3 i5)
    let sum1 ← lift (core.num.U64.wrapping_add sum i6)
    ok (cont (iter1, sum1))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::tests]: loop 3:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.tests_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (p : large_engine.base.Planes large_engine.base.Q Std.U32)
  (weights : alloc.vec.Vec Std.U32) (sum : Std.U64) :
  Result ((large_engine.base.Planes large_engine.base.Q Std.U32) × Std.U64)
  := do
  loop
    (fun (iter1, sum1) => keygen.Keygen.tests_loop0_loop1.body p weights iter1
      sum1)
    (iter, sum)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::tests]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.tests_loop0.body
  (p : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (p1 : large_engine.base.Planes large_engine.base.Q Std.U32)
  (weights : alloc.vec.Vec Std.U32) (coins : mldsa.keccak.Stream)
  (wide : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (long : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32) × (alloc.vec.Vec
    Std.U32) × mldsa.keccak.Stream × (large_engine.base.Planes
    large_engine.base.Wide Std.U64) × (large_engine.base.Planes
    large_engine.base.Q Std.U32)) ((large_engine.base.Planes
    large_engine.base.Q Std.U32) × (large_engine.base.Planes
    large_engine.base.Wide Std.U64) × (large_engine.base.Planes
    large_engine.base.Q Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p1, wide, long))
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weights)
    let (coins1, s1) ← seed_engine.hash.residues coins s
    let weights1 := deref_mut_back s1
    let wide1 ←
      keygen.Keygen.tests_loop0_loop0 { start := 0#usize, «end» := 8#usize } p
        weights1 wide k
    let (p2, sum) ←
      keygen.Keygen.tests_loop0_loop1
        { start := 0#usize, «end» := profile.BOTH } p1 weights1 0#u64
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut long.data)
    let i ← seed_engine.fq.reduce_word sum
    let i1 ← lift (UScalar.cast .U64 i)
    let s3 ← large_engine.base.Q.Insts.Large_engineBaseBaseU32.put s2 k i1
    let v := deref_mut_back1 s3
    ok (cont (iter1, p2, weights1, coins1, wide1, { long with data := v }))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::tests]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.tests_loop0
  (iter : core.ops.range.Range Std.Usize)
  (p : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (p1 : large_engine.base.Planes large_engine.base.Q Std.U32)
  (weights : alloc.vec.Vec Std.U32) (coins : mldsa.keccak.Stream)
  (wide : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (long : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result ((large_engine.base.Planes large_engine.base.Q Std.U32) ×
    (large_engine.base.Planes large_engine.base.Wide Std.U64) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  loop
    (fun (iter1, p2, weights1, coins1, wide1, long1) =>
      keygen.Keygen.tests_loop0.body p iter1 p2 weights1 coins1 wide1 long1)
    (iter, p1, weights, coins, wide, long)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::tests]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.tests
  (self : keygen.Keygen) (run : large_engine.run.Run)
  (w : Array large_engine.program.Wire 3#usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen)
  := do
  match self.kept with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some kept =>
    let w1 ← Array.index_usize w 0#usize
    let r ←
      batch.points large_engine.base.Q.Insts.Large_engineBaseHeldU32 run w1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let p ←
        large_engine.base.Planes.part
          large_engine.base.Q.Insts.Large_engineBaseBaseU32 val 0#usize
          profile.BOTH
      let w2 ← Array.index_usize w 1#usize
      let r1 ←
        batch.points large_engine.base.Q.Insts.Large_engineBaseHeldU32 run w2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let w3 ← Array.index_usize w 2#usize
        let r2 ←
          batch.points large_engine.base.Bit.Insts.Large_engineBaseHeldU64 run
            w3
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let weights ←
            alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.BOTH
          let verdict ←
            large_engine.base.Planes.part
              large_engine.base.Bit.Insts.Large_engineBaseBaseU64 val2 0#usize
              1#usize
          let p1 ←
            large_engine.base.Planes.part
              large_engine.base.Bit.Insts.Large_engineBaseBaseU64 val2 1#usize
              1#usize
          let verdict1 ←
            large_engine.base.Planes.add_scaled
              large_engine.base.Bit.Insts.Large_engineBaseBaseU64 verdict p1
              1#u64
          let r3 ← large_engine.run.Run.digest run
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let s ←
              lift (Array.to_slice (Std.Array.empty large_engine.base.Data))
            let a ← keygen.after val3 2#usize s
            let s1 ← lift (Array.to_slice a)
            let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
            let coins ←
              seed_engine.hash.oracle (Rust.toStr "frazil-large/weights") s2
            let wide ←
              large_engine.base.Planes.Insts.CoreCloneClone.clone
                large_engine.base.Wide.Insts.CoreCloneClone
                large_engine.base.Wide.Insts.Large_engineBaseBaseU64
                core.clone.CloneU64 kept.tests
            let p2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (large_engine.base.Planes large_engine.base.Q Std.U32))
                kept.masks 4#usize
            let long ←
              large_engine.base.Planes.Insts.CoreCloneClone.clone
                large_engine.base.Q.Insts.CoreCloneClone
                large_engine.base.Q.Insts.Large_engineBaseBaseU32
                core.clone.CloneU32 p2
            let (p3, wide1, long1) ←
              keygen.Keygen.tests_loop0
                { start := 0#usize, «end» := keygen.TESTS } kept.equal p
                weights coins wide long
            let y ←
              lift (Std.Array.to_slice
                (Array.make 3#usize [
                   large_engine.base.Data.Bit verdict1,
                   large_engine.base.Data.Wide wide1, large_engine.base.Data.Q
                   long1
                   ] : Array large_engine.base.Data 3#usize))
            let ret := alloc.slice.Slice.into_vec y
            ok (core.result.Result.Ok (),
              {
                self
                  with
                  kept := (some { kept with key := p3, turns := val1 }),
                  view := a,
                  own := ret
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame seed_engine.Abort) residual
            ok (r4,
              { self with kept := (some { kept with key := p, turns := val1 })
              })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame seed_engine.Abort) residual
          ok (r3,
            { self with kept := (some { kept with key := p, turns := val1 }) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self)

/-- [frazil_large::keygen::place]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.place (i : Std.Usize) : Result Std.Usize := do
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← i1 >>> 1#i32
  let i3 ← core.num.U8.reverse_bits i2
  let i4 ← i3 >>> 2#i32
  ok (UScalar.cast .Usize i4)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.given_loop0.body
  («open» : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← i / count
    let i2 ← i % count
    let i3 ←
      keygen.value large_engine.base.Wide.Insts.Large_engineBaseBaseU64 «open»
        i1 i2
    let i4 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let e ← i3 % i4
    let i5 ← lift (UScalar.cast .U32 e)
    let i6 ← mldsa.ring.sub i5 4#u32
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values.data i
    let v := index_mut_back i6
    ok (cont (iter1, { values with data := v }))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.given_loop0
  (iter : core.ops.range.Range Std.Usize)
  («open» : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (count : Std.Usize)
  (values : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  loop
    (fun (iter1, values1) => keygen.Keygen.given_loop0.body «open» count iter1
      values1)
    (iter, values)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop body 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.given_loop1.body
  (kept : keygen.Kept) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (gap : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32)) (keygen.Kept ×
    (large_engine.base.Planes large_engine.base.Q Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (kept, gap))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        gap.data i
    let i2 ← i / count
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (large_engine.base.Planes large_engine.base.Q Std.U32)) kept.masks i2
    let i3 ← i % count
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        p.data i3
    let i5 ← mldsa.ring.sub i1 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        gap.data i
    let v := index_mut_back i5
    ok (cont (iter1, { gap with data := v }))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.given_loop1
  (iter : core.ops.range.Range Std.Usize) (kept : keygen.Kept)
  (count : Std.Usize)
  (gap : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (keygen.Kept × (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  loop
    (fun (iter1, gap1) => keygen.Keygen.given_loop1.body kept count iter1 gap1)
    (iter, gap)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop body 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.given_loop2.body
  («to» : large_engine.base.Matrix) (iter : core.ops.range.Range Std.Usize)
  (picks : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done picks)
  | some s =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        «to».at s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        picks.data s
    let i1 ← lift (UScalar.cast .U32 i)
    let v := index_mut_back i1
    ok (cont (iter1, { picks with data := v }))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.given_loop2
  (iter : core.ops.range.Range Std.Usize) («to» : large_engine.base.Matrix)
  (picks : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  loop
    (fun (iter1, picks1) => keygen.Keygen.given_loop2.body «to» iter1 picks1)
    (iter, picks)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop body 4:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.given_loop3_loop0.body
  (b : Std.Usize) (both : Array Std.U64 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (bounds : large_engine.base.Planes large_engine.base.Bit Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Bit Std.U64))
    (large_engine.base.Planes large_engine.base.Bit Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bounds)
  | some i =>
    let (s, plane_mut_back) ←
      large_engine.base.Planes.plane_mut
        large_engine.base.Bit.Insts.Large_engineBaseBaseU64 bounds b
    let i1 ← i % 2#usize
    let i2 ← Array.index_usize both i1
    let i3 ← keygen.place i
    let i4 ← i2 >>> i3
    let s1 ← large_engine.base.Bit.Insts.Large_engineBaseBaseU64.put s i i4
    let bounds1 := plane_mut_back s1
    ok (cont (iter1, bounds1))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop 4:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.given_loop3_loop0
  (iter : core.ops.range.Range Std.Usize)
  (bounds : large_engine.base.Planes large_engine.base.Bit Std.U64)
  (b : Std.Usize) (both : Array Std.U64 2#usize) :
  Result (large_engine.base.Planes large_engine.base.Bit Std.U64)
  := do
  loop
    (fun (iter1, bounds1) => keygen.Keygen.given_loop3_loop0.body b both iter1
      bounds1)
    (iter, bounds)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop body 3:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.given_loop3.body
  (a : Array Std.U64 2#usize)
  (masked : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (iter : core.ops.range.Range Std.Usize) (a1 : Array Std.U64 2#usize)
  (bounds : large_engine.base.Planes large_engine.base.Bit Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    2#usize) × (large_engine.base.Planes large_engine.base.Bit Std.U64))
    ((Array Std.U64 2#usize) × (large_engine.base.Planes large_engine.base.Bit
    Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a1, bounds))
  | some b =>
    let i ←
      keygen.value large_engine.base.Wide.Insts.Large_engineBaseBaseU64 masked
        b 0#usize
    let a2 ← Array.update a1 b i
    let i1 ← Array.index_usize a2 b
    let i2 ← lift (core.num.U64.wrapping_add i1 1#u64)
    let i3 ← Array.index_usize a2 b
    let i4 ← Array.index_usize a b
    let i5 ← lift (core.num.U64.wrapping_sub i3 i4)
    let bounds1 ←
      keygen.Keygen.given_loop3_loop0 { start := 0#usize, «end» := 128#usize }
        bounds b (Array.make 2#usize [ i2, i5 ])
    ok (cont (iter1, a2, bounds1))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]: loop 3:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.given_loop3
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 2#usize)
  (a1 : Array Std.U64 2#usize)
  (masked : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (bounds : large_engine.base.Planes large_engine.base.Bit Std.U64) :
  Result ((Array Std.U64 2#usize) × (large_engine.base.Planes
    large_engine.base.Bit Std.U64))
  := do
  loop
    (fun (iter1, a2, bounds1) => keygen.Keygen.given_loop3.body a masked iter1
      a2 bounds1)
    (iter, a1, bounds)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::given]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.given
  (self : keygen.Keygen) (me : Std.Usize)
  (slots : Slice large_engine.base.Data) :
  Result ((core.result.Result (alloc.vec.Vec large_engine.base.Data)
    seed_engine.Abort) × keygen.Keygen)
  := do
  let d ← Slice.index_usize slots 0#usize
  let r ← keygen.view large_engine.base.Wide.Insts.Large_engineBaseHeldU64 d
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let d1 ← Slice.index_usize slots 1#usize
    let r1 ←
      keygen.view large_engine.base.Wide.Insts.Large_engineBaseHeldU64 d1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match self.kept with
      | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
      | some kept =>
        let count ← keygen.wires self.profile
        let «to» ←
          keygen.enter large_engine.base.Q.Insts.Large_engineBaseBaseU32
            self.profile.terms me
        let i ← 4#usize * count
        let values ←
          large_engine.base.Planes.new
            large_engine.base.Q.Insts.Large_engineBaseBaseU32
            self.profile.terms.slots i
        let i1 ← profile.Profile.values self.profile
        let i2 ← i1 * count
        let values1 ←
          keygen.Keygen.given_loop0 { start := 0#usize, «end» := i2 } val count
            values
        let gap ←
          large_engine.base.Matrix.times
            large_engine.base.Q.Insts.Large_engineBaseBaseU32 «to» values1
        let i3 ← profile.Profile.turns self.profile
        let picks ←
          large_engine.base.Planes.new
            large_engine.base.Q.Insts.Large_engineBaseBaseU32 1#usize i3
        let i4 ← 4#usize * count
        let (kept1, gap1) ←
          keygen.Keygen.given_loop1 { start := 0#usize, «end» := i4 } kept
            count gap
        let i5 ← profile.Profile.turns self.profile
        let picks1 ←
          keygen.Keygen.given_loop2 { start := 0#usize, «end» := i5 } «to»
            picks
        let i6 ← profile.Profile.values self.profile
        let bounds ←
          large_engine.base.Planes.new
            large_engine.base.Bit.Insts.Large_engineBaseBaseU64 i6 128#usize
        let (a, bounds1) ←
          keygen.Keygen.given_loop3 { start := 0#usize, «end» := 2#usize }
            self.caps self.shown val1 bounds
        let i7 ← Array.index_usize a 0#usize
        if i7 = core.num.U64.MAX
        then
          ok (core.result.Result.Err seed_engine.Abort.Test,
            { self with kept := (some kept1), shown := a })
        else
          let i8 ← Array.index_usize a 1#usize
          if i8 = core.num.U64.MAX
          then
            ok (core.result.Result.Err seed_engine.Abort.Test,
              { self with kept := (some kept1), shown := a })
          else
            let m ←
              keygen.enter large_engine.base.Bit.Insts.Large_engineBaseBaseU64
                self.profile.terms me
            let bounds2 ←
              large_engine.base.Matrix.times
                large_engine.base.Bit.Insts.Large_engineBaseBaseU64 m bounds1
            let p ←
              large_engine.base.Planes.Insts.CoreCloneClone.clone
                large_engine.base.Bit.Insts.CoreCloneClone
                large_engine.base.Bit.Insts.Large_engineBaseBaseU64
                core.clone.CloneU64 kept1.bits
            let y ←
              lift (Std.Array.to_slice
                (Array.make 4#usize [
                   large_engine.base.Data.Q gap1, large_engine.base.Data.Q
                   picks1, large_engine.base.Data.Bit p,
                   large_engine.base.Data.Bit bounds2
                   ] : Array large_engine.base.Data 4#usize))
            let ret := alloc.slice.Slice.into_vec y
            ok (core.result.Result.Ok ret,
              { self with kept := (some kept1), shown := a })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec large_engine.base.Data) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec large_engine.base.Data) (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r1, self)

/-- [frazil_large::keygen::put_mask]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.put_mask
  (run : large_engine.run.Run) (w : large_engine.program.Wire)
  (masks : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Q
  Std.U32)) :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec
    (large_engine.base.Planes large_engine.base.Q Std.U32)))
  := do
  let r ← batch.points large_engine.base.Q.Insts.Large_engineBaseHeldU32 run w
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let masks1 ← alloc.vec.Vec.push masks val
    ok (core.result.Result.Ok (), masks1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, masks)

/-- [frazil_large::keygen::put_bit]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.put_bit_loop.body
  (i : Std.Usize)
  (bit : large_engine.base.Planes large_engine.base.Bit Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (bits : large_engine.base.Planes large_engine.base.Bit Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Bit Std.U64))
    (large_engine.base.Planes large_engine.base.Bit Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some c =>
    let (s, plane_mut_back) ←
      large_engine.base.Planes.plane_mut
        large_engine.base.Bit.Insts.Large_engineBaseBaseU64 bits c
    let s1 ←
      large_engine.base.Planes.plane
        large_engine.base.Bit.Insts.Large_engineBaseBaseU64 bit c
    let i1 ← Slice.index_usize s1 0#usize
    let s2 ← large_engine.base.Bit.Insts.Large_engineBaseBaseU64.put s i i1
    let bits1 := plane_mut_back s2
    ok (cont (iter1, bits1))

/-- [frazil_large::keygen::put_bit]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.put_bit_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (bits : large_engine.base.Planes large_engine.base.Bit Std.U64)
  (bit : large_engine.base.Planes large_engine.base.Bit Std.U64) :
  Result (large_engine.base.Planes large_engine.base.Bit Std.U64)
  := do
  loop
    (fun (iter1, bits1) => keygen.put_bit_loop.body i bit iter1 bits1)
    (iter, bits)

/-- [frazil_large::keygen::put_bit]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.put_bit
  (run : large_engine.run.Run) (w : large_engine.program.Wire) (i : Std.Usize)
  (bits : large_engine.base.Planes large_engine.base.Bit Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    (large_engine.base.Planes large_engine.base.Bit Std.U64))
  := do
  let r ←
    batch.points large_engine.base.Bit.Insts.Large_engineBaseHeldU64 run w
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let bits1 ←
      keygen.put_bit_loop { start := 0#usize, «end» := 8#usize } i bits val
    ok (core.result.Result.Ok (), bits1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, bits)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::keep]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.keep_loop0.body
  (sums : Array (large_engine.base.Planes large_engine.base.Wide Std.U64)
  2#usize) (iter : core.ops.range.Range Std.Usize)
  (masked : large_engine.base.Planes large_engine.base.Wide Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Wide Std.U64))
    (large_engine.base.Planes large_engine.base.Wide Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masked)
  | some b =>
    let a ←
      large_engine.points.lane_in
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 b
    let s ← lift (Array.to_slice (Array.make 1#usize [ a ]))
    let m ←
      large_engine.points.expand
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 s 1#usize
    let p ← Array.index_usize sums b
    let masked1 ←
      large_engine.base.Matrix.apply
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 m p masked
    ok (cont (iter1, masked1))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::keep]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.keep_loop0
  (iter : core.ops.range.Range Std.Usize)
  (masked : large_engine.base.Planes large_engine.base.Wide Std.U64)
  (sums : Array (large_engine.base.Planes large_engine.base.Wide Std.U64)
  2#usize) :
  Result (large_engine.base.Planes large_engine.base.Wide Std.U64)
  := do
  loop
    (fun (iter1, masked1) => keygen.Keygen.keep_loop0.body sums iter1 masked1)
    (iter, masked)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::keep]: loop body 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.keep_loop1.body
  (run : large_engine.run.Run) (v : alloc.vec.Vec large_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (bits : large_engine.base.Planes large_engine.base.Bit Std.U64)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Bit Std.U64) ×
    (core.result.Result Unit seed_engine.Abort)) ((large_engine.base.Planes
    large_engine.base.Bit Std.U64) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bits, result))
  | some i =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let i1 ← keygen.place i
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          large_engine.program.Wire) v i1
      let (result1, bits1) ← keygen.put_bit run w i bits
      ok (cont (iter1, bits1, result1))
    else ok (cont (iter1, bits, result))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::keep]: loop 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.keep_loop1
  (iter : core.ops.range.Range Std.Usize) (run : large_engine.run.Run)
  (v : alloc.vec.Vec large_engine.program.Wire)
  (bits : large_engine.base.Planes large_engine.base.Bit Std.U64)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((large_engine.base.Planes large_engine.base.Bit Std.U64) ×
    (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, bits1, result1) => keygen.Keygen.keep_loop1.body run v iter1
      bits1 result1)
    (iter, bits, result)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::keep]: loop body 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.keep_loop2.body
  (run : large_engine.run.Run) (v : alloc.vec.Vec large_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Q
  Std.U32)) (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (large_engine.base.Planes large_engine.base.Q Std.U32)) ×
    (core.result.Result Unit seed_engine.Abort)) ((alloc.vec.Vec
    (large_engine.base.Planes large_engine.base.Q Std.U32)) ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (masks, result))
  | some i =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          large_engine.program.Wire) v i
      let (result1, masks1) ← keygen.put_mask run w masks
      ok (cont (iter1, masks1, result1))
    else ok (cont (iter1, masks, result))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::keep]: loop 2:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.keep_loop2
  (iter : core.ops.range.Range Std.Usize) (run : large_engine.run.Run)
  (v : alloc.vec.Vec large_engine.program.Wire)
  (masks : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Q
  Std.U32)) (result : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec (large_engine.base.Planes large_engine.base.Q
    Std.U32)) × (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, masks1, result1) => keygen.Keygen.keep_loop2.body run v iter1
      masks1 result1)
    (iter, masks, result)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::keep]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.keep
  (self : keygen.Keygen) (run : large_engine.run.Run) (w : keygen.First) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen)
  := do
  let r ←
    batch.points large_engine.base.Wide.Insts.Large_engineBaseHeldU64 run
      w.packed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ←
      batch.points large_engine.base.Wide.Insts.Large_engineBaseHeldU64 run
        w.gamma
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          large_engine.program.Wire) w.masks 0#usize
      let r2 ←
        batch.points large_engine.base.Wide.Insts.Large_engineBaseHeldU64 run
          w1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let val3 ←
          large_engine.base.Planes.add_scaled
            large_engine.base.Wide.Insts.Large_engineBaseBaseU64 val val2 1#u64
        let r3 ←
          batch.points large_engine.base.Wide.Insts.Large_engineBaseHeldU64 run
            w.rho
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let masked ←
            large_engine.base.Planes.part
              large_engine.base.Wide.Insts.Large_engineBaseBaseU64 val4 0#usize
              1#usize
          let p ←
            large_engine.base.Planes.part
              large_engine.base.Wide.Insts.Large_engineBaseBaseU64 val1 0#usize
              1#usize
          let r4 ←
            batch.points large_engine.base.Wide.Insts.Large_engineBaseHeldU64
              run w.spread
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val5 =>
            let masked1 ←
              keygen.Keygen.keep_loop0 { start := 0#usize, «end» := 2#usize }
                masked (Array.make 2#usize [ p, val5 ])
            let bits ←
              large_engine.base.Planes.new
                large_engine.base.Bit.Insts.Large_engineBaseBaseU64 8#usize
                128#usize
            let masks :=
              alloc.vec.Vec.with_capacity (large_engine.base.Planes
                large_engine.base.Q Std.U32) 5#usize
            let (bits1, result) ←
              keygen.Keygen.keep_loop1 { start := 0#usize, «end» := 128#usize }
                run w.bits bits (core.result.Result.Ok ())
            let (masks1, result1) ←
              keygen.Keygen.keep_loop2 { start := 2#usize, «end» := 7#usize }
                run w.masks masks result
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch result1
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let r5 ←
                batch.points
                  large_engine.base.Wide.Insts.Large_engineBaseHeldU64 run
                  w.equal
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val6 =>
                let w2 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    large_engine.program.Wire) w.masks 1#usize
                let r6 ←
                  batch.points
                    large_engine.base.Wide.Insts.Large_engineBaseHeldU64 run w2
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 =>
                  let r7 ←
                    batch.points
                      large_engine.base.Bit.Insts.Large_engineBaseHeldU64 run
                      w.seed
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    let r8 ←
                      batch.points
                        large_engine.base.Wide.Insts.Large_engineBaseHeldU64
                        run w.stored
                    let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf9 with
                    | core.ops.control_flow.ControlFlow.Continue val9 =>
                      let key1 ←
                        large_engine.base.Planes.new
                          large_engine.base.Q.Insts.Large_engineBaseBaseU32
                          1#usize 0#usize
                      let turns ←
                        large_engine.base.Planes.new
                          large_engine.base.Q.Insts.Large_engineBaseBaseU32
                          1#usize 0#usize
                      let r9 ← large_engine.run.Run.digest run
                      let cf10 ← core.result.Result.Insts.CoreOpsTry.branch r9
                      match cf10 with
                      | core.ops.control_flow.ControlFlow.Continue val10 =>
                        let s ←
                          lift (Array.to_slice
                            (Std.Array.empty large_engine.base.Data))
                        let a ← keygen.after val10 0#usize s
                        let y ←
                          lift (Std.Array.to_slice
                            (Array.make 2#usize [
                               large_engine.base.Data.Wide val3,
                               large_engine.base.Data.Wide masked1
                               ] : Array large_engine.base.Data 2#usize))
                        let ret := alloc.slice.Slice.into_vec y
                        ok (core.result.Result.Ok (),
                          {
                            self
                              with
                              kept :=
                                (some
                                  {
                                    equal := val6,
                                    stored := val9,
                                    gamma := val1,
                                    bits := bits1,
                                    masks := masks1,
                                    tests := val7,
                                    seed := val8,
                                    key := key1,
                                    turns
                                  }),
                              view := a,
                              own := ret
                          })
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r10 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            Unit (core.convert.FromSame seed_engine.Abort)
                            residual
                        ok (r10,
                          {
                            self
                              with
                              kept :=
                                (some
                                  {
                                    equal := val6,
                                    stored := val9,
                                    gamma := val1,
                                    bits := bits1,
                                    masks := masks1,
                                    tests := val7,
                                    seed := val8,
                                    key := key1,
                                    turns
                                  })
                          })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r9 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          Unit (core.convert.FromSame seed_engine.Abort)
                          residual
                      ok (r9, self)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r8 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame seed_engine.Abort) residual
                    ok (r8, self)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r7 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame seed_engine.Abort) residual
                  ok (r7, self)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame seed_engine.Abort) residual
                ok (r6, self)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame seed_engine.Abort) residual
              ok (r5, self)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame seed_engine.Abort) residual
            ok (r5, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame seed_engine.Abort) residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::next]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.next
  (self : keygen.Keygen) (keys : large_engine.keys.Keys) (stage : keygen.Stage)
  (reply : Slice Std.U8) (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let a := Array.repeat 32#usize 0#u8
  let short ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) short
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) fresh
      { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  match stage with
  | keygen.Stage.Salted salt =>
    let a2 ← keygen.stand_in self.profile
    let s3 ← large_engine.keys.Salt.draw keys a2 fresh
    let a3 ← large_engine.keys.Salt.impl.bytes s3
    let a4 ← large_engine.keys.Salt.impl.bytes salt
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a3 a4
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Used, self)
    else
      let r ← large_engine.keys.Request.decode reply self.profile.terms.n
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← keygen.first self.profile
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (wires, plan) := val1
          let b1 ← alloc.vec.Vec.is_empty Global val.body
          if b1
          then
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
            let s4 := alloc.vec.Vec.deref v
            let values ← keygen.chosen self.profile fresh s4 reply
            let a5 := to_slice_mut_back s2
            let short1 := deref_mut_back a5
            let a6 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) short1
            let r2 ←
              large_engine.run.Run.start keys plan val salt (alloc.vec.Vec.new
                large_engine.base.Data, values) a6
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (run, out) := val2
              ok (core.result.Result.Ok out,
                { self with stage := (keygen.Stage.First run wires) })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r3, self)
          else ok (core.result.Result.Err seed_engine.Abort.Order, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r1, self)
  | keygen.Stage.First run wires =>
    let a2 := to_slice_mut_back s2
    let short1 := deref_mut_back a2
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) short1
    let (r, run1) ← large_engine.run.Run.step run keys reply a3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none =>
        let (r1, self1) ← keygen.Keygen.keep self run1 wires
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let a4 ← keygen.stand_in self.profile
          let salt ← large_engine.keys.Salt.draw keys a4 fresh
          let s3 := alloc.vec.Vec.deref self1.own
          let v ← large_engine.list.send keys self1.view s3 0#u64
          let a5 ← large_engine.keys.Salt.impl.bytes salt
          let s4 ← lift (Array.to_slice a5)
          let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
          let s5 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
          let out ←
            alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec
              core.clone.CloneU8 (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice
              Std.U8 Global)) s5
          ok (core.result.Result.Ok out,
            { self1 with stage := (keygen.Stage.Opened salt) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, self1)
      | some out =>
        ok (core.result.Result.Ok out,
          { self with stage := (keygen.Stage.First run1 wires) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self)
  | keygen.Stage.Opened salt =>
    let v ← keygen.parts self.profile 1#usize
    let s3 := alloc.vec.Vec.deref v
    let (_, i) ← large_engine.list.bytes self.profile.terms s3
    let i1 := Slice.len reply
    let «at» ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
    let v1 ← keygen.parts self.profile 1#usize
    let s4 := alloc.vec.Vec.deref v1
    let s5 := alloc.vec.Vec.deref self.own
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := «at» }
    let r ← large_engine.list.take keys self.view (s4, s5) s6 0#u64
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s7 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
          { start := «at» }
      let r1 ← large_engine.keys.Request.decode s7 self.profile.terms.n
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ← keygen.second self.profile
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (wires, plan) := val2
          let s8 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
              Std.U8) val1.body ()
          let s9 := alloc.vec.Vec.deref val
          let a2 ← keygen.after self.view 1#usize s9
          let s10 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
          let b ←
            core.cmp.PartialEq.ne.trait_default
              (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s8 s10
          if b
          then ok (core.result.Result.Err seed_engine.Abort.Order, self)
          else
            let i2 ← large_engine.keys.Keys.impl.me keys
            let s11 := alloc.vec.Vec.deref val
            let (r3, self1) ← keygen.Keygen.given self i2 s11
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let a3 := to_slice_mut_back s2
              let short1 := deref_mut_back a3
              let a4 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) short1
              let r4 ←
                large_engine.run.Run.start keys plan val1 salt (val3,
                  alloc.vec.Vec.new large_engine.base.Data) a4
              let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let (run, out) := val4
                ok (core.result.Result.Ok out,
                  { self1 with stage := (keygen.Stage.Second run wires) })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r5 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r5, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r4, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r3, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self)
  | keygen.Stage.Second run wires =>
    let a2 := to_slice_mut_back s2
    let short1 := deref_mut_back a2
    let a3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) short1
    let (r, run1) ← large_engine.run.Run.step run keys reply a3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none =>
        let (r1, self1) ← keygen.Keygen.tests self run1 wires
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s3 := alloc.vec.Vec.deref self1.own
          let v ← large_engine.list.send keys self1.view s3 0#u64
          ok (core.result.Result.Ok v,
            { self1 with stage := (keygen.Stage.Listed 2#usize) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, self1)
      | some out =>
        ok (core.result.Result.Ok out,
          { self with stage := (keygen.Stage.Second run1 wires) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, self)
  | keygen.Stage.Listed number =>
    if number < 4#usize
    then
      let v ← keygen.parts self.profile number
      let s3 := alloc.vec.Vec.deref v
      let s4 := alloc.vec.Vec.deref self.own
      let r ← large_engine.list.take keys self.view (s3, s4) reply 0#u64
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if number = 2#usize
        then
          let s5 := alloc.vec.Vec.deref val
          let (r1, self1) ← keygen.Keygen.judge self s5
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i ← number + 1#usize
            let s6 := alloc.vec.Vec.deref val
            let a2 ← keygen.after self1.view i s6
            let i1 ← number + 1#usize
            let s7 := alloc.vec.Vec.deref self1.own
            let v1 ← large_engine.list.send keys a2 s7 0#u64
            ok (core.result.Result.Ok v1,
              { self1 with stage := (keygen.Stage.Listed i1), view := a2 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r2, self1)
        else
          let i ← large_engine.keys.Keys.impl.me keys
          let s5 := alloc.vec.Vec.deref val
          let (r1, self1) ← keygen.Keygen.public_key self i s5
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i1 ← number + 1#usize
            let s6 := alloc.vec.Vec.deref val
            let a2 ← keygen.after self1.view i1 s6
            let i2 ← number + 1#usize
            let s7 := alloc.vec.Vec.deref self1.own
            let v1 ← large_engine.list.send keys a2 s7 0#u64
            ok (core.result.Result.Ok v1,
              { self1 with stage := (keygen.Stage.Listed i2), view := a2 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r2, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r1, self)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | keygen.Stage.Ended =>
    ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::step]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.step
  (self : keygen.Keygen) (keys : large_engine.keys.Keys) (reply : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (stage, s) := core.mem.replace self.stage keygen.Stage.Ended
  let z ← key.keys_digest keys
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
  let s2 := alloc.vec.Vec.deref v1
  let b ← seed_engine.hash.same s1 s2
  let (self1, out) ←
    if b
    then
      do
      let (out1, self2) ←
        keygen.Keygen.next { self with stage := s } keys stage reply fresh
      ok (self2, out1)
    else
      ok ({ self with stage := s }, core.result.Result.Err
        seed_engine.Abort.Order)
  let b1 ← core.result.Result.is_err out
  if b1
  then
    ok (out,
      {
        self1
          with
          stage := keygen.Stage.Ended,
          kept := none,
          own := (alloc.vec.Vec.new large_engine.base.Data)
      })
  else ok (out, self1)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::finish]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Keygen.finish_loop.body
  (v : alloc.vec.Vec Std.U64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (UScalar.cast_fromBool .U32 (i1 < i))
    let i5 ← 4#u32 * i4
    let i6 ← lift (core.num.U32.wrapping_sub i3 i5)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 i1
    let i7 ← lift (i6 &&& 131071#u32)
    let v2 := index_mut_back i7
    ok (cont (iter1, v2))

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::finish]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Keygen.finish_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (i : Std.Usize) (v1 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v2) => keygen.Keygen.finish_loop.body v i iter1 v2)
    (iter, v1)

/-- [frazil_large::keygen::{frazil_large::keygen::Keygen}::finish]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Keygen.finish
  (self : keygen.Keygen) (keys : large_engine.keys.Keys)
  (stored : Slice (Array Std.U8 64#usize)) (reply : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let (o, o1) := core.option.Option.take self.kept
  let b ← keygen.Keygen.waits_for_end { self with kept := o1 }
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some kept =>
    if b
    then
      let z ← key.keys_digest keys
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s := alloc.vec.Vec.deref v
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
      let s1 := alloc.vec.Vec.deref v1
      let b1 ← seed_engine.hash.same s s1
      if b1
      then
        let v2 ← keygen.parts self.profile 4#usize
        let s2 := alloc.vec.Vec.deref v2
        let s3 := alloc.vec.Vec.deref self.own
        let r ← large_engine.list.take keys self.view (s2, s3) reply 0#u64
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let a ← large_engine.keys.Keys.impl.name keys
          let s4 := alloc.vec.Vec.deref val
          let r1 ← keygen.group self.profile a self.view self.rho s4
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let b2 ←
              core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray
                64#usize core.cmp.PartialEqU8) stored val1.tr
            if b2
            then ok (core.result.Result.Err seed_engine.Abort.Used)
            else
              let ring ←
                large_engine.base.Planes.new
                  large_engine.base.Small.Insts.Large_engineBaseBaseU32 8#usize
                  kept.stored.count
              let i := alloc.vec.Vec.len ring.data
              let v3 ←
                keygen.Keygen.finish_loop { start := 0#usize, «end» := i }
                  kept.stored.data ring.count ring.data
              let p ←
                large_engine.base.Planes.Insts.CoreCloneClone.clone
                  large_engine.base.Wide.Insts.CoreCloneClone
                  large_engine.base.Wide.Insts.Large_engineBaseBaseU64
                  core.clone.CloneU64 kept.gamma
              let p1 ←
                large_engine.base.Planes.Insts.CoreCloneClone.clone
                  large_engine.base.Q.Insts.CoreCloneClone
                  large_engine.base.Q.Insts.Large_engineBaseBaseU32
                  core.clone.CloneU32 kept.turns
              let s5 ←
                key.Share.new val1 keys
                  { ring := { ring with data := v3 }, gamma := p, turns := p1 }
                  fresh
              ok (core.result.Result.Ok s5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.Share (core.convert.FromSame seed_engine.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Share (core.convert.FromSame seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::new]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Host.new
  (p : profile.Profile) (setup : Array Std.U8 64#usize) :
  Result (core.result.Result keygen.Host seed_engine.Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 32#usize 0#u8
  let b ← profile.Profile.valid p
  if b
  then
    ok (core.result.Result.Ok
      {
        profile := p,
        setup,
        relay := none,
        number := 0#usize,
        view := a,
        rho := a1,
        group := none
      })
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::request]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Host.request_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (salts : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done salts)
  | some j =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) salts j
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let v ← Slice.index_usize messages j
    let v1 ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v1
    let i1 ← i - 64#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := i1 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let salts1 := index_mut_back a1
    ok (cont (iter1, salts1))

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::request]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Host.request_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (salts : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, salts1) => keygen.Host.request_loop.body messages iter1
      salts1)
    (iter, salts)

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::request]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Host.request
  (self : keygen.Host) (plan : large_engine.program.Plan) (body : Slice Std.U8)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Host)
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len messages
  let salts ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let i1 := Slice.len messages
  let salts1 ←
    keygen.Host.request_loop { start := 0#usize, «end» := i1 } messages salts
  let a1 ← keygen.stand_in self.profile
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 body
  let r ←
    large_engine.relay.Relay.new plan
      { kid := a1, setup := self.setup, body := v, salts := salts1 }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v1 ←
      large_engine.keys.Request.encode
        { kid := a1, setup := self.setup, body := v, salts := salts1 }
    ok (core.result.Result.Ok v1, { self with relay := (some val) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::answer]: loop body 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Host.answer_loop0.body
  (number : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (salted : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (lists, good))
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    let (iter2, b) ←
      if i >= salted
      then
        do
        let b1 : Bool ←
          if number != 0#usize
          then ok true
          else
            do
            let v1 ← Slice.index_usize messages j
            let i1 := alloc.vec.Vec.len v1
            ok (i1 = 64#usize)
        ok (iter1, b1)
      else ok (iter1, false)
    if good && b
    then
      let v1 ← Slice.index_usize messages j
      let v2 ← Slice.index_usize messages j
      let i1 := alloc.vec.Vec.len v2
      let i2 ← i1 - salted
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v1 { «end» := i2 }
      let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let lists1 ← alloc.vec.Vec.push lists v3
      ok (cont (iter2, lists1, true))
    else ok (cont (iter2, lists, false))

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::answer]: loop 0:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Host.answer_loop0
  (iter : core.ops.range.Range Std.Usize) (number : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (lists : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (salted : Std.Usize)
  (good : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, lists1, good1) => keygen.Host.answer_loop0.body number
      messages salted iter1 lists1 good1)
    (iter, lists, good)

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::answer]: loop body 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil_large.keygen.Host.answer_loop1.body
  (request : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out j
    let s := alloc.vec.Vec.deref request
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::answer]: loop 1:
    Source: 'frazil-large/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil_large.keygen.Host.answer_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (request : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keygen.Host.answer_loop1.body request iter1 out1)
    (iter, out)

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::answer]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Host.answer
  (self : keygen.Host) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × keygen.Host)
  := do
  match self.relay with
  | none =>
    if self.number > 4#usize
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let i := Slice.len messages
      if i != self.profile.terms.n
      then ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let i1 := Slice.len messages
        let lists := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i1
        let i2 ← lift (UScalar.cast_fromBool .Usize (self.number < 2#usize))
        let salted ← 64#usize * i2
        let i3 := Slice.len messages
        let (lists1, good) ←
          keygen.Host.answer_loop0 { start := 0#usize, «end» := i3 }
            self.number messages lists salted true
        if good
        then
          let i4 ← self.number + 1#usize
          if self.number = 0#usize
          then
            let r ← keygen.first self.profile
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (_, p) := val
              let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
              let (r1, self1) ←
                keygen.Host.request { self with number := i4 } p s messages
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let v ←
                  alloc.vec.from_elem (core.clone.CloneallocvecVec
                    core.clone.CloneU8) val1 self.profile.terms.n
                ok (core.result.Result.Ok v, self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame seed_engine.Abort) residual
                ok (r2, self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, { self with number := i4 })
          else
            let v ← keygen.parts self.profile self.number
            let s := alloc.vec.Vec.deref v
            let s1 := alloc.vec.Vec.deref lists1
            let r ← large_engine.list.relay self.profile.terms s s1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (out, slots) := val
              if self.number = 1#usize
              then
                let r1 ← keygen.second self.profile
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let (_, p) := val1
                  let s2 := alloc.vec.Vec.deref slots
                  let a ← keygen.after self.view 1#usize s2
                  let s3 ← lift (Array.to_slice a)
                  let (r2, self1) ←
                    keygen.Host.request { self with number := i4 } p s3
                      messages
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    let i5 := alloc.vec.Vec.len out
                    let out1 ←
                      keygen.Host.answer_loop1
                        { start := 0#usize, «end» := i5 } out val2
                    ok (core.result.Result.Ok out1, self1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r3 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec (alloc.vec.Vec Std.U8))
                        (core.convert.FromSame seed_engine.Abort) residual
                    ok (r3, self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r2 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec (alloc.vec.Vec Std.U8))
                      (core.convert.FromSame seed_engine.Abort) residual
                  ok (r2, { self with number := i4 })
              else
                if self.number = 4#usize
                then
                  let s2 := alloc.vec.Vec.deref slots
                  let r1 ←
                    keygen.group self.profile self.setup self.view self.rho s2
                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                  match cf1 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    ok (core.result.Result.Ok out,
                      { self with number := i4, group := (some val1) })
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r2 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec (alloc.vec.Vec Std.U8))
                        (core.convert.FromSame seed_engine.Abort) residual
                    ok (r2, { self with number := i4 })
                else
                  if self.number = 3#usize
                  then
                    let d ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice
                        large_engine.base.Data) slots 0#usize
                    let r1 ←
                      keygen.view
                        large_engine.base.Bit.Insts.Large_engineBaseHeldU64 d
                    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                    match cf1 with
                    | core.ops.control_flow.ControlFlow.Continue val1 =>
                      let a ← keygen.seed_of val1
                      let i5 ← self.number + 1#usize
                      let s2 := alloc.vec.Vec.deref slots
                      let a1 ← keygen.after self.view i5 s2
                      ok (core.result.Result.Ok out,
                        { self with number := i4, view := a1, rho := a })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r2 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec (alloc.vec.Vec Std.U8))
                          (core.convert.FromSame seed_engine.Abort) residual
                      ok (r2, { self with number := i4 })
                  else
                    let i5 ← self.number + 1#usize
                    let s2 := alloc.vec.Vec.deref slots
                    let a ← keygen.after self.view i5 s2
                    ok (core.result.Result.Ok out,
                      { self with number := i4, view := a })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, { self with number := i4 })
        else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  | some relay =>
    let (r, relay1) ← large_engine.relay.Relay.impl.round relay messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← large_engine.relay.Relay.ended relay1
      if b
      then
        let a ← large_engine.relay.Relay.digest relay1
        let i ← self.number - 1#usize
        let i1 ← 2#usize * i
        let s ← lift (Array.to_slice (Std.Array.empty large_engine.base.Data))
        let a1 ← keygen.after a i1 s
        ok (core.result.Result.Ok val, { self with relay := none, view := a1 })
      else ok (core.result.Result.Ok val, { self with relay := (some relay1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r1, { self with relay := (some relay1) })

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::round]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Host.round
  (self : keygen.Host) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × keygen.Host)
  := do
  let (out, self1) ← keygen.Host.answer self messages
  let b ← core.result.Result.is_err out
  if b
  then ok (out, { self1 with relay := none, number := 5#usize })
  else ok (out, self1)

/-- [frazil_large::keygen::{frazil_large::keygen::Host}::group]:
    Source: 'frazil-large/src/keygen.rs' -/
def _root_.frazil_large.keygen.Host.impl.group
  (self : keygen.Host) : Result (Option key.Group) := do
  core.option.Option.as_ref self.group

end frazil_large
