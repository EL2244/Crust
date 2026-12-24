-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
import Rust.Std.Extra.IsqrtWords
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
import Rust.Std.Extra.ZeroizingZeroize
import Rust.YedomaEngine.Funs.Deal
import Rust.YedomaEngine.Funs.Gates
import Rust.YedomaEngine.Funs.Layout
import Rust.YedomaEngine.Funs.Sealed
import Rust.YedomaEngine.Funs.SeedEngineSrcRoots
import Rust.YedomaEngine.Funs.Sign
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::keygen::STACK]
    Source: 'yedoma/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.keygen.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [yedoma::keygen::groups_of_five]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.groups_of_five (count1 : Std.Usize) : Result Std.Usize := do
  let i ← count1 / 16#usize
  let i1 ← count1 + i
  let i2 ← core.num.Usize.isqrt count1
  let i3 ← 3#usize * i2
  let i4 ← i3 / 2#usize
  let i5 ← i1 + i4
  let i6 ← i5 + 8#usize
  core.num.Usize.div_ceil i6 5#usize

/-- [yedoma::keygen::five]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.five_loop.body
  (bits : Slice seed_engine.program.Wire) (b : Std.Usize) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize))) (alloc.vec.Vec
    (seed_engine.program.Wire × Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let i1 ← 4#usize * i
    let i2 ← i1 + b
    let w ← Slice.index_usize bits i2
    let parts1 ← alloc.vec.Vec.push parts (w, 0#usize, count1)
    ok (cont (iter1, parts1))

/-- [yedoma::keygen::five]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.five_loop
  (iter : core.ops.range.Range Std.Usize)
  (bits : Slice seed_engine.program.Wire) (b : Std.Usize) (count1 : Std.Usize)
  (parts : alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (seed_engine.program.Wire × Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, parts1) => keygen.five_loop.body bits b count1 iter1 parts1)
    (iter, parts)

/-- [yedoma::keygen::five]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.five
  (c : gates.Builder) (bits : Slice seed_engine.program.Wire) (b : Std.Usize)
  (count1 : Std.Usize) :
  Result (seed_engine.program.Wire × gates.Builder)
  := do
  let parts ←
    keygen.five_loop { start := 0#usize, «end» := 5#usize } bits b count1
      (alloc.vec.Vec.new (seed_engine.program.Wire × Std.Usize × Std.Usize))
  let s := alloc.vec.Vec.deref parts
  gates.Builder.Insts.YedomaGatesGatesWirePublic.concat c s

/-- [yedoma::keygen::folds]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.folds_loop.body
  (bits : alloc.vec.Vec seed_engine.program.Wire) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (four : alloc.vec.Vec seed_engine.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Wire)) (gates.Builder × (alloc.vec.Vec
    seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, four))
  | some b =>
    let s := alloc.vec.Vec.deref bits
    let (w, c1) ← keygen.five c s b count1
    let four1 ← alloc.vec.Vec.push four w
    ok (cont (iter1, c1, four1))

/-- [yedoma::keygen::folds]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.folds_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (bits : alloc.vec.Vec seed_engine.program.Wire) (count1 : Std.Usize)
  (four : alloc.vec.Vec seed_engine.program.Wire) :
  Result (gates.Builder × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, four1) => keygen.folds_loop.body bits count1 iter1 c1
      four1)
    (iter, c, four)

/-- [yedoma::keygen::folds]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.folds
  (c : gates.Builder) (d : deal.Dealing) (code : profile.Code)
  (long : deal.Lines) (short : deal.Lines) :
  Result (((alloc.vec.Vec seed_engine.program.Wire) × (alloc.vec.Vec
    seed_engine.program.Public)) × gates.Builder)
  := do
  let (words, c1) ← deal.Dealing.words d c long
  let s := alloc.vec.Vec.deref words
  let (bits, c2) ←
    lines.key_bits gates.Builder.Insts.YedomaGatesGatesWirePublic c1 code s
  let count1 ← deal.Lines.count long
  let (c3, four) ←
    keygen.folds_loop { start := 0#usize, «end» := 4#usize } c2 bits count1
      (alloc.vec.Vec.new seed_engine.program.Wire)
  let (words1, c4) ← deal.Dealing.words d c3 short
  let s1 := alloc.vec.Vec.deref words1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ (four, 15#u32) ]))
  let (made, c5) ←
    lines.digit gates.Builder.Insts.YedomaGatesGatesWirePublic c4 code s1 s2
  let s3 ← lift (Array.to_slice made.top)
  let v ←
    alloc.slice.Slice.to_vec seed_engine.program.Public.Insts.CoreCloneClone s3
  ok ((made.digits, v), c5)

/-- [yedoma::keygen::by_slot]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.by_slot
  (kept : Slice seed_engine.program.Wire) (s : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.program.Wire)
  := do
  let i ← s + 1#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      seed_engine.program.Wire) kept { start := 1#usize, «end» := i }
  let out ←
    alloc.slice.Slice.to_vec seed_engine.program.Wire.Insts.CoreCloneClone s1
  let w ← Slice.index_usize kept 0#usize
  let out1 ← alloc.vec.Vec.push out w
  let i1 ← s + 1#usize
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice seed_engine.program.Wire)
      kept { start := i1 }
  alloc.vec.Vec.extend_from_slice seed_engine.program.Wire.Insts.CoreCloneClone
    out1 s2

/-- [yedoma::keygen::first]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.first
  (c : gates.Builder) (d : deal.Dealing) (p : profile.Profile) (s : Std.Usize)
  :
  Result (keygen.First × gates.Builder × deal.Dealing)
  := do
  let parts ← if p.slots > 1#usize
              then ok 1#usize
              else ok p.n
  let i ← s + 1#usize
  let i1 ← profile.KEY * i
  let i2 ← i1 / p.slots
  let i3 ← profile.KEY * s
  let i4 ← i3 / p.slots
  let count1 ← i2 - i4
  let i5 ← keygen.groups_of_five count1
  let s1 ←
    lift (Array.to_slice
      (Array.make 1#usize [
        ({ lines := i5, slot := s, turn := none } : deal.Pool)
        ]))
  let (long, d1, c1) ← deal.Dealing.lines d c s true s1 deal.Late.First
  let i6 ← deal.Lines.count long
  let i7 ← 5#usize * i6
  let s2 ←
    lift (Array.to_slice
      (Array.make 1#usize [
        ({ lines := i7, slot := s, turn := none } : deal.Pool)
        ]))
  let (short, d2, c2) ← deal.Dealing.lines d1 c1 s false s2 deal.Late.No
  let c3 ← gates.Builder.turn_to c2 s
  let i8 ← deal.Lines.count short
  let i9 ← 2#usize * i8
  let i10 ← i9 + seed_engine.roots.SPARES
  let (a, p1) ←
    seed_engine.program.Program.source c3.program
      seed_engine.program.Family.All seed_engine.program.Ring.Residue i10
  let f ← layout.product a a
  let (squares, p2) ← seed_engine.program.Program.keep p1 f c.preparers 0#usize
  let f1 ← layout.product a squares
  let (cubes, p3) ← seed_engine.program.Program.open p2 f1 c.preparers 0#usize
  let i11 ← deal.Lines.count long
  let (opened, c4) ←
    layout.pieces { c3 with program := p3 } parts c3.narrow i11 2#usize
  ok
    ({
       count := count1,
       lines := (Array.make 2#usize [ long, short ]),
       trits := (a, squares, cubes),
       opened
     }, c4, d2)

/-- [yedoma::keygen::all_folds]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.all_folds_loop.body
  (d : deal.Dealing) (code : profile.Code) (all : Slice keygen.First)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (made : alloc.vec.Vec ((alloc.vec.Vec seed_engine.program.Wire) ×
  (alloc.vec.Vec seed_engine.program.Public))) (tops : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec ((alloc.vec.Vec seed_engine.program.Wire) × (alloc.vec.Vec
    seed_engine.program.Public))) × Std.Usize) (gates.Builder × (alloc.vec.Vec
    ((alloc.vec.Vec seed_engine.program.Wire) × (alloc.vec.Vec
    seed_engine.program.Public))) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, made, tops))
  | some s =>
    let c1 ← gates.Builder.turn_to c s
    let f ← Slice.index_usize all s
    let l ← Array.index_usize f.lines 0#usize
    let f1 ← Slice.index_usize all s
    let l1 ← Array.index_usize f1.lines 1#usize
    let ((digits, top), c2) ← keygen.folds c1 d code l l1
    let s1 := alloc.vec.Vec.deref top
    let ready ← layout.latest c2 s1
    let tops1 ← if ready > tops
                then ok ready
                else ok tops
    let made1 ← alloc.vec.Vec.push made (digits, top)
    ok (cont (iter1, c2, made1, tops1))

/-- [yedoma::keygen::all_folds]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.all_folds_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (d : deal.Dealing) (code : profile.Code) (all : Slice keygen.First)
  (made : alloc.vec.Vec ((alloc.vec.Vec seed_engine.program.Wire) ×
  (alloc.vec.Vec seed_engine.program.Public))) (tops : Std.Usize) :
  Result (gates.Builder × (alloc.vec.Vec ((alloc.vec.Vec
    seed_engine.program.Wire) × (alloc.vec.Vec seed_engine.program.Public))) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, c1, made1, tops1) => keygen.all_folds_loop.body d code all
      iter1 c1 made1 tops1)
    (iter, c, made, tops)

/-- [yedoma::keygen::all_folds]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.all_folds
  (c : gates.Builder) (d : deal.Dealing) (code : profile.Code)
  (all : Slice keygen.First) :
  Result (((alloc.vec.Vec ((alloc.vec.Vec seed_engine.program.Wire) ×
    (alloc.vec.Vec seed_engine.program.Public))) × Std.Usize) × gates.Builder)
  := do
  let i := Slice.len all
  let (c1, made, tops) ←
    keygen.all_folds_loop { start := 0#usize, «end» := i } c d code all
      (alloc.vec.Vec.new ((alloc.vec.Vec seed_engine.program.Wire) ×
      (alloc.vec.Vec seed_engine.program.Public))) 0#usize
  ok ((made, tops), c1)

/-- [yedoma::keygen::low_digits]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.low_digits_loop.body
  (digits : Slice seed_engine.program.Wire) (picks : seed_engine.program.Picks)
  (tops : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : gates.Builder) (out : alloc.vec.Vec seed_engine.program.Public) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec seed_engine.program.Public)) ((alloc.vec.Vec
    seed_engine.program.Public) × gates.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i =>
    let w ← Slice.index_usize digits i
    let s ← lift (Array.to_slice (Array.make 1#usize [ w ]))
    let (digit, p) ← seed_engine.program.Program.pick c.program s picks
    let (p1, c1) ←
      gates.Builder.Insts.YedomaGatesGatesWirePublic.open
        { c with program := p } digit tops
    let out1 ← alloc.vec.Vec.push out p1
    ok (cont (iter1, c1, out1))

/-- [yedoma::keygen::low_digits]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.low_digits_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (digits : Slice seed_engine.program.Wire) (picks : seed_engine.program.Picks)
  (tops : Std.Usize) (out : alloc.vec.Vec seed_engine.program.Public) :
  Result ((alloc.vec.Vec seed_engine.program.Public) × gates.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => keygen.low_digits_loop.body digits picks tops
      iter1 c1 out1)
    (iter, c, out)

/-- [yedoma::keygen::low_digits]:
    Source: 'yedoma/src/keygen.rs' -/
@[reducible]
def _root_.yedoma.keygen.low_digits
  (c : gates.Builder) (digits : Slice seed_engine.program.Wire)
  (picks : seed_engine.program.Picks) (tops : Std.Usize) :
  Result ((alloc.vec.Vec seed_engine.program.Public) × gates.Builder)
  := do
  keygen.low_digits_loop { start := 0#usize, «end» := 6#usize } c digits picks
    tops (alloc.vec.Vec.new seed_engine.program.Public)

/-- [yedoma::keygen::again]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.again
  (c : gates.Builder) (ring : seed_engine.program.Ring) (count1 : Std.Usize)
  (ready : Std.Usize) (slots : Std.U32) :
  Result ((seed_engine.program.Wire × (alloc.vec.Vec seed_engine.program.Wire))
    × gates.Builder)
  := do
  let (here, p) ←
    seed_engine.program.Program.given c.program ring count1 ready 0#u32
  let f ← seed_engine.program.Form.impl.linear here
  let (v, p1) ←
    seed_engine.program.Program.keep_in p f c.preparers 0#usize slots
  ok ((here, v), { c with program := p1 })

/-- [yedoma::keygen::fourth]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.fourth
  (c : gates.Builder) (p : profile.Profile) (s : Std.Usize)
  (first : keygen.First)
  (made : ((alloc.vec.Vec seed_engine.program.Wire) × (alloc.vec.Vec
  seed_engine.program.Public))) (tops : Std.Usize) :
  Result (keygen.Slot × gates.Builder)
  := do
  let c1 ← gates.Builder.turn_to c s
  let (picks, p1) ←
    seed_engine.program.Program.picks c1.program first.count tops
  let (v, v1) := made
  let s1 := alloc.vec.Vec.deref v
  let (digits, c2) ← keygen.low_digits { c1 with program := p1 } s1 picks tops
  let s2 := alloc.vec.Vec.deref v1
  let digits1 ←
    alloc.vec.Vec.extend_from_slice
      seed_engine.program.Public.Insts.CoreCloneClone digits s2
  if p.slots > 1#usize
  then
    let i ← lift (UScalar.cast_fromBool .U32 (s > 0#usize))
    let ((here, kept), c3) ←
      keygen.again c2 seed_engine.program.Ring.Residue first.count tops i
    let i1 := alloc.vec.Vec.len kept
    let i2 ← i1 - 1#usize
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) kept i2
    let i3 ← tops + 1#usize
    let i4 ← 1#u32 <<< p.slots
    let i5 ← i4 - 1#u32
    let i6 ← 1#u32 <<< s
    let i7 ← lift (i5 ^^^ i6)
    let ((here1, kept1), c4) ←
      keygen.again c3 seed_engine.program.Ring.Short first.count i3 i7
    let s3 := alloc.vec.Vec.deref kept1
    let v2 ← keygen.by_slot s3 s
    ok
      ({
         count := first.count,
         lines := first.lines,
         trits := first.trits,
         opened := first.opened,
         picks,
         digits := digits1,
         long := (some (here, w)),
         short := (some (here1, v2))
       }, c4)
  else
    ok
      ({
         count := first.count,
         lines := first.lines,
         trits := first.trits,
         opened := first.opened,
         picks,
         digits := digits1,
         long := none,
         short := none
       }, c2)

/-- [yedoma::keygen::steady]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.steady_loop.body
  (c : gates.Builder) (slots : Slice keygen.Slot) (tops : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ← Slice.index_usize slots s
    let s2 := alloc.vec.Vec.deref s1.digits
    let i ← layout.latest c s2
    let i1 ← tops + 1#usize
    ok (cont (iter1, out && (i <= i1)))

/-- [yedoma::keygen::steady]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.steady_loop
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (slots : Slice keygen.Slot) (tops : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => keygen.steady_loop.body c slots tops iter1 out1)
    (iter, out)

/-- [yedoma::keygen::steady]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.steady
  (c : gates.Builder) (slots : Slice keygen.Slot) (tops : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len slots
  keygen.steady_loop { start := 0#usize, «end» := i } c slots tops (tops >
    3#usize)

/-- [yedoma::keygen::calls]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.calls_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals) (iter : core.ops.range.Range Std.Usize)
  (c : gates.Builder) (d : deal.Dealing) (made : alloc.vec.Vec keygen.First) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    deal.Dealing × (alloc.vec.Vec keygen.First)) (gates.Builder × deal.Dealing
    × (alloc.vec.Vec keygen.First)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, d, made))
  | some s1 =>
    let (f, c1, d1) ←
      keygen.first c d
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } s1
    let made1 ← alloc.vec.Vec.push made f
    ok (cont (iter1, c1, d1, made1))

/-- [yedoma::keygen::calls]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.calls_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (s : sealed.Seals) (c : gates.Builder)
  (d : deal.Dealing) (made : alloc.vec.Vec keygen.First) :
  Result (gates.Builder × deal.Dealing × (alloc.vec.Vec keygen.First))
  := do
  loop
    (fun (iter1, c1, d1, made1) => keygen.calls_loop0.body i i1 i2 i3 i4 i5 b
      b1 b2 s iter1 c1 d1 made1)
    (iter, c, d, made)

/-- [yedoma::keygen::calls]: loop body 1:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.calls_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool)
  (s : sealed.Seals)
  (folded : alloc.vec.Vec ((alloc.vec.Vec seed_engine.program.Wire) ×
  (alloc.vec.Vec seed_engine.program.Public))) (tops : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : gates.Builder)
  (made : alloc.vec.Vec keygen.First) (slots : alloc.vec.Vec keygen.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Builder ×
    (alloc.vec.Vec keygen.First) × (alloc.vec.Vec keygen.Slot)) (gates.Builder
    × (alloc.vec.Vec keygen.Slot)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, slots))
  | some s1 =>
    let (next, made1) ← alloc.vec.Vec.remove Global made 0#usize
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ((alloc.vec.Vec seed_engine.program.Wire) × (alloc.vec.Vec
        seed_engine.program.Public))) folded s1
    let (s2, c1) ←
      keygen.fourth c
        {
          n := i,
          f := i1,
          m := i2,
          t := i3,
          approvers := i4,
          slots := i5,
          fixed := b,
          flat := b1,
          approval := b2,
          seals := s
        } s1 next p tops
    let slots1 ← alloc.vec.Vec.push slots s2
    ok (cont (iter1, c1, made1, slots1))

/-- [yedoma::keygen::calls]: loop 1:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.calls_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (s : sealed.Seals) (c : gates.Builder)
  (made : alloc.vec.Vec keygen.First)
  (folded : alloc.vec.Vec ((alloc.vec.Vec seed_engine.program.Wire) ×
  (alloc.vec.Vec seed_engine.program.Public))) (tops : Std.Usize)
  (slots : alloc.vec.Vec keygen.Slot) :
  Result (gates.Builder × (alloc.vec.Vec keygen.Slot))
  := do
  loop
    (fun (iter1, c1, made1, slots1) => keygen.calls_loop1.body i i1 i2 i3 i4 i5
      b b1 b2 s folded tops iter1 c1 made1 slots1)
    (iter, c, made, slots)

/-- [yedoma::keygen::calls]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.calls
  (p : profile.Profile) (terms : seed_engine.keys.Terms) (code : profile.Code)
  :
  Result (core.result.Result (seed_engine.program.Plan × keygen.Layout)
    seed_engine.Abort)
  := do
  let i ← 1#u32 <<< p.n
  let all ← i - 1#u32
  let i1 ← p.f + 1#usize
  let narrow ← profile.panel all 0#usize i1
  let parties ←
    sealed.Profile.guarded p
      {
        preparers := all,
        outsiders := 0#u32,
        wide := all,
        narrow,
        folds := (¬ p.flat)
      } all
  let c ← gates.Builder.new terms parties
  let d ← deal.Dealing.new code all
  let c1 ← sealed.Profile.guard p c all
  let (c2, d1, made) ←
    keygen.calls_loop0 { start := 0#usize, «end» := p.slots } p.n p.f 
      p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals c1 d
      (alloc.vec.Vec.new keygen.First)
  let (d2, c3) ← deal.Dealing.open d1 c2 false 1#usize
  let (d3, c4) ← deal.Dealing.open d2 c3 true 4#usize
  let s := alloc.vec.Vec.deref made
  let ((folded, tops), c5) ← keygen.all_folds c4 d3 code s
  let (c6, slots) ←
    keygen.calls_loop1 { start := 0#usize, «end» := p.slots } p.n p.f 
      p.m p.t p.approvers p.slots p.fixed p.flat p.approval p.seals c5 made
      folded tops (alloc.vec.Vec.new keygen.Slot)
  let s1 := alloc.vec.Vec.deref slots
  let b ← keygen.steady c6 s1 tops
  if b
  then
    let c7 ← gates.Builder.turn_to c6 0#usize
    let (bits, p1) ←
      seed_engine.program.Program.source c7.program
        seed_engine.program.Family.All seed_engine.program.Ring.Bit 256#usize
    let f ← seed_engine.program.Form.impl.linear bits
    let i2 ← tops + 1#usize
    let (rho, p2) ← seed_engine.program.Program.open p1 f narrow i2
    let i3 ← p.f + 1#usize
    let i4 ← tops + 2#usize
    let (t, c8) ← layout.pieces { c7 with program := p2 } p.n i3 profile.LOW i4
    let r ← seed_engine.program.Program.finish c8.program
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (val,
        { code, dealing := d3, slots, tops, rho, t }))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (seed_engine.program.Plan × keygen.Layout) (core.convert.FromSame
        seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::keygen::program]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.program
  (p : profile.Profile) (terms : seed_engine.keys.Terms) :
  Result (core.result.Result (seed_engine.program.Plan × keygen.Layout)
    seed_engine.Abort)
  := do
  let b ← profile.Profile.valid p
  if b
  then
    let b1 ← profile.Profile.fits p terms
    if b1
    then
      let o ← profile.Code.of p.f p.n
      match o with
      | none => ok (core.result.Result.Err seed_engine.Abort.Order)
      | some code => keygen.calls p terms code
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::keygen::joined]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.joined_loop.body
  (trits : Slice Std.U32) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize trits i
    let i2 ← n + i
    let i3 ← Slice.index_usize trits i2
    let i4 ← mldsa.ring.mul 3#u32 i3
    let i5 ← mldsa.ring.add i1 i4
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i
    let v1 := index_mut_back i5
    let out1 := deref_mut_back v1
    ok (cont (iter1, out1))

/-- [yedoma::keygen::joined]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.joined_loop
  (iter : core.ops.range.Range Std.Usize) (trits : Slice Std.U32)
  (n : Std.Usize) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => keygen.joined_loop.body trits n iter1 out1)
    (iter, out)

/-- [yedoma::keygen::joined]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.joined
  (trits : Slice Std.U32) (n : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  keygen.joined_loop { start := 0#usize, «end» := n } trits n out

/-- [yedoma::keygen::spread]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.spread_loop0.body
  (constant : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (form : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let i1 ← Slice.index_usize form i
    let i2 ← mldsa.ring.sub constant i1
    let s ← Slice.update form i i2
    ok (cont (iter1, s))

/-- [yedoma::keygen::spread]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.spread_loop0
  (iter : core.ops.range.Range Std.Usize) (form : Slice Std.U32)
  (constant : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, form1) => keygen.spread_loop0.body constant iter1 form1)
    (iter, form)

/-- [yedoma::keygen::spread]: loop body 1:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.spread_loop1.body
  (all : Slice Std.U32) (count1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (form : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let i1 ← i % count1
    let i2 ← Slice.index_usize form i1
    let i3 ← Slice.index_usize all i
    let i4 ← i / count1
    let i5 ← 4#usize * i4
    let i6 ← 1#u32 <<< i5
    let i7 ← mldsa.ring.mul i3 i6
    let i8 ← mldsa.ring.add i2 i7
    let i9 ← i % count1
    let s ← Slice.update form i9 i8
    ok (cont (iter1, s))

/-- [yedoma::keygen::spread]: loop 1:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.spread_loop1
  (iter : core.ops.range.Range Std.Usize) (form : Slice Std.U32)
  (all : Slice Std.U32) (count1 : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, form1) => keygen.spread_loop1.body all count1 iter1 form1)
    (iter, form)

/-- [yedoma::keygen::spread]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.spread
  (form : Slice Std.U32) (constant : Std.U32) (all : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let count1 := Slice.len form
  let form1 ←
    keygen.spread_loop0 { start := 0#usize, «end» := count1 } form constant
  let i := Slice.len all
  keygen.spread_loop1 { start := 0#usize, «end» := i } form1 all count1

/-- [yedoma::keygen::kept_lanes]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.kept_lanes_loop.body
  (run : seed_engine.run.Run) (i : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Public)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some lane =>
    let i1 := alloc.vec.Vec.len out
    if i1 < i
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          seed_engine.program.Public) v { start := 6#usize }
      let i2 ←
        layout.number seed_engine.run.Run.Insts.YedomaSignShown run s lane
      if i2 != 0#u32
      then
        let i3 ← lift (UScalar.cast .U32 lane)
        let out1 ← alloc.vec.Vec.push out i3
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [yedoma::keygen::kept_lanes]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.kept_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (i : Std.Usize) (v : alloc.vec.Vec seed_engine.program.Public)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.kept_lanes_loop.body run i v iter1 out1)
    (iter, out)

/-- [yedoma::keygen::kept_lanes]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.kept_lanes
  (run : seed_engine.run.Run) (l : keygen.Slot) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 l.count
  let l1 ← Array.index_usize l.lines 1#usize
  let i ← deal.Lines.count l1
  keygen.kept_lanes_loop { start := 0#usize, «end» := i } run l.count 
    l.digits out

/-- [yedoma::keygen::at_lanes]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.at_lanes_loop.body
  (drawn : Slice Std.U32) (kept : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize kept i
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← Slice.index_usize drawn i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [yedoma::keygen::at_lanes]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.at_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (drawn : Slice Std.U32)
  (kept : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.at_lanes_loop.body drawn kept iter1 out1)
    (iter, out)

/-- [yedoma::keygen::at_lanes]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.at_lanes
  (drawn : Slice Std.U32) (kept : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len kept
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len kept
  keygen.at_lanes_loop { start := 0#usize, «end» := i1 } drawn kept out

/-- [yedoma::keygen::short_points]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.short_points_loop.body
  (run : seed_engine.run.Run) (v : alloc.vec.Vec seed_engine.program.Public)
  (kept : Slice Std.U32) (sums : Slice Std.U32) (constant : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize kept i
    let lane ← lift (UScalar.cast .Usize i1)
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        seed_engine.program.Public) v { «end» := 6#usize }
    let i2 ← layout.number seed_engine.run.Run.Insts.YedomaSignShown run s i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        seed_engine.program.Public) v { start := 6#usize }
    let i3 ←
      layout.number seed_engine.run.Run.Insts.YedomaSignShown run s1 lane
    let i4 ← 64#u32 * i3
    let fold ← i2 + i4
    let i5 ← seed_engine.fp.reduce fold
    let i6 ← seed_engine.fp.sub i5 constant
    let i7 ← Slice.index_usize sums lane
    let i8 ← seed_engine.fp.sub i6 i7
    let out1 ← alloc.vec.Vec.push out i8
    ok (cont (iter1, out1))

/-- [yedoma::keygen::short_points]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.short_points_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Public) (kept : Slice Std.U32)
  (sums : Slice Std.U32) (constant : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.short_points_loop.body run v kept sums
      constant iter1 out1)
    (iter, out)

/-- [yedoma::keygen::short_points]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.short_points
  (run : seed_engine.run.Run) (l : keygen.Slot) (kept : Slice Std.U32)
  (sums : Slice Std.U32) (constant : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 l.count
  keygen.short_points_loop { start := 0#usize, «end» := l.count } run 
    l.digits kept sums constant out

/-- [yedoma::keygen::moved_to]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.moved_to_loop.body
  (run : seed_engine.run.Run) (slots : Slice keygen.Slot) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ← Slice.index_usize slots s
    match s1.short with
    | none => ok (cont (iter1, out))
    | some p =>
      let (_, moved) := p
      let w ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Wire) moved r
      let s2 ← seed_engine.run.Run.residues run w
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s2
      ok (cont (iter1, out1))

/-- [yedoma::keygen::moved_to]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.moved_to_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (slots : Slice keygen.Slot) (r : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.moved_to_loop.body run slots r iter1 out1)
    (iter, out)

/-- [yedoma::keygen::moved_to]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.moved_to
  (run : seed_engine.run.Run) (slots : Slice keygen.Slot) (r : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len slots
  keygen.moved_to_loop { start := 0#usize, «end» := i } run slots r out

/-- [yedoma::keygen::salts_of]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.salts_of_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (salts : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × Bool) ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (salts, good))
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    if good && (i = 64#usize)
    then
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) salts j
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let v1 ← Slice.index_usize messages j
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let a1 := to_slice_mut_back s2
      let salts1 := index_mut_back a1
      ok (cont (iter1, salts1, true))
    else ok (cont (iter1, salts, false))

/-- [yedoma::keygen::salts_of]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.salts_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (salts : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool)
  := do
  loop
    (fun (iter1, salts1, good1) => keygen.salts_of_loop.body messages iter1
      salts1 good1)
    (iter, salts, good)

/-- [yedoma::keygen::salts_of]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.salts_of
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len messages
  let salts ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let i1 := Slice.len messages
  let (salts1, good) ←
    keygen.salts_of_loop { start := 0#usize, «end» := i1 } messages salts true
  if good
  then ok (some salts1)
  else ok none

/-- [yedoma::keygen::stand_in]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.stand_in
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← profile.Profile.encode profile1
  let s ← lift (Array.to_slice a)
  let v ← seed_engine.keys.Terms.encode terms
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "yedoma/profile") s2

/-- [yedoma::keygen::seed_of]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.seed_of_loop.body
  (words : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i1, «end» := i3 }
    let i4 ← Slice.index_usize words i
    let a ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [yedoma::keygen::seed_of]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.seed_of_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.seed_of_loop.body words iter1 out1)
    (iter, out)

/-- [yedoma::keygen::seed_of]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.seed_of
  (words : Slice Std.U64) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  keygen.seed_of_loop { start := 0#usize, «end» := 4#usize } words out

/-- [yedoma::keygen::group]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.group_loop.body
  (t : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (polys : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done polys)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize polys i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) t { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [yedoma::keygen::group]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.group_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice Std.U32)
  (polys : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, polys1) => keygen.group_loop.body t iter1 polys1)
    (iter, polys)

/-- [yedoma::keygen::group]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.group
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms)
  (last : Array Std.U8 64#usize) (rho : Slice Std.U64) (t : Slice Std.U32) :
  Result (Option key.Group)
  := do
  let kid ← seed_engine.name.key_name last
  let a := Array.repeat 256#usize 0#u32
  let polys := Array.repeat 6#usize a
  let polys1 ← keygen.group_loop { start := 0#usize, «end» := 6#usize } t polys
  let a1 ← keygen.seed_of rho
  key.Group.new profile1 terms.holders kid a1 polys1

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::begin]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.begin
  (profile1 : profile.Profile) (keys : seed_engine.keys.Keys)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let r ← keygen.program profile1 keys.terms
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plan, layout1) := val
    let a ← keygen.stand_in profile1 keys.terms
    let salt ← seed_engine.name.Salt.draw keys a fresh
    let a1 ← seed_engine.name.Salt.impl.bytes salt
    let s ← lift (Array.to_slice a1)
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let z ← seed_engine.keys.Keys.digest keys
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 ← lift (Array.to_slice a2)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let z1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 := alloc.vec.Vec.with_capacity Std.U32 profile.KEY
    let z2 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
    let v2 := alloc.vec.Vec.with_capacity Std.U32 profile.KEY
    let z3 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
    ok (core.result.Result.Ok
      ({
         profile := profile1,
         terms := keys.terms,
         setup := z1,
         me := keys.me,
         layout := layout1,
         waiting := (some (salt, plan)),
         run := none,
         drawn :=
           (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.U32))),
         kept := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
         long := z2,
         short := z3
       }, out))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::new]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.new
  (profile1 : profile.Profile)
  (t : (seed_engine.keys.Keys × (Option (Slice Std.U8)) × (Slice (alloc.vec.Vec
  Std.U8)))) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (keys, dealer, kems) := t
  let b ← sealed.Profile.sealed profile1
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let b1 ← key.recorded keys dealer kems
    let b2 ← seed_engine.sealed.Keys.sealed keys
    let s ← seed_engine.keys.Keys.family keys
    let b3 ← core.slice.Slice.is_empty s
    if (b1 && (¬ b2)) && b3
    then keygen.Keygen.begin profile1 keys fresh
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::sealed]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.sealed
  (profile1 : profile.Profile)
  (t : (seed_engine.keys.Keys × (Option (Slice Std.U8)) × (Slice (alloc.vec.Vec
  Std.U8)))) (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × seed_engine.keys.Keys)
  := do
  let (keys, dealer, kems) := t
  let b ← key.recorded keys dealer kems
  if b
  then
    let b1 ← sealed.Profile.sealed profile1
    if b1
    then
      let b2 ← seed_engine.sealed.Keys.sealed keys
      if b2
      then
        let r ← keygen.Keygen.begin profile1 keys fresh
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (party1, _) := val
          let kid ← keygen.stand_in profile1 keys.terms
          let (r1, k) ← seed_engine.name.Salt.sealed keys kid kid fresh
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let a ← seed_engine.name.Salt.impl.bytes val1
            let s ← lift (Array.to_slice a)
            let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            let (o, o1) := core.option.Option.take party1.waiting
            match o with
            | none =>
              ok (core.result.Result.Ok ({ party1 with waiting := o1 }, out),
                k)
            | some p =>
              let (_, plan) := p
              ok (core.result.Result.Ok
                ({ party1 with waiting := (some (val1, plan)) }, out), k)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r2, k)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              seed_engine.Abort) residual
          ok (r1, keys)
      else ok (core.result.Result.Err seed_engine.Abort.Order, keys)
    else ok (core.result.Result.Err seed_engine.Abort.Order, keys)
  else ok (core.result.Result.Err seed_engine.Abort.Order, keys)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::side]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.Keygen.side_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (s1 : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s1)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize s1 i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := i1, «end» := i3 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
    let a1 := to_slice_mut_back s3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::side]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.Keygen.side_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (s1 : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, s11) => keygen.Keygen.side_loop0.body z iter1 s11)
    (iter, s1)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::side]: loop body 1:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.Keygen.side_loop1.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (t : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (form : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let a ← Array.index_usize t i1
    let i3 ← Array.index_usize a i2
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i4 ← profile.KEY - profile.LOW
    let i5 ← i4 + i
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i5
    let i7 ← mldsa.ring.add i3 i6
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) form
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 i
    let v2 := index_mut_back i7
    let form1 := deref_mut_back v2
    ok (cont (iter1, form1))

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::side]: loop 1:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.Keygen.side_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (t : Array (Array Std.U32 256#usize) 6#usize)
  (form : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, form1) => keygen.Keygen.side_loop1.body z t iter1 form1)
    (iter, form)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::side]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.side
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × seed_engine.run.Run)
  := do
  let s ← seed_engine.run.Run.public_bits run self.layout.rho
  let a ← keygen.seed_of s
  let (a1, whole) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 a
  if whole
  then
    let a2 := Array.repeat 256#usize 0#u32
    let s1 := Array.repeat 5#usize a2
    let a3 := Array.repeat 256#usize 0#u32
    let t := Array.repeat 6#usize a3
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 profile.LOW
    let form ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let s11 ←
      keygen.Keygen.side_loop0 { start := 0#usize, «end» := 5#usize } 
        self.long s1
    let s2 ← lift (Array.to_slice s11)
    let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut t)
    let s4 ← mldsa.ring.Matrix.times a1 s2 s3
    let t1 := to_slice_mut_back s4
    let form1 ←
      keygen.Keygen.side_loop1 { start := 0#usize, «end» := profile.LOW }
        self.long t1 form
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) s11
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) t1
    let s5 := alloc.vec.Vec.deref self.layout.t
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) form1
    let s6 := alloc.vec.Vec.deref v1
    let run1 ← layout.give_pieces run s5 s6
    ok (core.result.Result.Ok (), run1)
  else ok (core.result.Result.Err seed_engine.Abort.Test, run)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::residues_in]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.residues_in
  (self : keygen.Keygen) (run : seed_engine.run.Run) (s : Std.Usize) :
  Result (keygen.Keygen × seed_engine.run.Run)
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keygen.Slot)
      self.layout.slots s
  let i ← lines.short_constant self.layout.code
  let constant ← seed_engine.fp.add i 4#u32
  let l1 ← Array.index_usize l.lines 1#usize
  let sums ← deal.Dealing.mixed self.layout.dealing run l1
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) self.kept s
  let s1 := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) sums
  let s2 := alloc.vec.Vec.deref v1
  let points ← keygen.short_points run l s1 s2 constant
  match l.long with
  | none =>
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.short
    let s3 := alloc.vec.Vec.deref points
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v2 s3
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) points
    let z := deref_mut_back v3
    ok ({ self with short := z }, run)
  | some p =>
    match l.short with
    | none =>
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) self.short
      let s3 := alloc.vec.Vec.deref points
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v2 s3
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) points
      let z := deref_mut_back v3
      ok ({ self with short := z }, run)
    | some p1 =>
      let (_, moved) := p
      let (here, _) := p1
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) self.long
      let s3 ← seed_engine.run.Run.residues run moved
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v2 s3
      let run1 ← seed_engine.run.Run.give_residues run here points
      let z := deref_mut_back v3
      ok ({ self with long := z }, run1)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::residues]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.Keygen.residues_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Keygen ×
    seed_engine.run.Run) (keygen.Keygen × seed_engine.run.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, run))
  | some s =>
    let (self1, run1) ← keygen.Keygen.residues_in self run s
    ok (cont (iter1, self1, run1))

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::residues]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.Keygen.residues_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (run : seed_engine.run.Run) :
  Result (keygen.Keygen × seed_engine.run.Run)
  := do
  loop
    (fun (iter1, self1, run1) => keygen.Keygen.residues_loop.body iter1 self1
      run1)
    (iter, self, run)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::residues]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.residues
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result (keygen.Keygen × seed_engine.run.Run)
  := do
  let i := alloc.vec.Vec.len self.layout.slots
  keygen.Keygen.residues_loop { start := 0#usize, «end» := i } self run

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::pick_in]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.pick_in
  (self : keygen.Keygen) (run : seed_engine.run.Run) (s : Std.Usize) :
  Result (Bool × keygen.Keygen × seed_engine.run.Run)
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keygen.Slot)
      self.layout.slots s
  let kept ← keygen.kept_lanes run l
  let i := alloc.vec.Vec.len kept
  if i < l.count
  then ok (false, self, run)
  else
    let z ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) self.drawn s
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref kept
    let points ← keygen.at_lanes s1 s2
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 kept
    let run1 ← seed_engine.run.Run.give_picks run l.picks v1
    let (z1, run2) ←
      match l.long with
      | none =>
        do
        let (v2, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) self.long
        let s3 := alloc.vec.Vec.deref points
        let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v2 s3
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) points
        let z2 := deref_mut_back v3
        ok (z2, run1)
      | some p =>
        do
        let (here, _) := p
        let run3 ← seed_engine.run.Run.give_residues run1 here points
        ok (self.long, run3)
    let v2 ← alloc.vec.Vec.push self.kept kept
    ok (true, { self with kept := v2, long := z1 }, run2)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::pick]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.Keygen.pick_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (run : seed_engine.run.Run) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Keygen ×
    seed_engine.run.Run × Bool) (keygen.Keygen × seed_engine.run.Run × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, run, good))
  | some s =>
    if good
    then
      let (good1, self1, run1) ← keygen.Keygen.pick_in self run s
      ok (cont (iter1, self1, run1, good1))
    else ok (cont (iter1, self, run, false))

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::pick]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.Keygen.pick_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (run : seed_engine.run.Run) (good : Bool) :
  Result (keygen.Keygen × seed_engine.run.Run × Bool)
  := do
  loop
    (fun (iter1, self1, run1, good1) => keygen.Keygen.pick_loop.body iter1
      self1 run1 good1)
    (iter, self, run, good)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::pick]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.pick
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  let i := alloc.vec.Vec.len self.layout.slots
  let (self1, run1, good) ←
    keygen.Keygen.pick_loop { start := 0#usize, «end» := i } self run true
  if good
  then
    let v ← alloc.vec.Vec.clear Global self1.drawn
    ok (core.result.Result.Ok (), { self1 with drawn := v }, run1)
  else ok (core.result.Result.Err seed_engine.Abort.Test, self1, run1)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::absorb]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.Keygen.absorb_loop.body
  (i : Std.Usize) (d : deal.Dealing) (v : alloc.vec.Vec keygen.Slot)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (numbers : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
    (seed_engine.run.Run × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (run, numbers))
  | some s =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keygen.Slot) v
        s
    let s1 := alloc.vec.Vec.deref l.opened
    let shift ← layout.opened run s1
    let l1 ← Array.index_usize l.lines 0#usize
    let s2 := alloc.vec.Vec.deref shift
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut numbers)
    let (run1, s4) ← deal.Dealing.absorb d run i l1 s2 s3
    let numbers1 := deref_mut_back s4
    ok (cont (iter1, run1, numbers1))

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::absorb]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.Keygen.absorb_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (d : deal.Dealing)
  (v : alloc.vec.Vec keygen.Slot) (run : seed_engine.run.Run)
  (numbers : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) :
  Result (seed_engine.run.Run × (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))))
  := do
  loop
    (fun (iter1, run1, numbers1) => keygen.Keygen.absorb_loop.body i d v iter1
      run1 numbers1)
    (iter, run, numbers)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::absorb]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.absorb
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result seed_engine.run.Run
  := do
  let numbers ← deal.Dealing.blank self.layout.dealing
  let i := alloc.vec.Vec.len self.layout.slots
  let (run1, numbers1) ←
    keygen.Keygen.absorb_loop { start := 0#usize, «end» := i } self.me
      self.layout.dealing self.layout.slots run numbers
  let s := alloc.vec.Vec.deref numbers1
  deal.Dealing.enter self.layout.dealing run1 self.me true s

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::candidates_in]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.candidates_in
  (self : keygen.Keygen) (run : seed_engine.run.Run) (s : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice keygen.Slot)
      self.layout.slots s
  let l1 ← Array.index_usize l.lines 1#usize
  let n ← deal.Lines.count l1
  let (a, squares, cubes) := l.trits
  let s1 ← seed_engine.run.Run.residues run a
  let s2 ← seed_engine.run.Run.residues run squares
  let s3 ← seed_engine.run.Run.public_residues run cubes
  let i ← 2#usize * n
  let r ← seed_engine.roots.trits s1 s2 s3 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) val
    let s4 := alloc.vec.Vec.deref v
    let all ← keygen.joined s4 n
    let l2 ← Array.index_usize l.lines 0#usize
    let form ← deal.Dealing.mixed self.layout.dealing run l2
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) form
    let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i1 ← lines.key_constant self.layout.code
    let i2 ← mldsa.ring.sub 279620#u32 i1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) all
    let s6 := alloc.vec.Vec.deref v2
    let s7 ← keygen.spread s5 i2 s6
    let s8 := alloc.vec.Vec.deref l.opened
    let v3 := deref_mut_back1 s7
    let form1 := deref_mut_back v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) form1
    let s9 := alloc.vec.Vec.deref v4
    let run1 ← layout.give_pieces run s8 s9
    let v5 ← alloc.vec.Vec.push self.drawn all
    ok (core.result.Result.Ok (), { self with drawn := v5 }, run1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self, run)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::candidates]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.Keygen.candidates_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (run : seed_engine.run.Run) (out : core.result.Result Unit seed_engine.Abort)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Keygen ×
    seed_engine.run.Run × (core.result.Result Unit seed_engine.Abort))
    ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self, run))
  | some s =>
    let b ← core.result.Result.is_err out
    if b
    then ok (cont (iter1, self, run, out))
    else
      let (out1, self1, run1) ← keygen.Keygen.candidates_in self run s
      ok (cont (iter1, self1, run1, out1))

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::candidates]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.Keygen.candidates_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (run : seed_engine.run.Run) (out : core.result.Result Unit seed_engine.Abort)
  :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  loop
    (fun (iter1, self1, run1, out1) => keygen.Keygen.candidates_loop.body iter1
      self1 run1 out1)
    (iter, self, run, out)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::candidates]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.candidates
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  let i := alloc.vec.Vec.len self.layout.slots
  keygen.Keygen.candidates_loop { start := 0#usize, «end» := i } self run
    (core.result.Result.Ok ())

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::work]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.work
  (self : keygen.Keygen) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  let done1 ← seed_engine.run.Run.impl.done run
  if done1 = 0#usize
  then
    let s ←
      lift (Array.to_slice
        (Std.Array.empty (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
    let run1 ← deal.Dealing.enter self.layout.dealing run self.me false s
    ok (core.result.Result.Ok (), self, run1)
  else
    if done1 = 2#usize
    then
      let (r, self1, run1) ← keygen.Keygen.candidates self run
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (), self1, run1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, self1, run1)
    else
      if done1 = 3#usize
      then
        let run1 ← keygen.Keygen.absorb self run
        ok (core.result.Result.Ok (), self, run1)
      else
        if done1 = self.layout.tops
        then
          let (r, self1, run1) ← keygen.Keygen.pick self run
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (), self1, run1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame seed_engine.Abort) residual
            ok (r1, self1, run1)
        else
          let i ← self.layout.tops + 1#usize
          if done1 = i
          then
            let (self1, run1) ← keygen.Keygen.residues self run
            ok (core.result.Result.Ok (), self1, run1)
          else
            let i1 ← self.layout.tops + 2#usize
            if done1 = i1
            then
              let (r, run1) ← keygen.Keygen.side self run
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok (), self, run1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame seed_engine.Abort) residual
                ok (r1, self, run1)
            else ok (core.result.Result.Ok (), self, run)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::round]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.round
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys) (reply : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (o, o1) := core.option.Option.take self.run
  let r ← core.option.Option.ok_or o seed_engine.Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, val1) ← seed_engine.run.Run.take val keys reply
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, self1, val2) ← keygen.Keygen.work { self with run := o1 } val1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r3, val3) ← seed_engine.run.Run.send val2 keys
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          ok (core.result.Result.Ok val4, { self1 with run := (some val3) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r4, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r2, { self with run := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, { self with run := o1 })

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::join]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.join
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (plan : seed_engine.program.Plan)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let r ← seed_engine.name.Request.decode incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val.body
    if b
    then
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let r1 ← seed_engine.run.Run.start keys salt val s plan
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (run, out) := val1
        ok (core.result.Result.Ok out, { self with run := (some run) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
        ok (r2, self)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::next]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.next
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (waiting, o) := core.option.Option.take self.waiting
  let z ← seed_engine.keys.Keys.digest keys
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.setup
  let s1 := alloc.vec.Vec.deref v
  let b ← seed_engine.hash.same s s1
  if b
  then
    match waiting with
    | none => keygen.Keygen.round { self with waiting := o } keys incoming
    | some p =>
      let (salt, plan) := p
      keygen.Keygen.join { self with waiting := o } keys salt plan incoming
  else
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with waiting := o })

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::step]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.step
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (out, self1) ← keygen.Keygen.next self keys incoming
  let b ← core.result.Result.is_err out
  if b
  then
    let z ←
      zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self1.long
    let z1 ←
      zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self1.short
    ok (out,
      {
        self1
          with
          run := none,
          drawn :=
            (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.U32))),
          long := z,
          short := z1
      })
  else ok (out, self1)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::waits_for_verdict]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.waits_for_verdict (self : keygen.Keygen) : Result Bool := do
  match self.run with
  | none => ok false
  | some run => seed_engine.run.Run.waits_for_verdict run

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::finish]: loop body 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop_body]
def _root_.yedoma.keygen.Keygen.finish_loop.body
  (v : alloc.vec.Vec keygen.Slot)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (run : seed_engine.run.Run)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some r =>
    let points := alloc.vec.Vec.with_capacity Std.U32 profile.KEY
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v2
    let points1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 points s
    let s1 := alloc.vec.Vec.deref v
    let points2 ← keygen.moved_to run s1 r points1
    let v3 ← alloc.vec.Vec.push v1 points2
    ok (cont (iter1, v3))

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::finish]: loop 0:
    Source: 'yedoma/src/keygen.rs' -/
@[rust_loop]
def _root_.yedoma.keygen.Keygen.finish_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec keygen.Slot)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (run : seed_engine.run.Run)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v2) => keygen.Keygen.finish_loop.body v z run iter1 v2)
    (iter, v1)

/-- [yedoma::keygen::{yedoma::keygen::Keygen}::finish]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Keygen.finish
  (self : keygen.Keygen) (reply : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let (o, _) := core.option.Option.take self.run
  let r ← core.option.Option.ok_or o seed_engine.Abort.Order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, val1) ← seed_engine.run.Run.finish val reply
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      let s := alloc.vec.Vec.deref self.layout.t
      let t ← layout.opened val1 s
      let s1 ← seed_engine.run.Run.public_bits val1 self.layout.rho
      let s2 := alloc.vec.Vec.deref t
      let o1 ← keygen.group self.profile self.terms val2 s1 s2
      let r2 ← core.option.Option.ok_or o1 seed_engine.Abort.Test
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) self.long
        let s3 := alloc.vec.Vec.deref v
        let long ← alloc.slice.Slice.to_vec core.clone.CloneU32 s3
        let a := Array.repeat 64#usize 0#u8
        let i := alloc.vec.Vec.len self.layout.slots
        let v1 ←
          keygen.Keygen.finish_loop { start := 0#usize, «end» := i }
            self.layout.slots self.short val1 (alloc.vec.Vec.new (alloc.vec.Vec
            Std.U32))
        let v2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.setup
        let s4 := alloc.vec.Vec.deref v2
        let share ←
          key.Share.bind
            {
              group := val3,
              me := self.me,
              long,
              short := v1,
              origin := seed_engine.keys.Origin.Run,
              setup := a
            } seed_engine.keys.Origin.Run s4
        ok (core.result.Result.Ok share)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Share (core.convert.FromSame seed_engine.Abort) residual

/-- [yedoma::keygen::{yedoma::keygen::Host}::new]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Host.new
  (profile1 : profile.Profile) (terms : seed_engine.keys.Terms)
  (setup : Array Std.U8 64#usize) :
  Result (core.result.Result keygen.Host seed_engine.Abort)
  := do
  let r ← keygen.program profile1 terms
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plan, _) := val
    ok (core.result.Result.Ok
      { profile := profile1, terms, setup, plan := (some plan), relay := none })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Host (core.convert.FromSame seed_engine.Abort) residual

/-- [yedoma::keygen::{yedoma::keygen::Host}::round]:
    Source: 'yedoma/src/keygen.rs' -/
def _root_.yedoma.keygen.Host.round
  (self : keygen.Host) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × keygen.Host)
  := do
  match self.relay with
  | none =>
    let (o, o1) := core.option.Option.take self.plan
    let r ← core.option.Option.ok_or o seed_engine.Abort.Order
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len messages
      if i != self.terms.n
      then
        ok (core.result.Result.Err seed_engine.Abort.Order,
          { self with plan := o1 })
      else
        let o2 ← keygen.salts_of messages
        let r1 ← core.option.Option.ok_or o2 seed_engine.Abort.Malformed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let kid ← keygen.stand_in self.profile self.terms
          let i1 ← 1#u32 <<< self.terms.n
          let i2 ← i1 - 1#u32
          let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let a ←
            seed_engine.name.Request.name
              {
                kid,
                setup := self.setup,
                preparers := i2,
                outsiders := 0#u32,
                body := (alloc.vec.Vec.new Std.U8),
                salts := val1
              } s
          let r2 ← seed_engine.relay.Relay.new val a
          let v ←
            seed_engine.name.Request.encode
              {
                kid,
                setup := self.setup,
                preparers := i2,
                outsiders := 0#u32,
                body := (alloc.vec.Vec.new Std.U8),
                salts := val1
              }
          let v1 ←
            alloc.vec.from_elem (core.clone.CloneallocvecVec
              core.clone.CloneU8) v self.terms.n
          ok (core.result.Result.Ok v1,
            { self with plan := o1, relay := (some r2) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let out ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              seed_engine.Abort) residual
          ok (out, { self with plan := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let out ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (out, { self with plan := o1 })
  | some relay =>
    let (out, relay1) ← seed_engine.relay.Relay.round relay messages
    let b ← core.result.Result.is_err out
    if b
    then ok (out, { self with relay := none })
    else ok (out, { self with relay := (some relay1) })

end yedoma
