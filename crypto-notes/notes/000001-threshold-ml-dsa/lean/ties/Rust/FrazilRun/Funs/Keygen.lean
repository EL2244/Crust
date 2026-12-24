-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRun.Types
import Rust.FrazilRun.Funs.Profile
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : frazil.Ext]

/-- [frazil::keygen::salts]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.salts_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × Bool) ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let v ← Slice.index_usize messages j
    let i := alloc.vec.Vec.len v
    if i = 64#usize
    then
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) out j
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let v1 ← Slice.index_usize messages j
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let a1 := to_slice_mut_back s2
      let out1 := index_mut_back a1
      ok (cont (iter1, out1, good))
    else ok (cont (iter1, out, false))

/-- [frazil::keygen::salts]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.salts_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => keygen.salts_loop.body messages iter1 out1
      good1)
    (iter, out, good)

/-- [frazil::keygen::salts]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.salts
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (Array Std.U8 64#usize))
    seed_engine.Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len messages
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let i1 := Slice.len messages
  let (out1, good) ←
    keygen.salts_loop { start := 0#usize, «end» := i1 } messages out true
  if good
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [frazil::keygen::STACK]
    Source: 'frazil/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.frazil.keygen.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [frazil::keygen::CANDIDATES]
    Source: 'frazil/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.frazil.keygen.CANDIDATES : Std.Usize := 6#usize

/-- [frazil::keygen::TOP]
    Source: 'frazil/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.frazil.keygen.TOP : Std.U64 := 460#u64

/-- [frazil::keygen::BITS]
    Source: 'frazil/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.frazil.keygen.BITS : Result Std.Usize := do
  let i ← 9#usize * keygen.CANDIDATES
  i + 80#usize

/-- [frazil::keygen::given]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.given
  (c : seed_engine.program.Program) (counts : Array Std.Usize 3#usize)
  (ready : Std.Usize) :
  Result ((Array seed_engine.program.Wire 3#usize) ×
    seed_engine.program.Program)
  := do
  let i ← Array.index_usize counts 0#usize
  let (a, c1) ←
    seed_engine.program.Program.given c seed_engine.program.Ring.Large i ready
      0#u32
  let i1 ← Array.index_usize counts 1#usize
  let (b, c2) ←
    seed_engine.program.Program.given c1 seed_engine.program.Ring.Large i1
      ready 0#u32
  let i2 ← Array.index_usize counts 2#usize
  let (w, c3) ←
    seed_engine.program.Program.given c2 seed_engine.program.Ring.Large i2
      ready 0#u32
  ok (Array.make 3#usize [ a, b, w ], c3)

/-- [frazil::keygen::pieces]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.pieces_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (ring : seed_engine.program.Ring)
  (count : Std.Usize) (ready : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : seed_engine.program.Program)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public))) ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × seed_engine.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some k =>
    let i10 ← k + 1#usize
    let i11 ← count * i10
    let i12 ← i11 / i1
    let i13 ← count * k
    let i14 ← i13 / i1
    let i15 ← i12 - i14
    let (form, c1) ← seed_engine.program.Program.given c ring i15 ready 0#u32
    let f1 ← seed_engine.program.Form.impl.linear form
    let i16 ← i2 + 1#usize
    let i17 ←
      profile.Profile.arc
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } k i16
    let (p, c2) ← seed_engine.program.Program.open c1 f1 i17 0#usize
    let out1 ← alloc.vec.Vec.push out (form, p)
    ok (cont (iter1, c2, out1))

/-- [frazil::keygen::pieces]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.pieces_loop
  (iter : core.ops.range.Range Std.Usize) (c : seed_engine.program.Program)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (ring : seed_engine.program.Ring)
  (count : Std.Usize) (ready : Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  :
  Result ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × seed_engine.program.Program)
  := do
  loop
    (fun (iter1, c1, out1) => keygen.pieces_loop.body f i i1 i2 i3 a i4 r i5 i6
      b s i7 i8 b1 g i9 ring count ready iter1 c1 out1)
    (iter, c, out)

/-- [frazil::keygen::pieces]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.pieces
  (c : seed_engine.program.Program) (p : profile.Profile)
  (ring : seed_engine.program.Ring) (count : Std.Usize) (ready : Std.Usize) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × seed_engine.program.Program)
  := do
  let out :=
    alloc.vec.Vec.with_capacity (seed_engine.program.Wire ×
      seed_engine.program.Public) p.n
  keygen.pieces_loop { start := 0#usize, «end» := p.n } c p.form p.t 
    p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds
    p.cheaters p.signers p.firm p.guards p.levers ring count ready out

/-- [frazil::keygen::level_panel]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.level_panel
  (p : profile.Profile) (round : Std.Usize) : Result Std.U32 := do
  let i ← round * 5#usize
  let i1 ← 2#usize * p.f
  let i2 ← i1 + 1#usize
  let i3 ← profile.Profile.arc p i i2
  sealed.widened p i3 0#u64

/-- [frazil::keygen::levels]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.levels_loop.body
  (p : profile.Profile) (last : Std.Usize) (count : Std.Usize)
  (c : seed_engine.program.Program)
  (out : alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
  seed_engine.program.Wire)) (width : Std.Usize) (round : Std.Usize) :
  Result (ControlFlow (seed_engine.program.Program × (alloc.vec.Vec ((Array
    seed_engine.program.Wire 3#usize) × seed_engine.program.Wire)) × Std.Usize
    × Std.Usize) ((alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
    seed_engine.program.Wire)) × seed_engine.program.Program))
  := do
  if width > last
  then
    let i ← keygen.tree.products width
    let i1 ← count * i
    let a := Array.repeat 3#usize i1
    let («at», c1) ← keygen.given c a round
    let w ← Array.index_usize «at» 0#usize
    let w1 ← Array.index_usize «at» 1#usize
    let w2 ← Array.index_usize «at» 2#usize
    let f ← seed_engine.program.Form.product w w1 (some w2)
    let i2 ← keygen.level_panel p round
    let (w3, c2) ← seed_engine.program.Program.keep c1 f i2 0#usize
    let out1 ← alloc.vec.Vec.push out («at», w3)
    let width1 ← core.num.Usize.div_ceil width 2#usize
    let round1 ← round + 1#usize
    ok (cont (c2, out1, width1, round1))
  else ok (done (out, c))

/-- [frazil::keygen::levels]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.levels_loop
  (c : seed_engine.program.Program) (p : profile.Profile) (last : Std.Usize)
  (count : Std.Usize)
  (out : alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
  seed_engine.program.Wire)) (width : Std.Usize) (round : Std.Usize) :
  Result ((alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
    seed_engine.program.Wire)) × seed_engine.program.Program)
  := do
  loop
    (fun (c1, out1, width1, round1) => keygen.levels_loop.body p last count c1
      out1 width1 round1)
    (c, out, width, round)

/-- [frazil::keygen::levels]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.levels
  (c : seed_engine.program.Program) (p : profile.Profile)
  (p1 : (Std.Usize × Std.Usize)) (count : Std.Usize) (ready : Std.Usize) :
  Result ((alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
    seed_engine.program.Wire)) × seed_engine.program.Program)
  := do
  let (first, last) := p1
  keygen.levels_loop c p last count (alloc.vec.Vec.new ((Array
    seed_engine.program.Wire 3#usize) × seed_engine.program.Wire)) first ready

/-- [frazil::keygen::cubes]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.cubes_loop.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (c : seed_engine.program.Program)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.program.Program × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Wire × seed_engine.program.Public))) ((alloc.vec.Vec
    (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public)) × seed_engine.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some k =>
    let i10 ← 2#usize * profile.BOTH
    let i11 ← k + 1#usize
    let i12 ← i10 * i11
    let i13 ← i12 / i1
    let i14 ← 2#usize * profile.BOTH
    let i15 ← i14 * k
    let i16 ← i15 / i1
    let count ← i13 - i16
    let i17 ← 2#usize * i2
    let i18 ← i17 + 1#usize
    let panel ←
      profile.Profile.arc
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        } k i18
    let (a1, c1) ←
      seed_engine.program.Program.source c seed_engine.program.Family.All
        seed_engine.program.Ring.Large count
    let f1 ← seed_engine.program.Form.product a1 a1 none
    let (squares, c2) ← seed_engine.program.Program.keep c1 f1 panel 0#usize
    let f2 ← seed_engine.program.Form.product a1 squares none
    let (p, c3) ← seed_engine.program.Program.open c2 f2 panel 0#usize
    let out1 ← alloc.vec.Vec.push out (a1, squares, p)
    ok (cont (iter1, c3, out1))

/-- [frazil::keygen::cubes]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.cubes_loop
  (iter : core.ops.range.Range Std.Usize) (c : seed_engine.program.Program)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r : profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : sealed.Guards) (i9 : Std.U8)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public)) × seed_engine.program.Program)
  := do
  loop
    (fun (iter1, c1, out1) => keygen.cubes_loop.body f i i1 i2 i3 a i4 r i5 i6
      b s i7 i8 b1 g i9 iter1 c1 out1)
    (iter, c, out)

/-- [frazil::keygen::cubes]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.cubes
  (c : seed_engine.program.Program) (p : profile.Profile) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public)) × seed_engine.program.Program)
  := do
  let out :=
    alloc.vec.Vec.with_capacity (seed_engine.program.Wire ×
      seed_engine.program.Wire × seed_engine.program.Public) p.n
  keygen.cubes_loop { start := 0#usize, «end» := p.n } c p.form p.t p.n 
    p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds
    p.cheaters p.signers p.firm p.guards p.levers out

/-- [frazil::keygen::star]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.star
  (c : seed_engine.program.Program)
  (t : (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Wire)) (panel : Std.U32) :
  Result (seed_engine.program.Wire × seed_engine.program.Program)
  := do
  let (x, s, linear) := t
  seed_engine.program.Program.keep c
    {
      products :=
        (alloc.vec.Vec.new
          (seed_engine.program.Wire
          ×
          seed_engine.program.Wire)),
      linear := (some linear),
      star := (some (x, s))
    } panel 0#usize

/-- [frazil::keygen::calls]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.calls
  (c : seed_engine.program.Program) (p : profile.Profile) (wide : Std.U32)
  (narrow : Std.U32) :
  Result (keygen.Layout × seed_engine.program.Program)
  := do
  let (trits, c1) ← keygen.cubes c p
  let i ← keygen.BITS
  let (under, c2) ←
    seed_engine.program.Program.source c1 seed_engine.program.Family.All
      seed_engine.program.Ring.Large i
  let f ← seed_engine.program.Form.product under under none
  let (p1, c3) ← seed_engine.program.Program.open c2 f wide 0#usize
  let (moved, c4) ←
    keygen.pieces c3 p seed_engine.program.Ring.Large profile.BOTH 2#usize
  let («at», c5) ←
    keygen.given c4
      (Array.make 3#usize [ profile.BOTH, profile.BOTH, profile.GAMMA ])
      2#usize
  let w ← Array.index_usize «at» 0#usize
  let w1 ← Array.index_usize «at» 1#usize
  let w2 ← Array.index_usize «at» 2#usize
  let i1 ← 2#usize * p.f
  let i2 ← i1 + 1#usize
  let i3 ← 2#usize * p.f
  let i4 ← i3 + 1#usize
  let i5 ← profile.Profile.arc p i2 i4
  let (w3, c6) ← keygen.star c5 (w, w1, w2) i5
  let (w4, c7) ←
    seed_engine.program.Program.given c6 seed_engine.program.Ring.Large
      256#usize 3#usize 0#u32
  let (w5, c8) ←
    seed_engine.program.Program.given c7 seed_engine.program.Ring.Large 1#usize
      3#usize 0#u32
  let w6 ← Array.index_usize (Array.make 2#usize [ w4, w5 ]) 0#usize
  let w7 ← Array.index_usize (Array.make 2#usize [ w4, w5 ]) 0#usize
  let w8 ← Array.index_usize (Array.make 2#usize [ w4, w5 ]) 1#usize
  let (w9, c9) ← keygen.star c8 (w6, w7, w8) wide
  let (picks, c10) ←
    keygen.levels c9 p (9#usize, 2#usize) keygen.CANDIDATES 1#usize
  let a := Array.repeat 3#usize keygen.CANDIDATES
  let (at1, c11) ← keygen.given c10 a 4#usize
  let w10 ← Array.index_usize at1 0#usize
  let w11 ← Array.index_usize at1 1#usize
  let w12 ← Array.index_usize at1 2#usize
  let f1 ← seed_engine.program.Form.product w10 w11 (some w12)
  let (p2, c12) ← seed_engine.program.Program.open c11 f1 wide 0#usize
  let (sums, c13) ←
    seed_engine.program.Program.given c12 seed_engine.program.Ring.Large
      2#usize 5#usize 0#u32
  let f2 ← seed_engine.program.Form.impl.linear sums
  let (p3, c14) ← seed_engine.program.Program.open c13 f2 narrow 0#usize
  let (tests, c15) ← keygen.levels c14 p (49#usize, 1#usize) 4#usize 6#usize
  let (w13, c16) ←
    seed_engine.program.Program.given c15 seed_engine.program.Ring.Large
      1#usize 12#usize 0#u32
  let (w14, c17) ←
    seed_engine.program.Program.given c16 seed_engine.program.Ring.Large
      1#usize 12#usize 0#u32
  let w15 ← Array.index_usize (Array.make 2#usize [ w13, w14 ]) 0#usize
  let w16 ← Array.index_usize (Array.make 2#usize [ w13, w14 ]) 1#usize
  let f3 ← seed_engine.program.Form.product w15 w16 none
  let (p4, c18) ← seed_engine.program.Program.open c17 f3 wide 0#usize
  let (drawn, c19) ←
    seed_engine.program.Program.source c18 seed_engine.program.Family.All
      seed_engine.program.Ring.Bit 256#usize
  let f4 ← seed_engine.program.Form.impl.linear drawn
  let (rho, c20) ← seed_engine.program.Program.open c19 f4 narrow 13#usize
  let i6 ← Array.index_usize profile.PLACES 1#usize
  let (t, c21) ←
    keygen.pieces c20 p seed_engine.program.Ring.Residue i6 14#usize
  ok
    ({
       trits,
       bits := (under, p1),
       moved,
       gamma := («at», w3),
       spread := (Array.make 2#usize [ w4, w5 ], w9),
       picks,
       picked := (at1, p2),
       masked := (sums, p3),
       tests,
       verdict := (Array.make 2#usize [ w13, w14 ], p4),
       rho,
       t
     }, c21)

/-- [frazil::keygen::program]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.program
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
      let i ← 2#usize * p.f
      let i1 ← i + 1#usize
      let wide ← profile.Profile.arc p 0#usize i1
      let i2 ← p.f + 1#usize
      let narrow ← profile.Profile.arc p 0#usize i2
      let wide1 ← sealed.widened p wide 0#u64
      let narrow1 ← sealed.widened p narrow 0#u64
      let i3 ← profile.Profile.all p
      let b2 ← profile.Profile.folds p
      let c ←
        profile.Profile.program p terms
          {
            preparers := i3,
            outsiders := 0#u32,
            wide := wide1,
            narrow := narrow1,
            folds := b2
          }
      let b3 ← sealed.Profile.sealed p
      let c1 ←
        if b3
        then
          do
          let i4 ← profile.Profile.all p
          let c2 ← seed_engine.program.sealed.Program.guard c i4 false
          seed_engine.program.Program.pack c2 false
        else ok c
      let (layout, c2) ← keygen.calls c1 p wide1 narrow1
      let r ← seed_engine.program.Program.finish c2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (val, layout))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (seed_engine.program.Plan × keygen.Layout) (core.convert.FromSame
          seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::keygen::stand_in]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.stand_in
  (p : profile.Profile) (terms : seed_engine.keys.Terms) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← profile.Profile.encode p
  let s ← lift (Array.to_slice a)
  let v ← seed_engine.keys.Terms.encode terms
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil/profile") s2

/-- [frazil::keygen::stored]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.stored
  (keys : seed_engine.keys.Keys) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let b ← seed_engine.sealed.Keys.sealed keys
  if b
  then
    let z ← seed_engine.keys.Keys.digest keys
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s ← lift (Array.to_slice a)
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  else
    let z ← seed_engine.keys.Keys.encode keys
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s := alloc.vec.Vec.deref v
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let a ← seed_engine.hash.digest (Rust.toStr "frazil/stored") s1
    let s2 ← lift (Array.to_slice a)
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1

/-- [frazil::keygen::seed_of]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.seed_of_loop.body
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

/-- [frazil::keygen::seed_of]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.seed_of_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.seed_of_loop.body words iter1 out1)
    (iter, out)

/-- [frazil::keygen::seed_of]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.seed_of
  (words : Slice Std.U64) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  keygen.seed_of_loop { start := 0#usize, «end» := 4#usize } words out

/-- [frazil::keygen::group]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.group
  (p : profile.Profile) (names : Array (Array Std.U8 64#usize) 2#usize)
  (last : Array Std.U8 64#usize) (rho : Slice Std.U64) (t : Slice Std.U32) :
  Result (Option key.Group)
  := do
  let kid ← seed_engine.name.key_name last
  let a := Array.repeat 256#usize 0#u32
  let polys := Array.repeat 6#usize a
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut polys)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 t
  let a1 ← Array.index_usize names 0#usize
  let a2 ← Array.index_usize names 1#usize
  let a3 ← keygen.seed_of rho
  let s3 := as_flattened_mut_back s2
  let polys1 := to_slice_mut_back s3
  key.Group.new p (Array.make 3#usize [ a1, a2, kid ]) a3 polys1

/-- [frazil::keygen::give]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.give
  (run : seed_engine.run.Run) («to» : Array seed_engine.program.Wire 3#usize)
  (tree : keygen.tree.Tree) :
  Result seed_engine.run.Run
  := do
  let forms ← keygen.tree.Tree.forms tree
  let w ← Array.index_usize «to» 0#usize
  let run1 ← seed_engine.run.Run.give_large run w forms.left
  let w1 ← Array.index_usize «to» 1#usize
  let run2 ← seed_engine.run.Run.give_large run1 w1 forms.right
  let w2 ← Array.index_usize «to» 2#usize
  seed_engine.run.Run.give_large run2 w2 forms.linear

/-- [frazil::keygen::listed]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.listed
  (keys : seed_engine.keys.Keys) (kems : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  let i := Slice.len kems
  if i != keys.terms.n
  then ok false
  else
    let o ← seed_engine.setup.holders kems
    match o with
    | none => ok false
    | some digest =>
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 digest
        keys.terms.holders

/-- [frazil::keygen::{frazil::keygen::Keygen}::started]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.started
  (p : profile.Profile) (keys : seed_engine.keys.Keys)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  if p.firm
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let b ← sealed.Profile.sealed p
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let r ← keygen.program p keys.terms
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (plan, layout) := val
        let b1 ← profile.Profile.fits_keys p keys
        if b1
        then
          let o ← seed_engine.keys.Keys.impl.origin keys
          let b2 ←
            core.cmp.PartialEq.ne.trait_default
              seed_engine.keys.Origin.Insts.CoreCmpPartialEqOrigin o
              seed_engine.keys.Origin.Run
          if b2
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let b3 ← seed_engine.sealed.Keys.sealed keys
            if b3
            then ok (core.result.Result.Err seed_engine.Abort.Order)
            else
              let a ← keygen.stand_in p keys.terms
              let salt ← seed_engine.name.Salt.draw keys a fresh
              let a1 ← seed_engine.name.Salt.impl.bytes salt
              let s ← lift (Array.to_slice a1)
              let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
              let z ← keygen.stored keys
              ok (core.result.Result.Ok
                ({
                   profile := p,
                   layout,
                   caps := key.CAPS,
                   keys := z,
                   waiting := (some (salt, plan)),
                   run := none,
                   work := none
                 }, out))
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual

/-- [frazil::keygen::{frazil::keygen::Keygen}::new]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.new
  (p : profile.Profile) (keys : seed_engine.keys.Keys)
  (kems : Slice (alloc.vec.Vec Std.U8)) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let b ← keygen.listed keys kems
  if b
  then keygen.Keygen.started p keys fresh
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::keygen::{frazil::keygen::Keygen}::sealed]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.sealed
  (p : profile.Profile) (keys : seed_engine.keys.Keys)
  (kems : Slice (alloc.vec.Vec Std.U8)) (fresh : Array Std.U8 64#usize) :
  Result ((core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × seed_engine.keys.Keys)
  := do
  let b ← keygen.listed keys kems
  if b
  then
    let b1 ← sealed.Profile.sealed p
    if b1
    then
      let i ← sealed.Profile.named p
      if i != 0#u32
      then ok (core.result.Result.Err seed_engine.Abort.Order, keys)
      else
        let b2 ← profile.Profile.fits_keys p keys
        if b2
        then
          let o ← seed_engine.keys.Keys.impl.origin keys
          let b3 ←
            core.cmp.PartialEq.ne.trait_default
              seed_engine.keys.Origin.Insts.CoreCmpPartialEqOrigin
              seed_engine.keys.Origin.Run o
          if b3
          then ok (core.result.Result.Err seed_engine.Abort.Order, keys)
          else
            let r ← keygen.program p keys.terms
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let «name» ← keygen.stand_in p keys.terms
              let (plan, layout) := val
              let (r1, keys1) ←
                seed_engine.name.Salt.sealed keys «name» «name» fresh
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let a ← seed_engine.name.Salt.impl.bytes val1
                let s ← lift (Array.to_slice a)
                let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
                let z ← keygen.stored keys1
                ok (core.result.Result.Ok
                  ({
                     profile := p,
                     layout,
                     caps := key.CAPS,
                     keys := z,
                     waiting := (some (val1, plan)),
                     run := none,
                     work := none
                   }, out), keys1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (keygen.Keygen × (alloc.vec.Vec Std.U8))
                    (core.convert.FromSame seed_engine.Abort) residual
                ok (r2, keys1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (keygen.Keygen × (alloc.vec.Vec Std.U8))
                  (core.convert.FromSame seed_engine.Abort) residual
              ok (r1, keys)
        else ok (core.result.Result.Err seed_engine.Abort.Order, keys)
    else ok (core.result.Result.Err seed_engine.Abort.Order, keys)
  else ok (core.result.Result.Err seed_engine.Abort.Order, keys)

/-- [frazil::keygen::level]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.level
  (l : keygen.Layout) (tree : keygen.tree.Tree) (run : seed_engine.run.Run) :
  Result (keygen.tree.Tree × seed_engine.run.Run)
  := do
  let done1 ← seed_engine.run.Run.impl.done run
  let (l1, tree1) ←
    if 2#usize <= done1
    then
      if done1 <= 4#usize
      then
        do
        let i ← done1 - 2#usize
        let (_, w) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            seed_engine.program.Wire 3#usize) × seed_engine.program.Wire))
            l.picks i
        let s ← seed_engine.run.Run.wide run w
        let tree2 ← keygen.tree.Tree.take tree s
        ok (l, tree2)
      else
        if 7#usize <= done1
        then
          if done1 <= 11#usize
          then
            do
            let i ← done1 - 7#usize
            let (_, w) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                ((Array seed_engine.program.Wire 3#usize) ×
                seed_engine.program.Wire)) l.tests i
            let s ← seed_engine.run.Run.wide run w
            let tree2 ← keygen.tree.Tree.take tree s
            ok (l, tree2)
          else ok (l, tree)
        else ok (l, tree)
    else
      if 7#usize <= done1
      then
        if done1 <= 11#usize
        then
          do
          let i ← done1 - 7#usize
          let (_, w) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
              seed_engine.program.Wire 3#usize) × seed_engine.program.Wire))
              l.tests i
          let s ← seed_engine.run.Run.wide run w
          let tree2 ← keygen.tree.Tree.take tree s
          ok (l, tree2)
        else ok (l, tree)
      else ok (l, tree)
  if 1#usize <= done1
  then
    if done1 <= 3#usize
    then
      let i ← done1 - 1#usize
      let (a, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
          seed_engine.program.Wire 3#usize) × seed_engine.program.Wire))
          l1.picks i
      let run1 ← keygen.give run a tree1
      ok (tree1, run1)
    else
      match done1.val with
      | 4 =>
        let (a, _) := l1.picked
        let run1 ← keygen.give run a tree1
        ok (tree1, run1)
      | _ =>
        if 6#usize <= done1
        then
          if done1 <= 11#usize
          then
            let i ← done1 - 6#usize
            let (a, _) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                ((Array seed_engine.program.Wire 3#usize) ×
                seed_engine.program.Wire)) l1.tests i
            let run1 ← keygen.give run a tree1
            ok (tree1, run1)
          else ok (tree1, run)
        else ok (tree1, run)
  else
    match done1.val with
    | 4 =>
      let (a, _) := l1.picked
      let run1 ← keygen.give run a tree1
      ok (tree1, run1)
    | _ =>
      if 6#usize <= done1
      then
        if done1 <= 11#usize
        then
          let i ← done1 - 6#usize
          let (a, _) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
              seed_engine.program.Wire 3#usize) × seed_engine.program.Wire))
              l1.tests i
          let run1 ← keygen.give run a tree1
          ok (tree1, run1)
        else ok (tree1, run)
      else ok (tree1, run)

/-- [frazil::keygen::added]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.added_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [frazil::keygen::added]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.added_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.added_loop.body a b iter1 out1)
    (iter, out)

/-- [frazil::keygen::added]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.added
  (a : Slice Std.U32) (b : Slice Std.U32) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
  keygen.added_loop { start := 0#usize, «end» := count } a b out

/-- [frazil::keygen::public_key]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.public_key_loop.body
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (t : Array (Array Std.U32 256#usize) 6#usize) (key1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    Std.Usize) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some k =>
    let p ← seed_engine.run.Run.impl.plan run
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) v k
    let count ← seed_engine.program.Plan.count p w
    let (w1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) v k
    let s ← lift (Array.to_slice t)
    let s1 ← core.slice.SliceArray.as_flattened s
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) s1
        { start := «at» }
    let i ← Array.index_usize profile.PLACES 0#usize
    let i1 ← i + «at»
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) key1 { start := i1 }
    let v1 ← keygen.added s2 s3 count
    let run1 ← seed_engine.run.Run.give_residues run w1 v1
    let at1 ← «at» + count
    ok (cont (iter1, run1, at1))

/-- [frazil::keygen::public_key]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.public_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (run : seed_engine.run.Run) (t : Array (Array Std.U32 256#usize) 6#usize)
  (key1 : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, at1) => keygen.public_key_loop.body v t key1 iter1 run1
      at1)
    (iter, run, «at»)

/-- [frazil::keygen::public_key]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.public_key
  (l : keygen.Layout) (w : keygen.Work) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × seed_engine.run.Run)
  := do
  let s ← seed_engine.run.Run.public_bits run l.rho
  let a ← keygen.seed_of s
  let (a1, whole) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 a
  if whole
  then
    let a2 := Array.repeat 256#usize 0#u32
    let s1 := Array.repeat 5#usize a2
    let a3 := Array.repeat 256#usize 0#u32
    let t := Array.repeat 6#usize a3
    let key1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) w.masks.long 0#usize
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut s1)
    let (s3, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s2
    let i ← Array.index_usize profile.PLACES 0#usize
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) key1 { «end» := i }
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s3 s4
    let s6 := as_flattened_mut_back s5
    let s11 := to_slice_mut_back s6
    let s7 ← lift (Array.to_slice s11)
    let (s8, to_slice_mut_back1) ← lift (Array.to_slice_mut t)
    let s9 ← mldsa.ring.Matrix.times a1 s7 s8
    let i1 := alloc.vec.Vec.len l.t
    let t1 := to_slice_mut_back1 s9
    let run1 ←
      keygen.public_key_loop { start := 0#usize, «end» := i1 } l.t run t1 key1
        0#usize
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) s11
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) t1
    ok (core.result.Result.Ok (), run1)
  else ok (core.result.Result.Err seed_engine.Abort.Test, run)

/-- [frazil::keygen::mask]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.mask_loop.body
  (i : Std.Usize) (taken : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec Std.U64) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.U64) (Std.U64 × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, bits))
  | some b =>
    let «at» ←
      if b < 40#usize
      then
        do
        let i1 ← 9#usize * keygen.CANDIDATES
        let i2 ← 40#usize * taken
        let i3 ← i1 + i2
        i3 + b
      else do
           let i1 ← 9#usize * i
           let i2 ← i1 + b
           i2 - 40#usize
    let bit ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) bits
        «at»
    let bits1 ← alloc.vec.Vec.push bits bit
    let i1 ← 1#u64 <<< b
    let i2 ← seed_engine.large.mul bit i1
    let sum1 ← seed_engine.large.add sum i2
    ok (cont (iter1, bits1, sum1))

/-- [frazil::keygen::mask]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.mask_loop
  (iter : core.ops.range.Range Std.Usize) (bits : alloc.vec.Vec Std.U64)
  (i : Std.Usize) (taken : Std.Usize) (sum : Std.U64) :
  Result (Std.U64 × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, bits1, sum1) => keygen.mask_loop.body i taken iter1 bits1
      sum1)
    (iter, bits, sum)

/-- [frazil::keygen::mask]:
    Source: 'frazil/src/keygen.rs' -/
@[reducible]
def _root_.frazil.keygen.mask
  (bits : alloc.vec.Vec Std.U64) (i : Std.Usize) (taken : Std.Usize)
  (sum : Std.U64) :
  Result (Std.U64 × (alloc.vec.Vec Std.U64))
  := do
  keygen.mask_loop { start := 0#usize, «end» := 49#usize } bits i taken sum

/-- [frazil::keygen::masks]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.masks_loop.body
  (under : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec Std.U64) (sums : Slice Std.U64) (taken : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (Slice Std.U64) × Std.Usize) (Std.Usize × (alloc.vec.Vec
    Std.U64) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (taken, bits, sums))
  | some i =>
    let i1 ← Slice.index_usize under i
    if i1 = 1#u64
    then
      if taken < 2#usize
      then
        let i2 ← Slice.index_usize sums taken
        let (i3, bits1) ← keygen.mask bits i taken i2
        let s ← Slice.update sums taken i3
        let taken1 ← taken + 1#usize
        ok (cont (iter1, bits1, s, taken1))
      else
        let i2 ← Slice.index_usize under i
        if i2 > 1#u64
        then ok (cont (iter1, bits, sums, 3#usize))
        else ok (cont (iter1, bits, sums, taken))
    else
      let i2 ← Slice.index_usize under i
      if i2 > 1#u64
      then ok (cont (iter1, bits, sums, 3#usize))
      else ok (cont (iter1, bits, sums, taken))

/-- [frazil::keygen::masks]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.masks_loop
  (iter : core.ops.range.Range Std.Usize) (under : Slice Std.U64)
  (bits : alloc.vec.Vec Std.U64) (sums : Slice Std.U64) (taken : Std.Usize) :
  Result (Std.Usize × (alloc.vec.Vec Std.U64) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, bits1, sums1, taken1) => keygen.masks_loop.body under iter1
      bits1 sums1 taken1)
    (iter, bits, sums, taken)

/-- [frazil::keygen::masks]:
    Source: 'frazil/src/keygen.rs' -/
@[reducible]
def _root_.frazil.keygen.masks
  (under : Slice Std.U64) (bits : alloc.vec.Vec Std.U64) (sums : Slice Std.U64)
  :
  Result (Std.Usize × (alloc.vec.Vec Std.U64) × (Slice Std.U64))
  := do
  keygen.masks_loop { start := 0#usize, «end» := keygen.CANDIDATES } under bits
    sums 0#usize

/-- [frazil::keygen::pick]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.pick
  (l : keygen.Layout) (w : keygen.Work) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Work ×
    seed_engine.run.Run)
  := do
  let (_, w1) := l.gamma
  let s ← seed_engine.run.Run.wide run w1
  let i ← Slice.index_usize s 0#usize
  let (_, w2) := l.spread
  let s1 ← seed_engine.run.Run.wide run w2
  let i1 ← Slice.index_usize s1 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i, i1 ] : Array Std.U64
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (_, p) := l.picked
  let s2 ← seed_engine.run.Run.public_wide run p
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) w.bits
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut ret)
  let (taken, v1, s4) ← keygen.masks s2 v s3
  let (w3, _) := l.masked
  let ret1 := deref_mut_back1 s4
  let run1 ← seed_engine.run.Run.give_large run w3 ret1
  if taken = 2#usize
  then
    let z := deref_mut_back v1
    ok (core.result.Result.Ok (), { w with bits := z }, run1)
  else
    let z := deref_mut_back v1
    ok (core.result.Result.Err seed_engine.Abort.Test, { w with bits := z },
      run1)

/-- [frazil::keygen::passed]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.passed
  (product : Slice Std.U64) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let i := Slice.len product
  if i = 1#usize
  then
    let i1 ← Slice.index_usize product 0#usize
    if i1 = 1#u64
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err seed_engine.Abort.Test)
  else ok (core.result.Result.Err seed_engine.Abort.Test)

/-- [frazil::keygen::verdict]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.verdict_loop.body
  (l : keygen.Layout) (caps : Array Std.U64 2#usize)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some i =>
    let (_, p) := l.masked
    let s ← seed_engine.run.Run.public_wide run p
    let d ← Slice.index_usize s i
    let (_, w) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
        seed_engine.program.Wire 3#usize) × seed_engine.program.Wire)) 
        l.tests 5#usize
    let roots ← seed_engine.run.Run.wide run w
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize roots i1
    let i3 ← 2#usize * i
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize roots i4
    let i6 ← seed_engine.large.sub i2 i5
    let i7 ← Array.index_usize caps i
    let i8 ← lift (UScalar.cast_fromBool .U64 (d < i7))
    let b ← seed_engine.large.add i6 i8
    let (a, _) := l.verdict
    let w1 ← Array.index_usize a i
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ b ] : Array Std.U64
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let run1 ← seed_engine.run.Run.give_large run w1 ret
    ok (cont (iter1, run1))

/-- [frazil::keygen::verdict]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.verdict_loop
  (iter : core.ops.range.Range Std.Usize) (l : keygen.Layout)
  (caps : Array Std.U64 2#usize) (run : seed_engine.run.Run) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1) => keygen.verdict_loop.body l caps iter1 run1)
    (iter, run)

/-- [frazil::keygen::verdict]:
    Source: 'frazil/src/keygen.rs' -/
@[reducible]
def _root_.frazil.keygen.verdict
  (l : keygen.Layout) (caps : Array Std.U64 2#usize)
  (run : seed_engine.run.Run) :
  Result seed_engine.run.Run
  := do
  keygen.verdict_loop { start := 0#usize, «end» := 2#usize } l caps run

/-- [frazil::keygen::comparisons]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.comparisons_loop.body
  (bits : Slice Std.U64) (d : Slice Std.U64) (caps : Array Std.U64 2#usize)
  (iter : core.ops.range.Range Std.Usize) (tree : keygen.tree.Tree) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.tree.Tree)
    keygen.tree.Tree)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tree)
  | some i =>
    let i1 ← 49#usize * i
    let i2 ← keygen.BITS
    let i3 ← i2 + i1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) bits
        { start := i3 }
    let i4 ← Slice.index_usize d i
    let i5 ← i4 + 1#u64
    let tree1 ← keygen.tree.Tree.add tree s i5
    let i6 ← 49#usize * i
    let i7 ← keygen.BITS
    let i8 ← i7 + i6
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) bits
        { start := i8 }
    let i9 ← Slice.index_usize d i
    let i10 ← Array.index_usize caps i
    let i11 ← seed_engine.large.sub i9 i10
    let tree2 ← keygen.tree.Tree.add tree1 s1 i11
    ok (cont (iter1, tree2))

/-- [frazil::keygen::comparisons]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.comparisons_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Std.U64)
  (d : Slice Std.U64) (caps : Array Std.U64 2#usize) (tree : keygen.tree.Tree)
  :
  Result keygen.tree.Tree
  := do
  loop
    (fun (iter1, tree1) => keygen.comparisons_loop.body bits d caps iter1
      tree1)
    (iter, tree)

/-- [frazil::keygen::comparisons]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.comparisons
  (bits : Slice Std.U64) (d : Slice Std.U64) (caps : Array Std.U64 2#usize) :
  Result keygen.tree.Tree
  := do
  let tree ← keygen.tree.Tree.new 49#usize 4#usize
  keygen.comparisons_loop { start := 0#usize, «end» := 2#usize } bits d caps
    tree

/-- [frazil::keygen::spread]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.spread_loop.body
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (run : seed_engine.run.Run) (iter : core.ops.range.Range Std.Usize)
  (opened : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opened)
  | some k =>
    let (_, p) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) v k
    let s ← seed_engine.run.Run.public_wide run p
    let opened1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 opened s
    ok (cont (iter1, opened1))

/-- [frazil::keygen::spread]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.spread_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (run : seed_engine.run.Run) (opened : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, opened1) => keygen.spread_loop.body v run iter1 opened1)
    (iter, opened)

/-- [frazil::keygen::spread]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.spread
  (p : profile.Profile) (l : keygen.Layout) (w : keygen.Work)
  (run : seed_engine.run.Run) :
  Result (keygen.Work × seed_engine.run.Run)
  := do
  let rest ← alloc.vec.from_elem core.clone.CloneU64 0#u64 256#usize
  let opened := alloc.vec.Vec.with_capacity Std.U64 profile.BOTH
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) rest { start := 1#usize, «end» := profile.GAMMA }
  let (_, w1) := l.gamma
  let s1 ← seed_engine.run.Run.wide run w1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s1
      { start := 1#usize }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s2
  let (a, _) := l.spread
  let w2 ← Array.index_usize a 0#usize
  let rest1 := index_mut_back s3
  let run1 ← seed_engine.run.Run.give_large run w2 rest1
  let w3 ← Array.index_usize a 1#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#u64 ] : Array Std.U64
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let run2 ← seed_engine.run.Run.give_large run1 w3 ret
  let i := alloc.vec.Vec.len l.moved
  let opened1 ←
    keygen.spread_loop { start := 0#usize, «end» := i } l.moved run2 opened
  let s4 := alloc.vec.Vec.deref opened1
  let m ← keygen.moved.Masks.take_from w.masks p s4
  ok ({ w with masks := m }, run2)

/-- [frazil::keygen::covered]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.covered_loop.body
  (s : Slice Std.U64) (masks : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize s i
    let i2 ← Slice.index_usize masks i
    let i3 ← seed_engine.large.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i3
    ok (cont (iter1, out1))

/-- [frazil::keygen::covered]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.covered_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U64)
  (masks : Slice Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => keygen.covered_loop.body s masks iter1 out1)
    (iter, out)

/-- [frazil::keygen::covered]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.covered
  (s : Slice Std.U64) (masks : Slice Std.U64) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  keygen.covered_loop { start := 0#usize, «end» := count } s masks out

/-- [frazil::keygen::coefficients]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.coefficients_loop.body
  (trits : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (s : alloc.vec.Vec Std.U64) (weighted : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec Std.U64) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, weighted))
  | some i =>
    let i1 ← Slice.index_usize trits i
    let i2 ← seed_engine.large.mul 3#u64 i1
    let i3 ← profile.BOTH + i
    let i4 ← Slice.index_usize trits i3
    let i5 ← seed_engine.large.add i2 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) s
        i
    let s1 := index_mut_back i5
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) s1 i
    let i7 ← Array.index_usize profile.PLACES 0#usize
    let i8 ← if i < i7
             then ok 1#u64
             else ok 12#u64
    let i9 ← seed_engine.large.mul i6 i8
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        weighted i
    let weighted1 := index_mut_back1 i9
    ok (cont (iter1, s1, weighted1))

/-- [frazil::keygen::coefficients]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.coefficients_loop
  (iter : core.ops.range.Range Std.Usize) (trits : Slice Std.U64)
  (s : alloc.vec.Vec Std.U64) (weighted : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1, weighted1) => keygen.coefficients_loop.body trits iter1 s1
      weighted1)
    (iter, s, weighted)

/-- [frazil::keygen::coefficients]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.coefficients
  (trits : Slice Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  let s ← alloc.vec.from_elem core.clone.CloneU64 0#u64 profile.BOTH
  let weighted ← alloc.vec.from_elem core.clone.CloneU64 0#u64 profile.BOTH
  keygen.coefficients_loop { start := 0#usize, «end» := profile.BOTH } trits s
    weighted

/-- [frazil::keygen::all_trits]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.all_trits_loop.body
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) (run : seed_engine.run.Run)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Bool) ((alloc.vec.Vec Std.U64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some k =>
    let (a, squares, cubes) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire ×
        seed_engine.program.Public)) v k
    let s ← seed_engine.run.Run.wide run a
    let s1 ← seed_engine.run.Run.wide run squares
    let s2 ← seed_engine.run.Run.public_wide run cubes
    let (r, out1) ← keygen.roots.trits s s1 s2 out
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, out1, good && b))

/-- [frazil::keygen::all_trits]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.all_trits_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) (run : seed_engine.run.Run)
  (out : alloc.vec.Vec Std.U64) (good : Bool) :
  Result ((alloc.vec.Vec Std.U64) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => keygen.all_trits_loop.body v run iter1 out1
      good1)
    (iter, out, good)

/-- [frazil::keygen::all_trits]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.all_trits
  (l : keygen.Layout) (run : seed_engine.run.Run) (out : alloc.vec.Vec Std.U64)
  :
  Result ((core.result.Result Unit seed_engine.Abort) × (alloc.vec.Vec
    Std.U64))
  := do
  let i := alloc.vec.Vec.len l.trits
  let (out1, good) ←
    keygen.all_trits_loop { start := 0#usize, «end» := i } l.trits run out true
  if good
  then ok (core.result.Result.Ok (), out1)
  else ok (core.result.Result.Err seed_engine.Abort.Test, out1)

/-- [frazil::keygen::parts]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.parts_loop.body
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (w : keygen.Work) (s : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    Std.Usize) (keygen.Work × seed_engine.run.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, run))
  | some k =>
    let p ← seed_engine.run.Run.impl.plan run
    let (w1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) v k
    let count ← seed_engine.program.Plan.count p w1
    let (w2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Public)) v k
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) s { start := «at» }
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) w.masks.large { start := «at» }
    let v1 ← keygen.covered s1 s2 count
    let run1 ← seed_engine.run.Run.give_large run w2 v1
    let at1 ← «at» + count
    ok (cont (iter1, run1, at1))

/-- [frazil::keygen::parts]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.parts_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (w : keygen.Work) (run : seed_engine.run.Run) («at» : Std.Usize)
  (s : alloc.vec.Vec Std.U64) :
  Result (keygen.Work × seed_engine.run.Run)
  := do
  loop
    (fun (iter1, run1, at1) => keygen.parts_loop.body v w s iter1 run1 at1)
    (iter, run, «at»)

/-- [frazil::keygen::parts]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.parts
  (l : keygen.Layout) (w : keygen.Work) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Work ×
    seed_engine.run.Run)
  := do
  let i ← 2#usize * profile.BOTH
  let v := alloc.vec.Vec.with_capacity Std.U64 i
  let trits ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) trits
  let (r, v2) ← keygen.all_trits l run v1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let trits1 := deref_mut_back v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) trits1
    let s := alloc.vec.Vec.deref v3
    let (s1, weighted) ← keygen.coefficients s
    let i1 := alloc.vec.Vec.len l.moved
    let (w1, run1) ←
      keygen.parts_loop { start := 0#usize, «end» := i1 } l.moved w run 0#usize
        s1
    let v4 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) w1.masks.large
    let (a, _) := l.gamma
    let w2 ← Array.index_usize a 0#usize
    let run2 ← seed_engine.run.Run.give_large run1 w2 weighted
    let w3 ← Array.index_usize a 1#usize
    let run3 ← seed_engine.run.Run.give_large run2 w3 s1
    let w4 ← Array.index_usize a 2#usize
    let v5 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 profile.GAMMA
    let run4 ← seed_engine.run.Run.give_large run3 w4 v5
    ok (core.result.Result.Ok (),
      { w1 with masks := { w1.masks with large := v4 } }, run4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, w, run)

/-- [frazil::keygen::candidates]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.candidates_loop.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (t : keygen.tree.Tree) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.tree.Tree)
    keygen.tree.Tree)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← 9#usize * i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U64) v { start := i1 }
    let t1 ← keygen.tree.Tree.add t s keygen.TOP
    ok (cont (iter1, t1))

/-- [frazil::keygen::candidates]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.candidates_loop
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (t : keygen.tree.Tree) :
  Result keygen.tree.Tree
  := do
  loop
    (fun (iter1, t1) => keygen.candidates_loop.body z iter1 t1)
    (iter, t)

/-- [frazil::keygen::candidates]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.candidates
  (l : keygen.Layout) (w : keygen.Work) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Work)
  := do
  let (w1, p) := l.bits
  let s ← seed_engine.run.Run.wide run w1
  let s1 ← seed_engine.run.Run.public_wide run p
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) w.bits
  let (r, v1) ← keygen.roots.bits s s1 v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let z := deref_mut_back v1
    let t ←
      keygen.candidates_loop { start := 0#usize, «end» := keygen.CANDIDATES } z
        w.tree
    ok (core.result.Result.Ok (), { w with bits := z, tree := t })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    let z := deref_mut_back v1
    ok (r1, { w with bits := z })

/-- [frazil::keygen::values]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.values
  (p : profile.Profile) (l : keygen.Layout) (caps : Array Std.U64 2#usize)
  (w : keygen.Work) (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Work ×
    seed_engine.run.Run)
  := do
  let i ← seed_engine.run.Run.impl.done run
  match i.val with
  | 1 => let (r, w1) ← keygen.candidates l w run
         ok (r, w1, run)
  | 2 => keygen.parts l w run
  | 3 =>
    let (w1, run1) ← keygen.spread p l w run
    ok (core.result.Result.Ok (), w1, run1)
  | 5 => keygen.pick l w run
  | 6 =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) w.bits
    let s := alloc.vec.Vec.deref v
    let (_, p1) := l.masked
    let s1 ← seed_engine.run.Run.public_wide run p1
    let t ← keygen.comparisons s s1 caps
    ok (core.result.Result.Ok (), { w with tree := t }, run)
  | 12 =>
    let run1 ← keygen.verdict l caps run
    ok (core.result.Result.Ok (), w, run1)
  | 13 =>
    let (_, p1) := l.verdict
    let s ← seed_engine.run.Run.public_wide run p1
    let r ← keygen.passed s
    ok (r, w, run)
  | 14 => let (r, run1) ← keygen.public_key l w run
          ok (r, w, run1)
  | _ => ok (core.result.Result.Ok (), w, run)

/-- [frazil::keygen::{frazil::keygen::Keygen}::between]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.between
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (run : seed_engine.run.Run) :
  Result ((core.result.Result Unit seed_engine.Abort) × keygen.Keygen ×
    seed_engine.run.Run)
  := do
  let i ← seed_engine.run.Run.impl.done run
  let self1 ←
    if i = 0#usize
    then
      do
      let a ← seed_engine.run.Run.impl.rid run
      let masks ← keygen.moved.draw self.profile keys a
      let i1 ← keygen.BITS
      let i2 ← i1 + 98#usize
      let bits := alloc.vec.Vec.with_capacity Std.U64 i2
      let z ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) bits
      let t ← keygen.tree.Tree.new 9#usize keygen.CANDIDATES
      ok { self with work := (some { masks, bits := z, tree := t }) }
    else ok self
  let (o, o1) := core.option.Option.take self1.work
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self1 with work := o1 }, run)
  | some w =>
    let (r, w1, run1) ←
      keygen.values self1.profile self1.layout self1.caps w run
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (t, run2) ← keygen.level self1.layout w1.tree run1
      ok (core.result.Result.Ok (),
        { self1 with work := (some { w1 with tree := t }) }, run2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, { self1 with work := o1 }, run1)

/-- [frazil::keygen::{frazil::keygen::Keygen}::round]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.round
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys) (reply : Slice Std.U8)
  :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (o, o1) := core.option.Option.take self.run
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with run := o1 })
  | some run =>
    let (r, run1) ← seed_engine.run.Run.take run keys reply
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r1, self1, run2) ←
        keygen.Keygen.between { self with run := o1 } keys run1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, run3) ← seed_engine.run.Run.send run2 keys
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok val, { self1 with run := (some run3) })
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
        ok (r2, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r1, { self with run := o1 })

/-- [frazil::keygen::{frazil::keygen::Keygen}::join]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.join
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (plan : seed_engine.program.Plan)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let r ← seed_engine.name.Request.decode message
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

/-- [frazil::keygen::{frazil::keygen::Keygen}::next]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.next
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (waiting, o) := core.option.Option.take self.waiting
  let z ← keygen.stored keys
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
  let b ← seed_engine.hash.same s s1
  if b
  then
    match waiting with
    | none => keygen.Keygen.round { self with waiting := o } keys message
    | some p =>
      let (salt, plan) := p
      keygen.Keygen.join { self with waiting := o } keys salt plan message
  else
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with waiting := o })

/-- [frazil::keygen::{frazil::keygen::Keygen}::step]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.step
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys)
  (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    keygen.Keygen)
  := do
  let (out, self1) ← keygen.Keygen.next self keys message
  let b ← core.result.Result.is_err out
  if b
  then ok (out, { self1 with run := none, work := none })
  else ok (out, self1)

/-- [frazil::keygen::{frazil::keygen::Keygen}::waits_for_verdict]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.waits_for_verdict (self : keygen.Keygen) : Result Bool := do
  match self.run with
  | none => ok false
  | some run => seed_engine.run.Run.waits_for_verdict run

/-- [frazil::keygen::scaled]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.scaled_loop.body
  (factor : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i2 ← seed_engine.large.mul i1 factor
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [frazil::keygen::scaled]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.scaled_loop
  (iter : core.ops.range.Range Std.Usize) (factor : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => keygen.scaled_loop.body factor iter1 out1)
    (iter, out)

/-- [frazil::keygen::scaled]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.scaled
  (gamma : Slice Std.U64) (factor : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 gamma
  keygen.scaled_loop { start := 0#usize, «end» := profile.GAMMA } factor out

/-- [frazil::keygen::opened_t]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.opened_t_loop.body
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (run : seed_engine.run.Run) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (_, p) ← Slice.index_usize pieces k
    let s ← seed_engine.run.Run.public_residues run p
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [frazil::keygen::opened_t]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.opened_t_loop
  (iter : core.ops.range.Range Std.Usize)
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (run : seed_engine.run.Run) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.opened_t_loop.body pieces run iter1 out1)
    (iter, out)

/-- [frazil::keygen::opened_t]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.opened_t
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (run : seed_engine.run.Run) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← Array.index_usize profile.PLACES 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len pieces
  keygen.opened_t_loop { start := 0#usize, «end» := i1 } pieces run out

/-- [frazil::keygen::{frazil::keygen::Keygen}::finish]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Keygen.finish
  (self : keygen.Keygen) (keys : seed_engine.keys.Keys) (reply : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let (o, _) := core.option.Option.take self.run
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some run =>
    let (o1, _) := core.option.Option.take self.work
    match o1 with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some w =>
      let z ← keygen.stored keys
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
      let b ← seed_engine.hash.same s s1
      if b
      then
        let (r, run1) ← seed_engine.run.Run.finish run reply
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s2 := alloc.vec.Vec.deref self.layout.t
          let t ← keygen.opened_t s2 run1
          let s3 ← seed_engine.run.Run.public_bits run1 self.layout.rho
          let s4 := alloc.vec.Vec.deref t
          let o2 ←
            keygen.group self.profile
              (Array.make 2#usize [ keys.terms.holders, keys.name ]) val s3 s4
          match o2 with
          | none => ok (core.result.Result.Err seed_engine.Abort.Test)
          | some group =>
            let (_, w1) := self.layout.gamma
            let s5 ← seed_engine.run.Run.wide run1 w1
            let i ← profile.Profile.factor self.profile
            let gamma ← keygen.scaled s5 i
            let (lanes, _) ←
              core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                (alloc.vec.Vec Std.U32)) w.masks.long
            let (ring, _) ←
              core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault
                (alloc.vec.Vec Std.U64)) w.masks.ring
            let (v2, lanes1) ← alloc.vec.Vec.remove Global lanes 0#usize
            let first ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
            let b1 ← profile.Profile.fixed self.profile
            let lanes2 ←
              if b1
              then
                do
                let v3 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                    first
                let i1 ← Array.index_usize profile.PLACES 0#usize
                let s6 ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) v3
                    { «end» := i1 }
                let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s6
                alloc.vec.Vec.push lanes1 v4
              else ok lanes1
            let s6 ← key.Share.new group keys (lanes2, ring, gamma) fresh
            ok (core.result.Result.Ok s6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Share (core.convert.FromSame seed_engine.Abort) residual
      else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil::keygen::relayed_t]: loop body 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop_body]
def _root_.frazil.keygen.relayed_t_loop.body
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (relay : seed_engine.relay.Relay) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (_, p) ← Slice.index_usize pieces k
    let s ← seed_engine.relay.Relay.public_residues relay p
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [frazil::keygen::relayed_t]: loop 0:
    Source: 'frazil/src/keygen.rs' -/
@[rust_loop]
def _root_.frazil.keygen.relayed_t_loop
  (iter : core.ops.range.Range Std.Usize)
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (relay : seed_engine.relay.Relay) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.relayed_t_loop.body pieces relay iter1 out1)
    (iter, out)

/-- [frazil::keygen::relayed_t]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.relayed_t
  (pieces : Slice (seed_engine.program.Wire × seed_engine.program.Public))
  (relay : seed_engine.relay.Relay) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← Array.index_usize profile.PLACES 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len pieces
  keygen.relayed_t_loop { start := 0#usize, «end» := i1 } pieces relay out

/-- [frazil::keygen::{frazil::keygen::Host}::new]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Host.new
  (p : profile.Profile) (terms : seed_engine.keys.Terms)
  (setup : Array Std.U8 64#usize) :
  Result (core.result.Result keygen.Host seed_engine.Abort)
  := do
  let r ← keygen.program p terms
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (plan, layout) := val
    ok (core.result.Result.Ok
      { profile := p, terms, setup, layout, plan := (some plan), relay := none
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Host (core.convert.FromSame seed_engine.Abort) residual

/-- [frazil::keygen::{frazil::keygen::Host}::request]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Host.request
  (self : keygen.Host) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × keygen.Host)
  := do
  let (o, o1) := core.option.Option.take self.plan
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with plan := o1 })
  | some plan =>
    let i := Slice.len messages
    if i != self.terms.n
    then
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with plan := o1 })
    else
      let r ← keygen.salts messages
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let kid ← keygen.stand_in self.profile self.terms
        let preparers ← profile.Profile.all self.profile
        let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let a ←
          seed_engine.name.Request.name
            {
              kid,
              setup := self.setup,
              preparers,
              outsiders := 0#u32,
              body := (alloc.vec.Vec.new Std.U8),
              salts := val
            } s
        let r1 ← seed_engine.relay.Relay.new plan a
        let v ←
          seed_engine.name.Request.encode
            {
              kid,
              setup := self.setup,
              preparers,
              outsiders := 0#u32,
              body := (alloc.vec.Vec.new Std.U8),
              salts := val
            }
        let v1 ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            v self.terms.n
        ok (core.result.Result.Ok v1,
          { self with plan := o1, relay := (some r1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r1, { self with plan := o1 })

/-- [frazil::keygen::{frazil::keygen::Host}::round]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Host.round
  (self : keygen.Host) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × keygen.Host)
  := do
  let (o, o1) := core.option.Option.take self.relay
  match o with
  | none => keygen.Host.request { self with relay := o1 } messages
  | some relay =>
    let (r, relay1) ← seed_engine.relay.Relay.round relay messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok val, { self with relay := (some relay1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r1, { self with relay := o1 })

/-- [frazil::keygen::{frazil::keygen::Host}::group]:
    Source: 'frazil/src/keygen.rs' -/
def _root_.frazil.keygen.Host.group (self : keygen.Host) : Result (Option key.Group) := do
  match self.relay with
  | none => ok none
  | some relay =>
    let b ← seed_engine.relay.Relay.ended relay
    if b
    then
      let s := alloc.vec.Vec.deref self.layout.t
      let t ← keygen.relayed_t s relay
      let a ← seed_engine.relay.Relay.digest relay
      let s1 ← seed_engine.relay.Relay.public_bits relay self.layout.rho
      let s2 := alloc.vec.Vec.deref t
      keygen.group self.profile
        (Array.make 2#usize [ self.terms.holders, self.setup ]) a s1 s2
    else ok none

/-- [frazil::keygen::{frazil::keygen::Keygen}::firm]:
    Source: 'frazil/src/lib.rs' -/
def _root_.frazil.keygen.Keygen.firm
  (keys : seed_engine.keys.Keys) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let o ← profile.Profile.robust keys.terms.f
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some profile1 =>
    let r ← keygen.program profile1 keys.terms
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (plan, layout) := val
      let b ← profile.Profile.fits_keys profile1 keys
      if b
      then
        let o1 ← seed_engine.keys.Keys.impl.origin keys
        let b1 ←
          core.cmp.PartialEq.ne.trait_default
            seed_engine.keys.Origin.Insts.CoreCmpPartialEqOrigin o1
            seed_engine.keys.Origin.Run
        if b1
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let b2 ← seed_engine.sealed.Keys.sealed keys
          if b2
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let a ← keygen.stand_in profile1 keys.terms
            let salt ← seed_engine.name.Salt.draw keys a fresh
            let a1 ← seed_engine.name.Salt.impl.bytes salt
            let s ← lift (Array.to_slice a1)
            let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            let z ← keygen.stored keys
            ok (core.result.Result.Ok
              ({
                 profile := profile1,
                 layout,
                 caps := key.CAPS,
                 keys := z,
                 waiting := (some (salt, plan)),
                 run := none,
                 work := none
               }, out))
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual

end frazil
