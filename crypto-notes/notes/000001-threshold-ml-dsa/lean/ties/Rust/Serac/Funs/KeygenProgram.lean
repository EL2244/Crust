-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.Key
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.SeedEngineSrcRoots
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::keygen::program::{serac::keygen::program::Turns}::panel]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Turns.panel
  (self : keygen.program.Turns) (form : seed_engine.program.Form) :
  Result (Std.U32 × keygen.program.Turns)
  := do
  let b ← alloc.vec.Vec.is_empty Global form.products
  let wide ← if b
             then ok (core.option.Option.is_some form.star)
             else ok true
  let first ← self.places % self.n
  let i ← lift (UScalar.cast_fromBool .Usize wide)
  let i1 ← 1#usize + i
  let i2 ← i1 * self.f
  let i3 ← i2 + 1#usize
  let i4 ← 1#u64 <<< i3
  let i5 ← i4 - 1#u64
  let low ← i5 <<< first
  let i6 ← self.places + 1#usize
  let i7 ← low >>> self.n
  let i8 ← lift (low ||| i7)
  let i9 ← 1#u64 <<< self.n
  let i10 ← i9 - 1#u64
  let i11 ← lift (i8 &&& i10)
  let i12 ← lift (UScalar.cast .U32 i11)
  ok (i12, { self with places := i6 })

/-- [serac::keygen::program::{serac::keygen::program::Turns}::keep]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Turns.keep
  (self : keygen.program.Turns) (form : seed_engine.program.Form)
  (after : Std.Usize) :
  Result (seed_engine.program.Wire × keygen.program.Turns)
  := do
  let (panel, self1) ← keygen.program.Turns.panel self form
  let (w, p) ← seed_engine.program.Program.keep self1.program form panel after
  ok (w, { self1 with program := p })

/-- [serac::keygen::program::{serac::keygen::program::Turns}::given]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Turns.given
  (self : keygen.program.Turns) (count : Std.Usize) (ready : Std.Usize) :
  Result (seed_engine.program.Wire × keygen.program.Turns)
  := do
  let (w, p) ←
    seed_engine.program.Program.given self.program seed_engine.program.Ring.P
      count ready 0#u32
  ok (w, { self with program := p })

/-- [serac::keygen::compare::{serac::keygen::compare::Tree}::new]: loop body 0:
    Source: 'serac/src/keygen/compare.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.compare.Tree.new_loop.body
  (count : Std.Usize) («from» : Std.Usize) (c : keygen.program.Turns)
  (levels : alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
  seed_engine.program.Wire)) (width : Std.Usize) :
  Result (ControlFlow (keygen.program.Turns × (alloc.vec.Vec ((Array
    seed_engine.program.Wire 3#usize) × seed_engine.program.Wire)) × Std.Usize)
    (keygen.program.Turns × (alloc.vec.Vec ((Array seed_engine.program.Wire
    3#usize) × seed_engine.program.Wire))))
  := do
  if width > 1#usize
  then
    let i ← 2#usize * count
    let i1 ← width / 2#usize
    let lanes ← i * i1
    let i2 := alloc.vec.Vec.len levels
    let ready ← «from» + i2
    let (left, c1) ← keygen.program.Turns.given c lanes ready
    let (right, c2) ← keygen.program.Turns.given c1 lanes ready
    let (rest, c3) ← keygen.program.Turns.given c2 lanes ready
    let f ← seed_engine.program.Form.product left right (some rest)
    let (w, c4) ← keygen.program.Turns.keep c3 f 0#usize
    let levels1 ←
      alloc.vec.Vec.push levels ((Array.make 3#usize [ left, right, rest ] :
        Array seed_engine.program.Wire 3#usize), w)
    let width1 ← core.num.Usize.div_ceil width 2#usize
    ok (cont (c4, levels1, width1))
  else ok (done (c, levels))

/-- [serac::keygen::compare::{serac::keygen::compare::Tree}::new]: loop 0:
    Source: 'serac/src/keygen/compare.rs' -/
@[rust_loop]
def _root_.serac.keygen.compare.Tree.new_loop
  (c : keygen.program.Turns) (count : Std.Usize) («from» : Std.Usize)
  (levels : alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
  seed_engine.program.Wire)) (width : Std.Usize) :
  Result (keygen.program.Turns × (alloc.vec.Vec ((Array
    seed_engine.program.Wire 3#usize) × seed_engine.program.Wire)))
  := do
  loop
    (fun (c1, levels1, width1) => keygen.compare.Tree.new_loop.body count
      «from» c1 levels1 width1)
    (c, levels, width)

/-- [serac::keygen::compare::{serac::keygen::compare::Tree}::new]:
    Source: 'serac/src/keygen/compare.rs' -/
def _root_.serac.keygen.compare.Tree.new
  (c : keygen.program.Turns) (count : Std.Usize) (bits : Std.Usize)
  («from» : Std.Usize) :
  Result (keygen.compare.Tree × keygen.program.Turns)
  := do
  let (c1, levels) ←
    keygen.compare.Tree.new_loop c count «from» (alloc.vec.Vec.new ((Array
      seed_engine.program.Wire 3#usize) × seed_engine.program.Wire)) bits
  ok ({ «from», levels }, c1)

/-- [serac::keygen::program::DIGITS]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible] def _root_.serac.keygen.program.DIGITS : Std.Usize := 49#usize

/-- [serac::keygen::program::TOP_DIGITS]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.TOP_DIGITS : Std.Usize := 9#usize

/-- [serac::keygen::program::CANDIDATES]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.CANDIDATES : Std.Usize := 12#usize

/-- [serac::keygen::program::BITS]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.BITS : Result Std.Usize := do
  let i ← keygen.program.TOP_DIGITS * keygen.program.CANDIDATES
  let i1 ← keygen.program.DIGITS - keygen.program.TOP_DIGITS
  let i2 ← 2#usize * i1
  i + i2

/-- [serac::keygen::program::TOP]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible] def _root_.serac.keygen.program.TOP : Std.U64 := 329#u64

/-- [serac::keygen::program::_]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program._ : Result Unit := do
  let i ← keygen.program.DIGITS - keygen.program.TOP_DIGITS
  let i1 ← seed_engine.prime.P
  let i2 ← i1 >>> i
  massert (i2 = keygen.program.TOP)

/-- [serac::keygen::program::after::JOIN]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.JOIN : Std.Usize := 0#usize

/-- [serac::keygen::program::after::SQUARES]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.SQUARES : Std.Usize := 1#usize

/-- [serac::keygen::program::after::CUBES]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.CUBES : Std.Usize := 2#usize

/-- [serac::keygen::program::after::MOVE]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.MOVE : Std.Usize := 3#usize

/-- [serac::keygen::program::after::CANDIDATES]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.CANDIDATES : Result Std.Usize :=
  keygen.program.after.SQUARES + 4#usize

/-- [serac::keygen::program::after::UNDER]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.UNDER : Result Std.Usize := do
  let i ← keygen.program.after.CANDIDATES
  i + 1#usize

/-- [serac::keygen::program::after::SUMS]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.SUMS : Result Std.Usize := do
  let i ← keygen.program.after.UNDER
  i + 1#usize

/-- [serac::keygen::program::after::MASKS]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.MASKS : Result Std.Usize := do
  let i ← keygen.program.after.SUMS
  i + 6#usize

/-- [serac::keygen::program::after::TEST]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.TEST : Result Std.Usize := do
  let i ← keygen.program.after.MASKS
  i + 1#usize

/-- [serac::keygen::program::after::RHO]
    Source: 'serac/src/keygen/program.rs' -/
@[global_simps, irreducible]
def _root_.serac.keygen.program.after.RHO : Result Std.Usize := do
  let i ← keygen.program.after.TEST
  i + 1#usize

/-- [serac::keygen::program::{serac::keygen::program::Turns}::open]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Turns.open
  (self : keygen.program.Turns) (form : seed_engine.program.Form)
  (after : Std.Usize) :
  Result (seed_engine.program.Public × keygen.program.Turns)
  := do
  let (panel, self1) ← keygen.program.Turns.panel self form
  let (p, p1) ← seed_engine.program.Program.open self1.program form panel after
  ok (p, { self1 with program := p1 })

/-- [serac::keygen::program::{serac::keygen::program::Turns}::run]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Turns.run
  (self : keygen.program.Turns) (count : Std.Usize) (k : Std.Usize) :
  Result Std.Usize
  := do
  let i ← k + 1#usize
  let i1 ← i * count
  let i2 ← i1 / self.n
  let i3 ← k * count
  let i4 ← i3 / self.n
  i2 - i4

/-- [serac::keygen::program::{serac::keygen::program::Turns}::trits]: loop body 0:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.program.Turns.trits_loop0.body
  (ring : seed_engine.program.Ring) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.Turns)
  (kept : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.program.Turns
    × (alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)))
    (keygen.program.Turns × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Wire))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, kept))
  | some k =>
    let i ← count + seed_engine.roots.SPARES
    let i1 ← keygen.program.Turns.run self i k
    let (a, p) ←
      seed_engine.program.Program.source self.program
        seed_engine.program.Family.All ring i1
    let f ← seed_engine.program.Form.product a a none
    let (w, self1) ←
      keygen.program.Turns.keep { self with program := p } f 0#usize
    let kept1 ← alloc.vec.Vec.push kept (a, w)
    ok (cont (iter1, self1, kept1))

/-- [serac::keygen::program::{serac::keygen::program::Turns}::trits]: loop 0:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop]
def _root_.serac.keygen.program.Turns.trits_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.Turns)
  (ring : seed_engine.program.Ring) (count : Std.Usize)
  (kept : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
  :
  Result (keygen.program.Turns × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Wire)))
  := do
  loop
    (fun (iter1, self1, kept1) => keygen.program.Turns.trits_loop0.body ring
      count iter1 self1 kept1)
    (iter, self, kept)

/-- [serac::keygen::program::{serac::keygen::program::Turns}::trits]: loop body 1:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.program.Turns.trits_loop1.body
  (kept : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.Turns)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.program.Turns
    × (alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public))) ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Wire × seed_engine.program.Public)) ×
    keygen.program.Turns))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some k =>
    let (w, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire)) kept k
    let (_, w1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire)) kept k
    let (w2, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire)) kept k
    let (_, w3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire)) kept k
    let f ← seed_engine.program.Form.product w2 w3 none
    let (p, self1) ← keygen.program.Turns.open self f 0#usize
    let out1 ← alloc.vec.Vec.push out (w, w1, p)
    ok (cont (iter1, self1, out1))

/-- [serac::keygen::program::{serac::keygen::program::Turns}::trits]: loop 1:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop]
def _root_.serac.keygen.program.Turns.trits_loop1
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.Turns)
  (kept : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
  seed_engine.program.Public)) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public)) × keygen.program.Turns)
  := do
  loop
    (fun (iter1, self1, out1) => keygen.program.Turns.trits_loop1.body kept
      iter1 self1 out1)
    (iter, self, out)

/-- [serac::keygen::program::{serac::keygen::program::Turns}::trits]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Turns.trits
  (self : keygen.program.Turns) (ring : seed_engine.program.Ring)
  (count : Std.Usize) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public)) × keygen.program.Turns)
  := do
  let (self1, kept) ←
    keygen.program.Turns.trits_loop0 { start := 0#usize, «end» := self.n } self
      ring count (alloc.vec.Vec.new (seed_engine.program.Wire ×
      seed_engine.program.Wire))
  keygen.program.Turns.trits_loop1 { start := 0#usize, «end» := self1.n } self1
    kept (alloc.vec.Vec.new (seed_engine.program.Wire ×
    seed_engine.program.Wire × seed_engine.program.Public))

/-- [serac::keygen::program::{serac::keygen::program::Turns}::shown]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Turns.shown
  (self : keygen.program.Turns) (ring : seed_engine.program.Ring)
  (count : Std.Usize) (ready : Std.Usize) :
  Result ((seed_engine.program.Wire × seed_engine.program.Public) ×
    keygen.program.Turns)
  := do
  let (given, p) ←
    seed_engine.program.Program.given self.program ring count ready 0#u32
  let f ← seed_engine.program.Form.impl.linear given
  let (p1, self1) ←
    keygen.program.Turns.open { self with program := p } f 0#usize
  ok ((given, p1), self1)

/-- [serac::keygen::program::{serac::keygen::program::Turns}::runs]: loop body 0:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.program.Turns.runs_loop.body
  (ring : seed_engine.program.Ring) (count : Std.Usize) (ready : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.Turns)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.program.Turns
    × (alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)))
    ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)) ×
    keygen.program.Turns))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some k =>
    let i ← keygen.program.Turns.run self count k
    let (p, self1) ← keygen.program.Turns.shown self ring i ready
    let out1 ← alloc.vec.Vec.push out p
    ok (cont (iter1, self1, out1))

/-- [serac::keygen::program::{serac::keygen::program::Turns}::runs]: loop 0:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop]
def _root_.serac.keygen.program.Turns.runs_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.Turns)
  (ring : seed_engine.program.Ring) (count : Std.Usize) (ready : Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  :
  Result ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × keygen.program.Turns)
  := do
  loop
    (fun (iter1, self1, out1) => keygen.program.Turns.runs_loop.body ring count
      ready iter1 self1 out1)
    (iter, self, out)

/-- [serac::keygen::program::{serac::keygen::program::Turns}::runs]:
    Source: 'serac/src/keygen/program.rs' -/
@[reducible]
def _root_.serac.keygen.program.Turns.runs
  (self : keygen.program.Turns) (ring : seed_engine.program.Ring)
  (count : Std.Usize) (ready : Std.Usize) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × keygen.program.Turns)
  := do
  keygen.program.Turns.runs_loop { start := 0#usize, «end» := self.n } self
    ring count ready (alloc.vec.Vec.new (seed_engine.program.Wire ×
    seed_engine.program.Public))

/-- [serac::keygen::program::{serac::keygen::program::Turns}::tags]: loop body 0:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.program.Turns.tags_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.Turns)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.program.Turns
    × (alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)))
    ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)) ×
    keygen.program.Turns))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some v =>
    let (over_f, p) ←
      seed_engine.program.Program.source self.program
        (seed_engine.program.Family.Known v 0#u32) seed_engine.program.Ring.F
        nunatak_cores.key.SLOTS
    let (w, p1) ←
      seed_engine.program.Program.source p (seed_engine.program.Family.Known v
        0#u32) seed_engine.program.Ring.K key.WORDS
    let out1 ← alloc.vec.Vec.push out (over_f, w)
    ok (cont (iter1, { self with program := p1 }, out1))

/-- [serac::keygen::program::{serac::keygen::program::Turns}::tags]: loop 0:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop]
def _root_.serac.keygen.program.Turns.tags_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.Turns)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
    × keygen.program.Turns)
  := do
  loop
    (fun (iter1, self1, out1) => keygen.program.Turns.tags_loop.body iter1
      self1 out1)
    (iter, self, out)

/-- [serac::keygen::program::{serac::keygen::program::Turns}::tags]:
    Source: 'serac/src/keygen/program.rs' -/
@[reducible]
def _root_.serac.keygen.program.Turns.tags
  (self : keygen.program.Turns) (count : Std.Usize) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
    × keygen.program.Turns)
  := do
  keygen.program.Turns.tags_loop { start := 0#usize, «end» := count } self
    (alloc.vec.Vec.new (seed_engine.program.Wire × seed_engine.program.Wire))

/-- [serac::keygen::program::{serac::keygen::program::Turns}::sigmas]: loop body 0:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop_body]
def _root_.serac.keygen.program.Turns.sigmas_loop.body
  (tags : Slice (seed_engine.program.Wire × seed_engine.program.Wire))
  (x : seed_engine.program.Wire) (iter : core.ops.range.Range Std.Usize)
  (self : keygen.program.Turns) (out : alloc.vec.Vec seed_engine.program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.program.Turns
    × (alloc.vec.Vec seed_engine.program.Wire)) (keygen.program.Turns ×
    (alloc.vec.Vec seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some v =>
    let (w, _) ← Slice.index_usize tags v
    let f ← seed_engine.program.Form.product w x none
    let i ← keygen.program.after.TEST
    let (w1, self1) ← keygen.program.Turns.keep self f i
    let out1 ← alloc.vec.Vec.push out w1
    ok (cont (iter1, self1, out1))

/-- [serac::keygen::program::{serac::keygen::program::Turns}::sigmas]: loop 0:
    Source: 'serac/src/keygen/program.rs' -/
@[rust_loop]
def _root_.serac.keygen.program.Turns.sigmas_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.program.Turns)
  (tags : Slice (seed_engine.program.Wire × seed_engine.program.Wire))
  (out : alloc.vec.Vec seed_engine.program.Wire) (x : seed_engine.program.Wire)
  :
  Result (keygen.program.Turns × (alloc.vec.Vec seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, self1, out1) => keygen.program.Turns.sigmas_loop.body tags x
      iter1 self1 out1)
    (iter, self, out)

/-- [serac::keygen::program::{serac::keygen::program::Turns}::sigmas]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Turns.sigmas
  (self : keygen.program.Turns)
  (tags : Slice (seed_engine.program.Wire × seed_engine.program.Wire)) :
  Result (((Option seed_engine.program.Wire) × (alloc.vec.Vec
    seed_engine.program.Wire)) × keygen.program.Turns)
  := do
  let b ← core.slice.Slice.is_empty tags
  if b
  then ok ((none, alloc.vec.Vec.new seed_engine.program.Wire), self)
  else
    let (x, p) ←
      seed_engine.program.Program.given self.program seed_engine.program.Ring.F
        nunatak_cores.key.SLOTS keygen.program.after.CUBES 0#u32
    let i := Slice.len tags
    let (self1, out) ←
      keygen.program.Turns.sigmas_loop { start := 0#usize, «end» := i }
        { self with program := p } tags (alloc.vec.Vec.new
        seed_engine.program.Wire) x
    ok ((some x, out), self1)

/-- [serac::keygen::program::{serac::keygen::program::Turns}::star]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Turns.star
  (self : keygen.program.Turns) (x : seed_engine.program.Wire)
  (zero : seed_engine.program.Wire) :
  Result (seed_engine.program.Wire × keygen.program.Turns)
  := do
  keygen.program.Turns.keep self
    {
      products :=
        (alloc.vec.Vec.new
          (seed_engine.program.Wire
          ×
          seed_engine.program.Wire)),
      linear := (some zero),
      star := (some (x, x))
    } 0#usize

/-- [serac::keygen::program::{serac::keygen::program::Layout}::new]:
    Source: 'serac/src/keygen/program.rs' -/
def _root_.serac.keygen.program.Layout.new
  (p : profile.Profile) (terms : seed_engine.keys.Terms) :
  Result (core.result.Result (keygen.program.Layout × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let b ← profile.Profile.valid p
  if b
  then
    let b1 ← profile.Profile.fits p terms
    if b1
    then
      let i ← 1#u32 <<< terms.n
      let all ← i - 1#u32
      let i1 ← terms.f + 1#usize
      let i2 ← 1#u32 <<< i1
      let narrow ← i2 - 1#u32
      let parties ←
        sealed.Profile.panels p
          {
            preparers := all,
            outsiders := 0#u32,
            wide := all,
            narrow,
            folds := (terms.slots = 1#usize)
          } all
      let p1 ← seed_engine.program.Program.new terms parties
      let p2 ← sealed.Profile.guard p p1 all
      let i3 ← 2#usize * profile.NONCE
      let (trits_p, c) ←
        keygen.program.Turns.trits
          { program := p2, n := terms.n, f := terms.f, places := 0#usize }
          seed_engine.program.Ring.P i3
      let i4 ← 2#usize * profile.CORE
      let (trits_q, c1) ←
        keygen.program.Turns.trits c seed_engine.program.Ring.Residue i4
      let i5 ← keygen.program.BITS
      let i6 ← i5 + seed_engine.roots.SPARES
      let (a, p3) ←
        seed_engine.program.Program.source c1.program
          seed_engine.program.Family.All seed_engine.program.Ring.P i6
      let f ← seed_engine.program.Form.product a a none
      let (p4, c2) ←
        keygen.program.Turns.open { c1 with program := p3 } f 0#usize
      let i7 ← key.tagged p
      let (tags, c3) ← keygen.program.Turns.tags c2 i7
      let (mask, p5) ←
        seed_engine.program.Program.source_small c3.program profile.NONCE
      let (moves, c4) ←
        keygen.program.Turns.runs { c3 with program := p5 }
          seed_engine.program.Ring.P profile.NONCE keygen.program.after.CUBES
      let (w, c5) ←
        keygen.program.Turns.given c4 deposits.GAMMA keygen.program.after.JOIN
      let (w1, c6) ←
        keygen.program.Turns.given c5 1#usize keygen.program.after.JOIN
      let (s1, c7) ←
        keygen.program.Turns.given c6 profile.NONCE keygen.program.after.CUBES
      let (rest, c8) ←
        keygen.program.Turns.given c7 256#usize keygen.program.after.MOVE
      let w2 ← Array.index_usize (Array.make 2#usize [ w, w1 ]) 0#usize
      let (gamma, c9) ← keygen.program.Turns.star c8 s1 w2
      let w3 ← Array.index_usize (Array.make 2#usize [ w, w1 ]) 1#usize
      let (w4, c10) ← keygen.program.Turns.star c9 rest w3
      let (candidates, c11) ←
        keygen.compare.Tree.new c10 keygen.program.CANDIDATES
          keygen.program.TOP_DIGITS keygen.program.after.SQUARES
      let i8 ← keygen.program.after.CANDIDATES
      let (under, c12) ←
        keygen.program.Turns.shown c11 seed_engine.program.Ring.P
          keygen.program.CANDIDATES i8
      let i9 ← keygen.program.after.UNDER
      let (sums, c13) ←
        keygen.program.Turns.shown c12 seed_engine.program.Ring.P 2#usize i9
      let i10 ← keygen.program.after.SUMS
      let (masks, c14) ←
        keygen.compare.Tree.new c13 4#usize keygen.program.DIGITS i10
      let i11 ← keygen.program.after.MASKS
      let (w5, c15) ← keygen.program.Turns.given c14 1#usize i11
      let i12 ← keygen.program.after.MASKS
      let (w6, c16) ← keygen.program.Turns.given c15 1#usize i12
      let w7 ← Array.index_usize (Array.make 2#usize [ w5, w6 ]) 0#usize
      let w8 ← Array.index_usize (Array.make 2#usize [ w5, w6 ]) 1#usize
      let f1 ← seed_engine.program.Form.product w7 w8 none
      let (passes, c17) ← keygen.program.Turns.open c16 f1 0#usize
      let (drawn, p6) ←
        seed_engine.program.Program.source c17.program
          seed_engine.program.Family.All seed_engine.program.Ring.Bit 256#usize
      let f2 ← seed_engine.program.Form.impl.linear drawn
      let i13 ← keygen.program.after.TEST
      let (rho, c18) ←
        keygen.program.Turns.open { c17 with program := p6 } f2 i13
      let s := alloc.vec.Vec.deref tags
      let ((factor, sigmas), c19) ← keygen.program.Turns.sigmas c18 s
      let i14 ← keygen.program.after.RHO
      let (t, c20) ←
        keygen.program.Turns.runs c19 seed_engine.program.Ring.Residue
          profile.CORE i14
      let r ← seed_engine.program.Program.finish c20.program
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok
          ({
             trits_p,
             trits_q,
             bits := (a, p4),
             tags,
             mask,
             moves,
             s1,
             zeros := (Array.make 2#usize [ w, w1 ]),
             gamma,
             squares := (rest, w4),
             trees := (Array.make 2#usize [ candidates, masks ]),
             under,
             sums,
             inside := (Array.make 2#usize [ w5, w6 ]),
             passes,
             rho,
             factor,
             sigmas,
             t
           }, val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.program.Layout × seed_engine.program.Plan)
          (core.convert.FromSame seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

end serac
