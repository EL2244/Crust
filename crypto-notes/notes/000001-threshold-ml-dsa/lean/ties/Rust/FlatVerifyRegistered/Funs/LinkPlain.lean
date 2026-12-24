-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::link::plain::WINDOWS]
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.link.plain.WINDOWS : Std.Usize := 11#usize

/-- [aggregate_flat_verify_registered::link::plain::window]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.window_loop.body
  (g : e.E) (iter : core.ops.range.Range Std.Usize) (table : alloc.vec.Vec e.E)
  (power : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E) ×
    e.E) (e.E × (alloc.vec.Vec e.E)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (power, table))
  | some _ =>
    let table1 ← alloc.vec.Vec.push table power
    let power1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign power g
    ok (cont (iter1, table1, power1))

/-- [aggregate_flat_verify_registered::link::plain::window]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.window_loop
  (iter : core.ops.range.Range Std.Usize) (table : alloc.vec.Vec e.E) 
  (g : e.E) (power : e.E) :
  Result (e.E × (alloc.vec.Vec e.E))
  := do
  loop
    (fun (iter1, table1, power1) => link.plain.window_loop.body g iter1 table1
      power1)
    (iter, table, power)

/-- [aggregate_flat_verify_registered::link::plain::window]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.window
  (table : alloc.vec.Vec e.E) (g : e.E) :
  Result (e.E × (alloc.vec.Vec e.E))
  := do
  let power ← e.E.ONE
  link.plain.window_loop { start := 0#usize, «end» := 256#usize } table g power

/-- [aggregate_flat_verify_registered::link::plain::table]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.table_loop.body
  (iter : core.ops.range.Range Std.Usize) (table : alloc.vec.Vec e.E) 
  (g : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E) ×
    e.E) (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some _ =>
    let (g1, table1) ← link.plain.window table g
    ok (cont (iter1, table1, g1))

/-- [aggregate_flat_verify_registered::link::plain::table]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.table_loop
  (iter : core.ops.range.Range Std.Usize) (table : alloc.vec.Vec e.E) 
  (g : e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, table1, g1) => link.plain.table_loop.body iter1 table1 g1)
    (iter, table, g)

/-- [aggregate_flat_verify_registered::link::plain::table]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.table (eta : e.E) : Result (alloc.vec.Vec e.E) := do
  let i ← 256#usize * link.plain.WINDOWS
  let table := alloc.vec.Vec.with_capacity e.E i
  link.plain.table_loop { start := 0#usize, «end» := link.plain.WINDOWS } table
    eta

/-- [aggregate_flat_verify_registered::link::plain::times_power]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.times_power_loop.body
  (table : Slice e.E) (first : Std.Usize) (e1 : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (x : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some w =>
    let i ← first + w
    let i1 ← 256#usize * i
    let i2 ← 8#usize * w
    let i3 ← e1 >>> i2
    let i4 ← lift (i3 &&& 255#u64)
    let i5 ← lift (UScalar.cast .Usize i4)
    let i6 ← i1 + i5
    let e2 ← Slice.index_usize table i6
    let x1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign x e2
    ok (cont (iter1, x1))

/-- [aggregate_flat_verify_registered::link::plain::times_power]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.times_power_loop
  (iter : core.ops.range.Range Std.Usize) (x : e.E) (table : Slice e.E)
  (first : Std.Usize) (e1 : Std.U64) :
  Result e.E
  := do
  loop
    (fun (iter1, x1) => link.plain.times_power_loop.body table first e1 iter1
      x1)
    (iter, x)

/-- [aggregate_flat_verify_registered::link::plain::times_power]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.link.plain.times_power
  (x : e.E) (table : Slice e.E) (first : Std.Usize) (e1 : Std.U64)
  (bytes : Std.Usize) :
  Result e.E
  := do
  link.plain.times_power_loop { start := 0#usize, «end» := bytes } x table
    first e1

/-- [aggregate_flat_verify_registered::link::ROW_WORDS]
    Source: 'aggregate/flat-verify/src/link.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.link.ROW_WORDS : Result Std.Usize := fq.DEGREE + fp.DEGREE

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::of]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.of_loop.body
  (eta : Array e.E 14#usize) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec e.E)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec e.E))) (alloc.vec.Vec (alloc.vec.Vec e.E)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some t =>
    let e1 ← Array.index_usize eta t
    let v ← link.plain.table e1
    let all1 ← alloc.vec.Vec.push all v
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::of]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.of_loop
  (iter : core.ops.range.Range Std.Usize) (eta : Array e.E 14#usize)
  (all : alloc.vec.Vec (alloc.vec.Vec e.E)) :
  Result (alloc.vec.Vec (alloc.vec.Vec e.E))
  := do
  loop
    (fun (iter1, all1) => link.plain.Generators.of_loop.body eta iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::of]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.Generators.of
  {T0 : Type} (runRunnerInst : run.Runner T0) (eta : Array e.E 14#usize)
  (digested : Bool) (run1 : T0) :
  Result link.plain.Generators
  := do
  let count ← if digested
              then link.ROW_WORDS
              else ok fq.DEGREE
  let all ←
    link.plain.Generators.of_loop { start := 0#usize, «end» := count } eta
      (alloc.vec.Vec.new (alloc.vec.Vec e.E))
  ok { eta, tables := all }

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::low]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.low_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec e.E)) (row : Array Std.U64 14#usize)
  (iter : core.ops.range.Range Std.Usize) (x : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        e.E)) v t
    let s := alloc.vec.Vec.deref v1
    let i ← Array.index_usize row t
    let x1 ← link.plain.times_power x s 0#usize i 8#usize
    ok (cont (iter1, x1))

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::low]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.low_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec e.E)) (row : Array Std.U64 14#usize)
  (x : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, x1) => link.plain.Generators.low_loop.body v row iter1 x1)
    (iter, x)

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::low]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.Generators.low
  (self : link.plain.Generators) (row : Array Std.U64 14#usize) :
  Result e.E
  := do
  let x ← e.E.ONE
  let i := alloc.vec.Vec.len self.tables
  link.plain.Generators.low_loop { start := 0#usize, «end» := i } self.tables
    row x

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::high]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.high_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec e.E)) (above : Array Std.U64 5#usize)
  (iter : core.ops.range.Range Std.Usize) (x : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        e.E)) v t
    let s := alloc.vec.Vec.deref v1
    let i ← t - fq.DEGREE
    let i1 ← Array.index_usize above i
    let i2 ← link.plain.WINDOWS - 8#usize
    let x1 ← link.plain.times_power x s 8#usize i1 i2
    ok (cont (iter1, x1))

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::high]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.high_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec e.E)) (x : e.E)
  (above : Array Std.U64 5#usize) :
  Result e.E
  := do
  loop
    (fun (iter1, x1) => link.plain.Generators.high_loop.body v above iter1 x1)
    (iter, x)

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::high]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.Generators.high
  (self : link.plain.Generators) (x : e.E) (above : Array Std.U64 5#usize) :
  Result e.E
  := do
  let i := alloc.vec.Vec.len self.tables
  link.plain.Generators.high_loop { start := fq.DEGREE, «end» := i }
    self.tables x above

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::root]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.Generators.root
  (self : link.plain.Generators) (rows : Slice (Array Std.U64 14#usize))
  (above : Slice (Array Std.U64 5#usize)) (y : Std.Usize) :
  Result e.E
  := do
  let a ← Slice.index_usize rows y
  let low ← link.plain.Generators.low self a
  let i := Slice.len above
  if y < i
  then
    let a1 ← Slice.index_usize above y
    link.plain.Generators.high self low a1
  else ok low

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::roots]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.roots_loop.body
  (self : link.plain.Generators) (rows : Slice (Array Std.U64 14#usize))
  (above : Slice (Array Std.U64 5#usize))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some y =>
    let e1 ← link.plain.Generators.root self rows above y
    let all1 ← alloc.vec.Vec.push all e1
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::roots]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.roots_loop
  (iter : core.ops.range.Range Std.Usize) (self : link.plain.Generators)
  (rows : Slice (Array Std.U64 14#usize))
  (above : Slice (Array Std.U64 5#usize)) (all : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, all1) => link.plain.Generators.roots_loop.body self rows above
      iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::roots]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.Generators.roots
  {T0 : Type} (runRunnerInst : run.Runner T0) (self : link.plain.Generators)
  (rows : Slice (Array Std.U64 14#usize))
  (above : Slice (Array Std.U64 5#usize)) (run1 : T0) :
  Result (alloc.vec.Vec e.E)
  := do
  let i := Slice.len rows
  link.plain.Generators.roots_loop { start := 0#usize, «end» := i } self rows
    above (alloc.vec.Vec.new e.E)

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::ring_base]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.ring_base_loop.body
  (self : link.plain.Generators) (iter : core.ops.range.Range Std.Usize)
  (f : fq.F) (x : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        e.E)) self.tables t
    let s := alloc.vec.Vec.deref v
    let i ← Array.index_usize f t
    let i1 ← lift (core.convert.num.FromU64U32.from i)
    let x1 ← link.plain.times_power x s 0#usize i1 3#usize
    ok (cont (iter1, f, x1))

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::ring_base]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.ring_base_loop
  (iter : core.ops.range.Range Std.Usize) (self : link.plain.Generators)
  (f : fq.F) (x : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, f1, x1) => link.plain.Generators.ring_base_loop.body self
      iter1 f1 x1)
    (iter, f, x)

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::ring_base]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.Generators.ring_base
  (self : link.plain.Generators) (f : fq.F) : Result e.E := do
  let x ← e.E.ONE
  link.plain.Generators.ring_base_loop { start := 0#usize, «end» := fq.DEGREE }
    self f x

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::digest_base]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.digest_base_loop.body
  (self : link.plain.Generators) (iter : core.ops.range.Range Std.Usize)
  (f : fp.Fp) (x : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let i ← fq.DEGREE + t
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        e.E)) self.tables i
    let s := alloc.vec.Vec.deref v
    let i1 ← Array.index_usize f t
    let x1 ← link.plain.times_power x s 0#usize i1 6#usize
    ok (cont (iter1, f, x1))

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::digest_base]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.digest_base_loop
  (iter : core.ops.range.Range Std.Usize) (self : link.plain.Generators)
  (f : fp.Fp) (x : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, f1, x1) => link.plain.Generators.digest_base_loop.body self
      iter1 f1 x1)
    (iter, f, x)

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::digest_base]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.Generators.digest_base
  (self : link.plain.Generators) (f : fp.Fp) : Result e.E := do
  let x ← e.E.ONE
  link.plain.Generators.digest_base_loop
    { start := 0#usize, «end» := fp.DEGREE } self f x

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::ring_bases]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.ring_bases_loop.body
  (self : link.plain.Generators) (weight : fq.F) (entries : Slice fq.F)
  (iter : core.ops.range.Range Std.Usize) (bases : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bases)
  | some x =>
    let f ← Slice.index_usize entries x
    let f1 ← fq.F.Insts.CoreOpsArithMulFF.mul weight f
    let e1 ← link.plain.Generators.ring_base self f1
    let bases1 ← alloc.vec.Vec.push bases e1
    ok (cont (iter1, bases1))

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::ring_bases]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.ring_bases_loop
  (iter : core.ops.range.Range Std.Usize) (self : link.plain.Generators)
  (weight : fq.F) (entries : Slice fq.F) (bases : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, bases1) => link.plain.Generators.ring_bases_loop.body self
      weight entries iter1 bases1)
    (iter, bases)

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::ring_bases]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.Generators.ring_bases
  (self : link.plain.Generators) (weight : fq.F) (entries : Slice fq.F)
  (count : Std.Usize) :
  Result (alloc.vec.Vec e.E)
  := do
  let bases := alloc.vec.Vec.with_capacity e.E count
  link.plain.Generators.ring_bases_loop { start := 0#usize, «end» := count }
    self weight entries bases

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::digest_bases]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.digest_bases_loop.body
  (self : link.plain.Generators) (weight : fp.Fp) (entries : Slice fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (bases : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bases)
  | some x =>
    let f ← Slice.index_usize entries x
    let f1 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul weight f
    let e1 ← link.plain.Generators.digest_base self f1
    let bases1 ← alloc.vec.Vec.push bases e1
    ok (cont (iter1, bases1))

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::digest_bases]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.Generators.digest_bases_loop
  (iter : core.ops.range.Range Std.Usize) (self : link.plain.Generators)
  (weight : fp.Fp) (entries : Slice fp.Fp) (bases : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, bases1) => link.plain.Generators.digest_bases_loop.body self
      weight entries iter1 bases1)
    (iter, bases)

/-- [aggregate_flat_verify_registered::link::plain::{aggregate_flat_verify_registered::link::plain::Generators}::digest_bases]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.Generators.digest_bases
  (self : link.plain.Generators) (weight : fp.Fp) (entries : Slice fp.Fp)
  (count : Std.Usize) :
  Result (alloc.vec.Vec e.E)
  := do
  let bases := alloc.vec.Vec.with_capacity e.E count
  link.plain.Generators.digest_bases_loop { start := 0#usize, «end» := count }
    self weight entries bases

/-- [aggregate_flat_verify_registered::link::plain::parts_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.parts_of_loop.body
  (parts : Slice planes.Part) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (own : alloc.vec.Vec planes.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    planes.Part)) (alloc.vec.Vec planes.Part))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some i =>
    let p ← Slice.index_usize parts i
    if p.segment = m
    then
      let p1 ← Slice.index_usize parts i
      let own1 ← alloc.vec.Vec.push own p1
      ok (cont (iter1, own1))
    else ok (cont (iter1, own))

/-- [aggregate_flat_verify_registered::link::plain::parts_of]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.parts_of_loop
  (iter : core.ops.range.Range Std.Usize) (parts : Slice planes.Part)
  (m : Std.Usize) (own : alloc.vec.Vec planes.Part) :
  Result (alloc.vec.Vec planes.Part)
  := do
  loop
    (fun (iter1, own1) => link.plain.parts_of_loop.body parts m iter1 own1)
    (iter, own)

/-- [aggregate_flat_verify_registered::link::plain::parts_of]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.parts_of
  (parts : Slice planes.Part) (m : Std.Usize) :
  Result (alloc.vec.Vec planes.Part)
  := do
  let i := Slice.len parts
  link.plain.parts_of_loop { start := 0#usize, «end» := i } parts m
    (alloc.vec.Vec.new planes.Part)

/-- [aggregate_flat_verify_registered::link::plain::weight_bits]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.weight_bits_loop.body
  (parts : Slice planes.Part) (iter : core.ops.range.Range Std.Usize)
  (bits : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let p ← Slice.index_usize parts i
    let bits1 ← lift (bits ||| p.weight)
    ok (cont (iter1, bits1))

/-- [aggregate_flat_verify_registered::link::plain::weight_bits]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.weight_bits_loop
  (iter : core.ops.range.Range Std.Usize) (parts : Slice planes.Part)
  (bits : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bits1) => link.plain.weight_bits_loop.body parts iter1 bits1)
    (iter, bits)

/-- [aggregate_flat_verify_registered::link::plain::weight_bits]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.weight_bits (parts : Slice planes.Part) : Result Std.U32 := do
  let i := Slice.len parts
  link.plain.weight_bits_loop { start := 0#usize, «end» := i } parts 0#u32

/-- [aggregate_flat_verify_registered::link::plain::squares]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.squares_loop.body
  (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (squares : Array e.E 32#usize) (x : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array e.E 32#usize)
    × e.E) (Array e.E 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares)
  | some b =>
    let i ← bits >>> b
    if i != 0#u32
    then
      let a ← Array.update squares b x
      let x1 ← e.E.sq x
      ok (cont (iter1, a, x1))
    else ok (cont (iter1, squares, x))

/-- [aggregate_flat_verify_registered::link::plain::squares]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.squares_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.U32)
  (squares : Array e.E 32#usize) (x : e.E) :
  Result (Array e.E 32#usize)
  := do
  loop
    (fun (iter1, squares1, x1) => link.plain.squares_loop.body bits iter1
      squares1 x1)
    (iter, squares, x)

/-- [aggregate_flat_verify_registered::link::plain::squares]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.squares
  (base : e.E) (bits : Std.U32) : Result (Array e.E 32#usize) := do
  let e1 ← e.E.ONE
  let squares := Array.repeat 32#usize e1
  link.plain.squares_loop { start := 0#usize, «end» := 32#usize } bits squares
    base

/-- [aggregate_flat_verify_registered::link::plain::power]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.power_loop.body
  (squares : Array e.E 32#usize) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (x : e.E) (first : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E × Bool) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some b =>
    let i ← weight >>> b
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      if first
      then let x1 ← Array.index_usize squares b
           ok (cont (iter1, x1, false))
      else
        let e1 ← Array.index_usize squares b
        let x1 ← e.E.Insts.CoreOpsArithMulEE.mul x e1
        ok (cont (iter1, x1, false))
    else ok (cont (iter1, x, first))

/-- [aggregate_flat_verify_registered::link::plain::power]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.power_loop
  (iter : core.ops.range.Range Std.Usize) (squares : Array e.E 32#usize)
  (weight : Std.U32) (x : e.E) (first : Bool) :
  Result e.E
  := do
  loop
    (fun (iter1, x1, first1) => link.plain.power_loop.body squares weight iter1
      x1 first1)
    (iter, x, first)

/-- [aggregate_flat_verify_registered::link::plain::power]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.power
  (squares : Array e.E 32#usize) (weight : Std.U32) : Result e.E := do
  let x ← e.E.ONE
  link.plain.power_loop { start := 0#usize, «end» := 32#usize } squares weight
    x true

/-- [aggregate_flat_verify_registered::link::plain::leaves]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.leaves_loop.body
  (squares : Array e.E 32#usize) (parts : Slice planes.Part)
  (planes1 : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (sum : e.PlainAcc) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.PlainAcc)
    e.PlainAcc)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let p ← Slice.index_usize parts i
    let e1 ← Slice.index_usize planes1 p.plane
    let p1 ← Slice.index_usize parts i
    let e2 ← link.plain.power squares p1.weight
    let e3 ← e.E.plus_one e2
    let sum1 ← e.PlainAcc.add_prod sum e1 e3
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::link::plain::leaves]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (squares : Array e.E 32#usize)
  (parts : Slice planes.Part) (planes1 : Slice e.E) (sum : e.PlainAcc) :
  Result e.PlainAcc
  := do
  loop
    (fun (iter1, sum1) => link.plain.leaves_loop.body squares parts planes1
      iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::link::plain::leaves]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.leaves
  (squares : Array e.E 32#usize) (parts : Slice planes.Part)
  (planes1 : Slice e.E) :
  Result e.E
  := do
  let sum ← e.PlainAcc.Insts.CoreDefaultDefault.default
  let i := Slice.len parts
  let sum1 ←
    link.plain.leaves_loop { start := 0#usize, «end» := i } squares parts
      planes1 sum
  e.PlainAcc.reduce sum1

/-- [aggregate_flat_verify_registered::link::plain::segment]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.segment_loop.body
  (bases : Slice e.E) (parts : Slice planes.Part) (planes1 : Slice e.E)
  (entries : Slice e.E) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : e.PlainAcc) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.PlainAcc)
    e.PlainAcc)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some x =>
    let e1 ← Slice.index_usize entries x
    let e2 ← Slice.index_usize bases x
    let a ← link.plain.squares e2 bits
    let e3 ← link.plain.leaves a parts planes1
    let sum1 ← e.PlainAcc.add_prod sum e1 e3
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::link::plain::segment]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.segment_loop
  (iter : core.ops.range.Range Std.Usize) (bases : Slice e.E)
  (parts : Slice planes.Part) (planes1 : Slice e.E) (entries : Slice e.E)
  (bits : Std.U32) (sum : e.PlainAcc) :
  Result e.PlainAcc
  := do
  loop
    (fun (iter1, sum1) => link.plain.segment_loop.body bases parts planes1
      entries bits iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::link::plain::segment]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.segment
  (bases : Slice e.E) (parts : Slice planes.Part) (planes1 : Slice e.E)
  (entries : Slice e.E) :
  Result e.E
  := do
  let bits ← link.plain.weight_bits parts
  let sum ← e.PlainAcc.Insts.CoreDefaultDefault.default
  let i := Slice.len bases
  let sum1 ←
    link.plain.segment_loop { start := 0#usize, «end» := i } bases parts
      planes1 entries bits sum
  e.PlainAcc.reduce sum1

/-- [aggregate_flat_verify_registered::link::plain::ring_segment]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.ring_segment
  (g : link.plain.Generators) (share : link.Share fq.F) (entries : Slice fq.F)
  (w : link.plain.Weights) (m : Std.Usize) :
  Result e.E
  := do
  let s := alloc.vec.Vec.deref share.parts
  let parts ← link.plain.parts_of s m
  let b ← alloc.vec.Vec.is_empty Global parts
  if b
  then ok e.E.ZERO
  else
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F)
        share.weights m
    let v ← link.plain.Generators.ring_bases g f entries w.count
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref parts
    let s3 := alloc.vec.Vec.deref w.planes
    let s4 := alloc.vec.Vec.deref w.entries
    link.plain.segment s1 s2 s3 s4

/-- [aggregate_flat_verify_registered::link::plain::digest_segment]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.digest_segment
  (g : link.plain.Generators) (share : link.Share fp.Fp)
  (entries : Slice fp.Fp) (w : link.plain.Weights) (m : Std.Usize) :
  Result e.E
  := do
  let s := alloc.vec.Vec.deref share.parts
  let parts ← link.plain.parts_of s m
  let b ← alloc.vec.Vec.is_empty Global parts
  if b
  then ok e.E.ZERO
  else
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.Fp)
        share.weights m
    let v ← link.plain.Generators.digest_bases g f entries w.count
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref parts
    let s3 := alloc.vec.Vec.deref w.planes
    let s4 := alloc.vec.Vec.deref w.entries
    link.plain.segment s1 s2 s3 s4

/-- [aggregate_flat_verify_registered::link::plain::total]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.total_loop.body
  (values : Slice e.E) (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let e1 ← Slice.index_usize values i
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::link::plain::total]: loop 0:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.total_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice e.E) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => link.plain.total_loop.body values iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::link::plain::total]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.total (values : Slice e.E) : Result e.E := do
  let i := Slice.len values
  link.plain.total_loop { start := 0#usize, «end» := i } values e.E.ZERO

/-- [aggregate_flat_verify_registered::link::plain::ring_sum]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.ring_sum_loop.body
  (g : link.plain.Generators) (v : alloc.vec.Vec planes.Part)
  (v1 : alloc.vec.Vec fq.F) (v2 : alloc.vec.Vec fq.F) (w : link.plain.Weights)
  (entries : alloc.vec.Vec fq.F) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let s := alloc.vec.Vec.deref entries
    let e1 ←
      link.plain.ring_segment g { parts := v, weights := v1, entry := v2 } s w
        m
    let all1 ← alloc.vec.Vec.push all e1
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::link::plain::ring_sum]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.ring_sum_loop
  (iter : core.ops.range.Range Std.Usize) (g : link.plain.Generators)
  (v : alloc.vec.Vec planes.Part) (v1 : alloc.vec.Vec fq.F)
  (v2 : alloc.vec.Vec fq.F) (w : link.plain.Weights)
  (entries : alloc.vec.Vec fq.F) (all : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, all1) => link.plain.ring_sum_loop.body g v v1 v2 w entries
      iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::link::plain::ring_sum]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.ring_sum
  {T0 : Type} (runRunnerInst : run.Runner T0) (run1 : T0)
  (g : link.plain.Generators) (share : link.Share fq.F)
  (w : link.plain.Weights) :
  Result e.E
  := do
  let s := alloc.vec.Vec.deref share.entry
  let entries ← fq.eq_table s
  let i := alloc.vec.Vec.len share.weights
  let all ←
    link.plain.ring_sum_loop { start := 0#usize, «end» := i } g share.parts
      share.weights share.entry w entries (alloc.vec.Vec.new e.E)
  let s1 := alloc.vec.Vec.deref all
  link.plain.total s1

/-- [aggregate_flat_verify_registered::link::plain::digest_sum]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.plain.digest_sum_loop.body
  (g : link.plain.Generators) (v : alloc.vec.Vec planes.Part)
  (v1 : alloc.vec.Vec fp.Fp) (v2 : alloc.vec.Vec fp.Fp)
  (w : link.plain.Weights) (entries : alloc.vec.Vec fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let s := alloc.vec.Vec.deref entries
    let e1 ←
      link.plain.digest_segment g { parts := v, weights := v1, entry := v2 } s
        w m
    let all1 ← alloc.vec.Vec.push all e1
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::link::plain::digest_sum]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.plain.digest_sum_loop
  (iter : core.ops.range.Range Std.Usize) (g : link.plain.Generators)
  (v : alloc.vec.Vec planes.Part) (v1 : alloc.vec.Vec fp.Fp)
  (v2 : alloc.vec.Vec fp.Fp) (w : link.plain.Weights)
  (entries : alloc.vec.Vec fp.Fp) (all : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, all1) => link.plain.digest_sum_loop.body g v v1 v2 w entries
      iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::link::plain::digest_sum]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.digest_sum
  {T0 : Type} (runRunnerInst : run.Runner T0) (run1 : T0)
  (g : link.plain.Generators) (share : link.Share fp.Fp)
  (w : link.plain.Weights) :
  Result e.E
  := do
  let s := alloc.vec.Vec.deref share.entry
  let entries ← fp.eq_table s
  let i := alloc.vec.Vec.len share.weights
  let all ←
    link.plain.digest_sum_loop { start := 0#usize, «end» := i } g share.parts
      share.weights share.entry w entries (alloc.vec.Vec.new e.E)
  let s1 := alloc.vec.Vec.deref all
  link.plain.total s1

/-- [aggregate_flat_verify_registered::link::plain::sums]:
    Source: 'aggregate/flat-verify/src/link/plain.rs' -/
def _root_.aggregate_flat_verify_registered.link.plain.sums
  {T0 : Type} (runRunnerInst : run.Runner T0) (side : link.Side) (run1 : T0)
  (generators : link.plain.Generators) :
  Result (core.result.Result (Array e.E 2#usize) Refusal)
  := do
  let s := alloc.vec.Vec.deref side.plane
  let v ← e.eq_table s
  let s1 := alloc.vec.Vec.deref side.entry
  let v1 ← e.eq_table s1
  let i ← 8#usize * side.vectors
  let e1 ←
    link.plain.ring_sum runRunnerInst run1 generators side.ring
      { planes := v, entries := v1, count := i }
  let e2 ←
    link.plain.digest_sum runRunnerInst run1 generators side.digest
      { planes := v, entries := v1, count := i }
  ok (core.result.Result.Ok (Array.make 2#usize [ e1, e2 ]))

end aggregate_flat_verify_registered
