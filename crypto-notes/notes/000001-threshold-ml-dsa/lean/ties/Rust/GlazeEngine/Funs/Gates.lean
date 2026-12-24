-- Written by code/translate.sh from the crate glaze-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeEngine.Types
import Rust.GlazeEngine.Ext
import Rust.GlazeEngine.Funs.Place
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_engine

variable [X : Ext]

/-- [glaze_engine::gates::TABLE_DONE]
    Source: 'glaze/engine/src/gates.rs' -/
@[global_simps, irreducible] def _root_.glaze_engine.gates.TABLE_DONE : Std.Usize := 5#usize

/-- [glaze_engine::gates::table_coefficients]: loop body 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.table_coefficients_loop0_loop0.body
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← lift (~~~ j)
    let i1 ← lift (i &&& s)
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← core.num.U64.count_ones i2
    let i4 ← i3 % 2#u32
    let i5 ← Array.index_usize glaze.tables.COMB j
    let i6 ← lift (UScalar.hcast .I64 i5)
    let x ← moulin_core.field.Fp.from_i64 i6
    if i4 = 1#u32
    then
      let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub sum x
      ok (cont (iter1, sum1))
    else
      let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add sum x
      ok (cont (iter1, sum1))

/-- [glaze_engine::gates::table_coefficients]: loop 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.table_coefficients_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize)
  (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => gates.table_coefficients_loop0_loop0.body s iter1
      sum1)
    (iter, sum)

/-- [glaze_engine::gates::table_coefficients]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.table_coefficients_loop0.body
  (inverse : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : Array moulin_core.field.Fp 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    moulin_core.field.Fp 128#usize)) (Array moulin_core.field.Fp 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let sum ←
      gates.table_coefficients_loop0_loop0
        { start := 0#usize, «end» := 128#usize } s moulin_core.field.Fp.ZERO
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul sum inverse
    let a ← Array.update out s f
    ok (cont (iter1, a))

/-- [glaze_engine::gates::table_coefficients]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.table_coefficients_loop0
  (iter : core.ops.range.Range Std.Usize) (inverse : moulin_core.field.Fp)
  (out : Array moulin_core.field.Fp 128#usize) :
  Result (Array moulin_core.field.Fp 128#usize)
  := do
  loop
    (fun (iter1, out1) => gates.table_coefficients_loop0.body inverse iter1
      out1)
    (iter, out)

/-- [glaze_engine::gates::table_coefficients]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.table_coefficients
  : Result (Array moulin_core.field.Fp 128#usize) := do
  let f ← moulin_core.field.Fp.from_i64 128#i64
  let inverse ← moulin_core.field.Fp.inv f
  let out := Array.repeat 128#usize moulin_core.field.Fp.ZERO
  gates.table_coefficients_loop0 { start := 0#usize, «end» := 128#usize }
    inverse out

/-- [glaze_engine::gates::top]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.top
  (chain : Std.Usize) (far : Std.U64) : Result moulin_core.field.Fp := do
  let i ← glaze.params.UNITS_PER_LN2
  let i1 ← lift (UScalar.hcast .I64 i)
  let unit ← moulin_core.field.Fp.from_i64 i1
  let i2 ← lift (UScalar.hcast .I64 far)
  let f ← moulin_core.field.Fp.from_i64 i2
  let f1 ← moulin_core.field.Fp.inv unit
  let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
  let i3 ← lift (UScalar.hcast .I64 chain)
  let f3 ← moulin_core.field.Fp.from_i64 i3
  moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::new]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.new
  (place1 : place.Placement) (far : Std.U64) : Result gates.Gates := do
  let p ← place.Placement.Insts.CoreCloneClone.clone place1
  let a ← gates.table_coefficients
  let a1 := Array.repeat 3#usize moulin_mpc.program.Opened.NOWHERE
  ok
    {
      place := p,
      far,
      stage := 0#usize,
      coefficients := a,
      inverses := (alloc.vec.Vec.new (alloc.vec.Vec moulin_core.field.Fp)),
      stored := (alloc.vec.Vec.new moulin_mpc.program.Stored),
      next_bit := none,
      chain := moulin_mpc.program.Wires.NONE,
      pairs :=
        (alloc.vec.Vec.new
          (moulin_mpc.program.Wires
          ×
          moulin_mpc.program.Stored)),
      triple := moulin_mpc.program.Wires.NONE,
      level := (alloc.vec.Vec.new moulin_mpc.program.Wires),
      links := a1,
      tie := moulin_mpc.program.Opened.NOWHERE,
      e := moulin_mpc.program.Wires.NONE
    }

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::last]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.last (self : gates.Gates) : Result Std.Usize := do
  let i ← self.place.chain - 2#usize
  core.cmp.Ord.max.trait_default core.cmp.OrdUsize i gates.TABLE_DONE

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::number]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.number
  (self : gates.Gates) (s : place.Sign) : Result Std.Usize := do
  match s with
  | place.Sign.Chain i => ok i
  | place.Sign.Index i => self.place.chain + i

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::sign_at]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.sign_at
  (self : gates.Gates) (i : Std.Usize) : Result place.Sign := do
  if i < self.place.chain
  then ok (place.Sign.Chain i)
  else let i1 ← i - self.place.chain
       ok (place.Sign.Index i1)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::keys]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.keys_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (s : moulin_mpc.mac.Stacks)
  (a : Array Std.Usize 4#usize) (a1 : Array Std.Usize 4#usize)
  (l : moulin_mpc.layout.Layout) (later : Bool) (l1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let i2 ←
      place.Placement.key
        {
          attempts := i,
          chain := i1,
          «stacks» := s,
          first := a,
          groups := a1,
          layout := l
        } k later l1
    let w1 ← moulin_mpc.program.Wire.slot i2
    let w2 ← alloc.vec.Vec.push w w1
    ok (cont (iter1, w2))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::keys]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.keys_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (s : moulin_mpc.mac.Stacks) (a : Array Std.Usize 4#usize)
  (a1 : Array Std.Usize 4#usize) (l : moulin_mpc.layout.Layout) (later : Bool)
  (l1 : Std.Usize) (w : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, w1) => gates.Gates.keys_loop.body i i1 s a a1 l later l1 iter1
      w1)
    (iter, w)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::keys]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.keys
  (self : gates.Gates) (program : moulin_mpc.program.Program) (later : Bool)
  (l : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let w :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire self.place.attempts
  let w1 ←
    gates.Gates.keys_loop { start := 0#usize, «end» := self.place.attempts }
      self.place.attempts self.place.chain self.place.stacks self.place.first
      self.place.groups self.place.layout later l w
  let s := alloc.vec.Vec.deref w1
  moulin_mpc.program.Program.list program s

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::sources]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.sources_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (s : moulin_mpc.mac.Stacks)
  (a : Array Std.Usize 4#usize) (a1 : Array Std.Usize 4#usize)
  (l : moulin_mpc.layout.Layout) (s1 : place.Sign)
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let i2 ←
      place.Placement.sign
        {
          attempts := i,
          chain := i1,
          «stacks» := s,
          first := a,
          groups := a1,
          layout := l
        } s1 k
    let w1 ← moulin_mpc.program.Wire.slot i2
    let w2 ← alloc.vec.Vec.push w w1
    ok (cont (iter1, w2))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::sources]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.sources_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (s : moulin_mpc.mac.Stacks) (a : Array Std.Usize 4#usize)
  (a1 : Array Std.Usize 4#usize) (l : moulin_mpc.layout.Layout)
  (s1 : place.Sign) (w : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, w1) => gates.Gates.sources_loop.body i i1 s a a1 l s1 iter1
      w1)
    (iter, w)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::sources]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.sources
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let w :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire self.place.attempts
  let w1 ←
    gates.Gates.sources_loop { start := 0#usize, «end» := self.place.attempts }
      self.place.attempts self.place.chain self.place.stacks self.place.first
      self.place.groups self.place.layout s w
  let s1 := alloc.vec.Vec.deref w1
  moulin_mpc.program.Program.list program s1

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::twin]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.twin_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (s : moulin_mpc.mac.Stacks)
  (a : Array Std.Usize 4#usize) (a1 : Array Std.Usize 4#usize)
  (l : moulin_mpc.layout.Layout) (s1 : place.Sign) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    let i2 ←
      place.Placement.twin
        {
          attempts := i,
          chain := i1,
          «stacks» := s,
          first := a,
          groups := a1,
          layout := l
        } s1 j k
    let w1 ← moulin_mpc.program.Wire.slot i2
    let w2 ← alloc.vec.Vec.push w w1
    ok (cont (iter1, w2))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::twin]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.twin_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (s : moulin_mpc.mac.Stacks) (a : Array Std.Usize 4#usize)
  (a1 : Array Std.Usize 4#usize) (l : moulin_mpc.layout.Layout)
  (s1 : place.Sign) (j : Std.Usize) (w : alloc.vec.Vec moulin_mpc.program.Wire)
  :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, w1) => gates.Gates.twin_loop.body i i1 s a a1 l s1 j iter1 w1)
    (iter, w)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::twin]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.twin
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  (j : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let w :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire self.place.attempts
  let w1 ←
    gates.Gates.twin_loop { start := 0#usize, «end» := self.place.attempts }
      self.place.attempts self.place.chain self.place.stacks self.place.first
      self.place.groups self.place.layout s j w
  let s1 := alloc.vec.Vec.deref w1
  moulin_mpc.program.Program.list program s1

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::by_sign]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.by_sign
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  (j : Std.Usize) (y : moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let (a, program1) ← gates.Gates.sources self program s
  let (r, program2) ← gates.Gates.twin self program1 s j
  let i ← gates.Gates.number self s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Stored) self.stored i
  moulin_mpc.program.Program.times_sign program2 a s1 y r

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::signed]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.signed
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  (scale : moulin_core.field.Fp) :
  Result (moulin_mpc.program.Input × moulin_mpc.program.Program)
  := do
  let (a, program1) ← gates.Gates.sources self program s
  let i ← gates.Gates.number self s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Stored) self.stored i
  let f ← moulin_mpc.program.Factor.stored scale s1
  ok ({ wires := a, factor := f }, program1)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::product]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.product_loop.body
  (x : alloc.vec.Vec moulin_core.field.Fp)
  (y : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (both : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done both)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) x k
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) y k
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let both1 ← alloc.vec.Vec.push both f2
    ok (cont (iter1, both1))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::product]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.product_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec moulin_core.field.Fp)
  (y : alloc.vec.Vec moulin_core.field.Fp)
  (both : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, both1) => gates.Gates.product_loop.body x y iter1 both1)
    (iter, both)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::product]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.product
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  (t : place.Sign) :
  Result ((moulin_mpc.program.Wires × moulin_mpc.program.Stored) ×
    moulin_mpc.program.Program)
  := do
  let (a, program1) ← gates.Gates.sources self program s
  let (b, program2) ← gates.Gates.sources self program1 t
  let (wires, program3) ← moulin_mpc.program.Program.products_of program2 a b
  let i ← gates.Gates.number self s
  let x ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.field.Fp)) self.inverses i
  let i1 ← gates.Gates.number self t
  let y ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      moulin_core.field.Fp)) self.inverses i1
  let i2 := alloc.vec.Vec.len x
  let both := alloc.vec.Vec.with_capacity moulin_core.field.Fp i2
  let i3 := alloc.vec.Vec.len x
  let both1 ←
    gates.Gates.product_loop { start := 0#usize, «end» := i3 } x y both
  let s1 := alloc.vec.Vec.deref both1
  let (s2, program4) ← moulin_mpc.program.Program.store program3 s1
  ok ((wires, s2), program4)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::open_e]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.open_e_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (s : moulin_mpc.mac.Stacks)
  (a : Array Std.Usize 4#usize) (a1 : Array Std.Usize 4#usize)
  (l : moulin_mpc.layout.Layout) (iter : core.ops.range.Range Std.Usize)
  (masks : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Wire)) (alloc.vec.Vec moulin_mpc.program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some k =>
    let (i2, _) ←
      place.Placement.mask
        {
          attempts := i,
          chain := i1,
          «stacks» := s,
          first := a,
          groups := a1,
          layout := l
        } k 0#usize
    let w ← moulin_mpc.program.Wire.slot i2
    let masks1 ← alloc.vec.Vec.push masks w
    ok (cont (iter1, masks1))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::open_e]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.open_e_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (s : moulin_mpc.mac.Stacks) (a : Array Std.Usize 4#usize)
  (a1 : Array Std.Usize 4#usize) (l : moulin_mpc.layout.Layout)
  (masks : alloc.vec.Vec moulin_mpc.program.Wire) :
  Result (alloc.vec.Vec moulin_mpc.program.Wire)
  := do
  loop
    (fun (iter1, masks1) => gates.Gates.open_e_loop.body i i1 s a a1 l iter1
      masks1)
    (iter, masks)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::open_e]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.open_e
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  let i ← glaze.params.UNITS_PER_LN2
  let i1 ← lift (UScalar.hcast .I64 i)
  let unit ← moulin_core.field.Fp.from_i64 i1
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Wires) self.level 0#usize
  let (w1, program1) ←
    moulin_mpc.program.Program.combine program self.chain unit w
      moulin_core.field.Fp.ONE
  let masks :=
    alloc.vec.Vec.with_capacity moulin_mpc.program.Wire self.place.attempts
  let masks1 ←
    gates.Gates.open_e_loop { start := 0#usize, «end» := self.place.attempts }
      self.place.attempts self.place.chain self.place.stacks self.place.first
      self.place.groups self.place.layout masks
  let s := alloc.vec.Vec.deref masks1
  let (masks2, program2) ← moulin_mpc.program.Program.list program1 s
  let (o, program3) ← moulin_mpc.program.Program.open_masked program2 w1 masks2
  ok ({ self with tie := o, e := w1 }, program3)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::merge]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.merge
  (self : gates.Gates) (program : moulin_mpc.program.Program)
  (x : moulin_mpc.program.Wires) (s : place.Sign) (j : Std.Usize)
  (y : moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let (w, program1) ← gates.Gates.by_sign self program s j y
  moulin_mpc.program.Program.combine program1 x moulin_core.field.Fp.ONE w
    moulin_core.field.Fp.ONE

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::root]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.root
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Wires) self.level 0#usize
  let w1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Wires) self.level 1#usize
  let (root, program1) ←
    gates.Gates.merge self program w (place.Sign.Index 3#usize) 0#usize w1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ root ] : Array
      moulin_mpc.program.Wires 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok ({ self with level := ret }, program1)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::second]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.second
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Wires) self.level 0#usize
  let w1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Wires) self.level 1#usize
  let (out, program1) ←
    gates.Gates.merge self program w (place.Sign.Index 4#usize) 4#usize w1
  let w2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Wires) self.level 2#usize
  let w3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.program.Wires) self.level 3#usize
  let (inside, program2) ←
    gates.Gates.merge self program1 w2 (place.Sign.Index 5#usize) 4#usize w3
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ out, inside ] : Array
      moulin_mpc.program.Wires 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok ({ self with level := ret }, program2)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::third]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.third_loop.body
  (self : gates.Gates) (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (level : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (gates.Gates × moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program, level))
  | some i =>
    let i1 ← 2#usize * i
    let low ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.level i1
    let i2 ← 2#usize * i
    let i3 ← i2 + 1#usize
    let high ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_mpc.program.Wires) self.level i3
    let (w, program1) ←
      gates.Gates.merge self program low (place.Sign.Index 6#usize) i high
    let level1 ← alloc.vec.Vec.push level w
    ok (cont (iter1, program1, level1))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::third]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.third_loop
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program)
  (level : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (gates.Gates × moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, level1) => gates.Gates.third_loop.body self iter1
      program1 level1)
    (iter, program, level)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::third]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.third
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  let level := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires 4#usize
  let (self1, program1, level1) ←
    gates.Gates.third_loop { start := 0#usize, «end» := 4#usize } self program
      level
  ok ({ self1 with level := level1 }, program1)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::form]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.form_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (s : moulin_mpc.mac.Stacks)
  (a : Array Std.Usize 4#usize) (a1 : Array Std.Usize 4#usize)
  (l : moulin_mpc.layout.Layout) (i2 : Std.U64) (i3 : Std.Usize)
  (c : Array moulin_core.field.Fp 128#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (a2 : Array moulin_mpc.program.Opened 3#usize)
  (o1 : moulin_mpc.program.Opened) (w2 : moulin_mpc.program.Wires)
  (t : Std.Usize) (c1 : Array moulin_core.field.Fp 128#usize)
  (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Input))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Input)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (program, inputs))
  | some i4 =>
    let i5 ← 1#usize <<< i4
    let i6 ← lift (t ||| i5)
    let f ← Array.index_usize c1 i6
    let (i7, program1) ←
      gates.Gates.signed
        {
          place :=
            {
              attempts := i,
              chain := i1,
              «stacks» := s,
              first := a,
              groups := a1,
              layout := l
            },
          far := i2,
          stage := i3,
          coefficients := c,
          inverses := v,
          stored := v1,
          next_bit := o,
          chain := w,
          pairs := v2,
          triple := w1,
          level := v3,
          links := a2,
          tie := o1,
          e := w2
        } program (place.Sign.Index i4) f
    let inputs1 ← alloc.vec.Vec.push inputs i7
    ok (cont (iter1, program1, inputs1))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::form]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.form_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (s : moulin_mpc.mac.Stacks) (a : Array Std.Usize 4#usize)
  (a1 : Array Std.Usize 4#usize) (l : moulin_mpc.layout.Layout) (i2 : Std.U64)
  (i3 : Std.Usize) (c : Array moulin_core.field.Fp 128#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (a2 : Array moulin_mpc.program.Opened 3#usize)
  (o1 : moulin_mpc.program.Opened) (w2 : moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program) (t : Std.Usize)
  (c1 : Array moulin_core.field.Fp 128#usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Input))
  := do
  loop
    (fun (iter1, program1, inputs1) => gates.Gates.form_loop0.body i i1 s a a1
      l i2 i3 c v v1 o w v2 w1 v3 a2 o1 w2 t c1 iter1 program1 inputs1)
    (iter, program, inputs)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::form]: loop body 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.form_loop1.body
  (v : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (t : Std.Usize) (c : Array moulin_core.field.Fp 128#usize)
  (masks : Array Std.Usize 3#usize) (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_mpc.program.Input)) (alloc.vec.Vec moulin_mpc.program.Input))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some p =>
    let (w, inv) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_mpc.program.Wires × moulin_mpc.program.Stored)) v p
    let i ← Array.index_usize masks p
    let i1 ← lift (t ||| i)
    let f ← Array.index_usize c i1
    let f1 ← moulin_mpc.program.Factor.stored f inv
    let inputs1 ←
      alloc.vec.Vec.push inputs ({ wires := w, factor := f1 } :
        moulin_mpc.program.Input)
    ok (cont (iter1, inputs1))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::form]: loop 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.form_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (t : Std.Usize) (c : Array moulin_core.field.Fp 128#usize)
  (inputs : alloc.vec.Vec moulin_mpc.program.Input)
  (masks : Array Std.Usize 3#usize) :
  Result (alloc.vec.Vec moulin_mpc.program.Input)
  := do
  loop
    (fun (iter1, inputs1) => gates.Gates.form_loop1.body v t c masks iter1
      inputs1)
    (iter, inputs)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::form]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.form
  (self : gates.Gates) (program : moulin_mpc.program.Program) (t : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let ones ← moulin_mpc.program.Program.ones program self.place.attempts
  let f ← Array.index_usize self.coefficients t
  let f1 ← moulin_mpc.program.Factor.number f
  let y ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [ { wires := ones, factor := f1 } ] : Array
      moulin_mpc.program.Input 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (program1, inputs) ←
    gates.Gates.form_loop0 { start := 0#usize, «end» := 3#usize }
      self.place.attempts self.place.chain self.place.stacks self.place.first
      self.place.groups self.place.layout self.far self.stage self.coefficients
      self.inverses self.stored self.next_bit self.chain self.pairs self.triple
      self.level self.links self.tie self.e program t self.coefficients ret
  let inputs1 ←
    gates.Gates.form_loop1 { start := 0#usize, «end» := 3#usize } self.pairs t
      self.coefficients inputs
      (Array.make 3#usize [ 3#usize, 5#usize, 6#usize ])
  let i ← lift (t ||| 7#usize)
  let f2 ← Array.index_usize self.coefficients i
  let f3 ← moulin_mpc.program.Factor.number f2
  let inputs2 ←
    alloc.vec.Vec.push inputs1 ({ wires := self.triple, factor := f3 } :
      moulin_mpc.program.Input)
  let s := alloc.vec.Vec.deref inputs2
  moulin_mpc.program.Program.lanes program1 s

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::leaf]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.leaf
  (self : gates.Gates) (program : moulin_mpc.program.Program) (b : Std.Usize)
  (x : Std.Usize) (z : Std.Usize) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let (given, var) ←
    if b = 0#usize
    then
      do
      let i ← x <<< 4#i32
      let i1 ← z <<< 6#i32
      let i2 ← lift (i ||| i1)
      ok (i2, 5#usize)
    else
      do
      let i ← 1#usize <<< 3#i32
      let i1 ← x <<< 5#i32
      let i2 ← lift (i ||| i1)
      let i3 ← z <<< 6#i32
      let i4 ← lift (i2 ||| i3)
      ok (i4, 4#usize)
  let (low, program1) ← gates.Gates.form self program given
  let i ← 1#usize <<< var
  let i1 ← lift (given ||| i)
  let (high, program2) ← gates.Gates.form self program1 i1
  let i2 ← 2#usize * x
  let i3 ← i2 + z
  gates.Gates.merge self program2 low (place.Sign.Index var) i3 high

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::leaves]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.leaves_loop.body
  (self : gates.Gates) (iter : core.ops.range.Range Std.Usize)
  (program : moulin_mpc.program.Program)
  (level : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires))
    (moulin_mpc.program.Program × (alloc.vec.Vec moulin_mpc.program.Wires)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, level))
  | some i =>
    let i1 ← i / 4#usize
    let i2 ← i / 2#usize
    let i3 ← i2 % 2#usize
    let i4 ← i % 2#usize
    let (w, program1) ← gates.Gates.leaf self program i1 i3 i4
    let level1 ← alloc.vec.Vec.push level w
    ok (cont (iter1, program1, level1))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::leaves]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program)
  (level : alloc.vec.Vec moulin_mpc.program.Wires) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_mpc.program.Wires))
  := do
  loop
    (fun (iter1, program1, level1) => gates.Gates.leaves_loop.body self iter1
      program1 level1)
    (iter, program, level)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::leaves]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.leaves
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  let level := alloc.vec.Vec.with_capacity moulin_mpc.program.Wires 8#usize
  let (program1, level1) ←
    gates.Gates.leaves_loop { start := 0#usize, «end» := 8#usize } self program
      level
  ok ({ self with level := level1 }, program1)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::chain_step]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.chain_step
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  match self.next_bit with
  | none => ok (self, program)
  | some i =>
    let ones ← moulin_mpc.program.Program.ones program self.place.attempts
    let (y, program1) ←
      moulin_mpc.program.Program.combine program self.chain
        moulin_core.field.Fp.ONE ones moulin_core.field.Fp.ONE
    let (w, program2) ←
      gates.Gates.by_sign self program1 (place.Sign.Chain i) 0#usize y
    let f ← moulin_mpc.program.HALF
    let f1 ← moulin_mpc.program.HALF
    let (w1, program3) ← moulin_mpc.program.Program.combine program2 y f w f1
    let o ← lift (Usize.checked_sub i 1#usize)
    ok ({ self with next_bit := o, chain := w1 }, program3)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::roots]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.roots_loop0.body
  (attempts : Std.Usize) (i : Std.Usize) (s : moulin_mpc.mac.Stacks)
  (a : Array Std.Usize 4#usize) (a1 : Array Std.Usize 4#usize)
  (l : moulin_mpc.layout.Layout) (program : moulin_mpc.program.Program)
  (s1 : place.Sign) (iter : core.ops.range.Range Std.Usize)
  (squares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (moulin_mpc.program.Program × (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (program, squares))
  | some k =>
    let i1 ←
      place.Placement.sign
        {
          attempts,
          chain := i,
          «stacks» := s,
          first := a,
          groups := a1,
          layout := l
        } s1 k
    let i2 ← moulin_mpc.layout.Layout.square program.layout i1
    let f ← moulin_mpc.program.Program.opened_product program i2
    let squares1 ← alloc.vec.Vec.push squares f
    ok (cont (iter1, squares1))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::roots]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.roots_loop0
  (iter : core.ops.range.Range Std.Usize) (attempts : Std.Usize)
  (i : Std.Usize) (s : moulin_mpc.mac.Stacks) (a : Array Std.Usize 4#usize)
  (a1 : Array Std.Usize 4#usize) (l : moulin_mpc.layout.Layout)
  (program : moulin_mpc.program.Program) (s1 : place.Sign)
  (squares : alloc.vec.Vec moulin_core.field.Fp) :
  Result (moulin_mpc.program.Program × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, squares1) => gates.Gates.roots_loop0.body attempts i s a a1 l
      program s1 iter1 squares1)
    (iter, squares)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::roots]: loop body 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.roots_loop1.body
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sound)
  | some k =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) inverses k
    let b ←
      core.cmp.PartialEq.ne.trait_default
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, sound && b))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::roots]: loop 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.roots_loop1
  (iter : core.ops.range.Range Std.Usize)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) (sound : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, sound1) => gates.Gates.roots_loop1.body inverses iter1 sound1)
    (iter, sound)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::roots]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.roots
  (self : gates.Gates) (program : moulin_mpc.program.Program) (s : place.Sign)
  :
  Result (Bool × gates.Gates × moulin_mpc.program.Program)
  := do
  let squares :=
    alloc.vec.Vec.with_capacity moulin_core.field.Fp self.place.attempts
  let (program1, squares1) ←
    gates.Gates.roots_loop0 { start := 0#usize, «end» := self.place.attempts }
      self.place.attempts self.place.chain self.place.stacks self.place.first
      self.place.groups self.place.layout program s squares
  let s1 := alloc.vec.Vec.deref squares1
  let inverses ← moulin_core.field.Fp.inverse_roots s1
  let sound ←
    gates.Gates.roots_loop1 { start := 0#usize, «end» := self.place.attempts }
      inverses true
  let s2 := alloc.vec.Vec.deref inverses
  let (s3, program2) ← moulin_mpc.program.Program.store program1 s2
  let v ← alloc.vec.Vec.push self.stored s3
  let v1 ← alloc.vec.Vec.push self.inverses inverses
  ok (sound, { self with inverses := v1, stored := v }, program2)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::start]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.start_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program) (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Gates ×
    moulin_mpc.program.Program × Bool) (gates.Gates ×
    moulin_mpc.program.Program × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program, sound))
  | some i =>
    let s ← gates.Gates.sign_at self i
    let (b, self1, program1) ← gates.Gates.roots self program s
    ok (cont (iter1, self1, program1, sound && b))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::start]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.start_loop0
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program) (sound : Bool) :
  Result (gates.Gates × moulin_mpc.program.Program × Bool)
  := do
  loop
    (fun (iter1, self1, program1, sound1) => gates.Gates.start_loop0.body iter1
      self1 program1 sound1)
    (iter, self, program, sound)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::start]: loop body 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.start_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × gates.Gates ×
    moulin_mpc.program.Program) (gates.Gates × moulin_mpc.program.Program))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, program))
  | some l =>
    let (first, program1) ← gates.Gates.keys self program false l
    let (later, program2) ← gates.Gates.keys self program1 true l
    let (o1, program3) ←
      moulin_mpc.program.Program.open_masked program2 first later
    let a ← Array.update self.links l o1
    ok (cont (iter1, { self with links := a }, program3))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::start]: loop 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.start_loop1
  (iter : core.ops.range.Range Std.Usize) (self : gates.Gates)
  (program : moulin_mpc.program.Program) :
  Result (gates.Gates × moulin_mpc.program.Program)
  := do
  loop
    (fun (iter1, self1, program1) => gates.Gates.start_loop1.body iter1 self1
      program1)
    (iter, self, program)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::start]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.start
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × gates.Gates ×
    moulin_mpc.program.Program)
  := do
  let i ← self.place.chain + place.INDEX
  let (self1, program1, sound) ←
    gates.Gates.start_loop0 { start := 0#usize, «end» := i } self program true
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.OpenedValue sound
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (self2, program2) ←
      gates.Gates.start_loop1 { start := 0#usize, «end» := 3#usize } self1
        program1
    let f ← gates.top self.place.chain self2.far
    let f1 ←
      moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add
        moulin_core.field.Fp.ONE f
    let f2 ← moulin_mpc.program.HALF
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_mpc.program.HALF
    let q ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
    let i1 ← self.place.chain - 2#usize
    let i2 ← self.place.chain - 1#usize
    let ((both, inverses), program3) ←
      gates.Gates.product self2 program2 (place.Sign.Chain i1)
        (place.Sign.Chain i2)
    let ones ← moulin_mpc.program.Program.ones program3 self.place.attempts
    let f5 ← moulin_mpc.program.HALF
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f5 q
    let f7 ← moulin_mpc.program.Factor.number f6
    let f8 ← moulin_mpc.program.HALF
    let f9 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f8 q
    let (i3, program4) ←
      gates.Gates.signed self2 program3 (place.Sign.Chain i1) f9
    let (i4, program5) ←
      gates.Gates.signed self2 program4 (place.Sign.Chain i2) q
    let f10 ← moulin_mpc.program.Factor.stored q inverses
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [
          ({ wires := ones, factor := f7 } : moulin_mpc.program.Input), i3, i4,
          ({ wires := both, factor := f10 } : moulin_mpc.program.Input)
          ]))
    let (w, program6) ← moulin_mpc.program.Program.lanes program5 s
    let i5 ← self.place.chain - 3#usize
    let (self3, program7) ←
      gates.Gates.chain_step { self2 with next_bit := (some i5), chain := w }
        program6
    let s1 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 0#usize
    let s2 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 1#usize
    let ((w01, i01), program8) ← gates.Gates.product self3 program7 s1 s2
    let s3 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 0#usize
    let s4 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 2#usize
    let (p, program9) ← gates.Gates.product self3 program8 s3 s4
    let s5 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 1#usize
    let s6 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 2#usize
    let (p1, program10) ← gates.Gates.product self3 program9 s5 s6
    let y ←
      lift (Std.Array.to_slice (Array.make 3#usize [ (w01, i01), p, p1 ] :
        Array (moulin_mpc.program.Wires × moulin_mpc.program.Stored) 3#usize))
    let ret := alloc.slice.Slice.into_vec y
    let f11 ← moulin_mpc.program.Factor.stored moulin_core.field.Fp.ONE i01
    let s7 ←
      lift (Array.to_slice
        (Array.make 1#usize [
          ({ wires := w01, factor := f11 } : moulin_mpc.program.Input)
          ]))
    let (s01, program11) ← moulin_mpc.program.Program.lanes program10 s7
    let s8 ←
      Array.index_usize
        (Array.make 3#usize [
          place.Sign.Index 0#usize, place.Sign.Index 1#usize, place.Sign.Index
          2#usize
          ]) 2#usize
    let (w1, program12) ←
      gates.Gates.by_sign { self3 with pairs := ret } program11 s8 0#usize s01
    ok (core.result.Result.Ok (), { self3 with pairs := ret, triple := w1 },
      program12)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self1, program1)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::stage]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.impl.stage
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result ((core.result.Result Bool moulin_mpc.error.Abort) × gates.Gates ×
    moulin_mpc.program.Program)
  := do
  let i ← self.stage + 1#usize
  if self.stage = 0#usize
  then
    let (r, self1, program1) ←
      gates.Gates.start { self with stage := i } program
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (core.result.Result.Ok true, self1, program1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r1, self1, program1)
  else
    let (self1, program1) ←
      gates.Gates.chain_step { self with stage := i } program
    let (self2, program2, s) ←
      match self.stage.val with
      | 1 =>
        do
        let (self3, program3) ← gates.Gates.leaves self1 program1
        ok (self3, program3, 1#usize)
      | 2 =>
        do
        let (self3, program3) ← gates.Gates.third self1 program1
        ok (self3, program3, 2#usize)
      | 3 =>
        do
        let (self3, program3) ← gates.Gates.second self1 program1
        ok (self3, program3, 3#usize)
      | 4 =>
        do
        let (self3, program3) ← gates.Gates.root self1 program1
        ok (self3, program3, 4#usize)
      | _ => ok (self1, program1, self.stage)
    let i1 ← gates.Gates.last self2
    let (self3, program3) ←
      if s = i1
      then gates.Gates.open_e self2 program2
      else ok (self2, program2)
    let i2 ← gates.Gates.last self3
    ok (core.result.Result.Ok (s <= i2), self3, program3)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::mac]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.mac
  (self : gates.Gates) (program : moulin_mpc.program.Program) (k : Std.Usize)
  (v : Std.Usize) (l : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let (m, later) ← place.Placement.mask self.place k v
  let i ← place.Placement.key self.place k later l
  let i1 ← moulin_mpc.layout.Layout.product program.layout i m
  let w ← moulin_mpc.program.Wire.slot i1
  let held ← moulin_mpc.program.Program.share program w
  let link ←
    if later
    then
      do
      let o ← Array.index_usize self.links l
      let i2 ← o.first + k
      moulin_mpc.program.Program.opened program i2
    else ok moulin_core.field.Fp.ZERO
  let w1 ← moulin_mpc.program.Wire.slot m
  let f ← moulin_mpc.program.Program.share program w1
  let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul link f
  moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add held f1

/-- [glaze_engine::gates::moved]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.moved (x : moulin_core.field.Fp) : Result glaze_proof.field.Fp := do
  let i ← moulin_core.field.Fp.value x
  glaze_proof.field.Fp.new i

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::coin]: loop body 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.coin_loop0_loop0.body
  (p : place.Placement) (i : Std.U64) (i1 : Std.Usize)
  (a : Array moulin_core.field.Fp 128#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (a1 : Array moulin_mpc.program.Opened 3#usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (w2 : moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program) (k : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (macs : Array (Array glaze_proof.field.Fp 3#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    glaze_proof.field.Fp 3#usize) 5#usize)) (Array (Array glaze_proof.field.Fp
    3#usize) 5#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done macs)
  | some v4 =>
    let f ←
      gates.Gates.mac
        {
          place := p,
          far := i,
          stage := i1,
          coefficients := a,
          inverses := v,
          stored := v1,
          next_bit := o,
          chain := w,
          pairs := v2,
          triple := w1,
          level := v3,
          links := a1,
          tie := { first := i2, step := i3 },
          e := w2
        } program k v4 l
    let f1 ← gates.moved f
    let (a2, index_mut_back) ← Array.index_mut_usize macs v4
    let a3 ← Array.update a2 l f1
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::coin]: loop 1:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.coin_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : place.Placement) (i : Std.U64)
  (i1 : Std.Usize) (a : Array moulin_core.field.Fp 128#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (a1 : Array moulin_mpc.program.Opened 3#usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (w2 : moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program) (k : Std.Usize)
  (macs : Array (Array glaze_proof.field.Fp 3#usize) 5#usize) (l : Std.Usize) :
  Result (Array (Array glaze_proof.field.Fp 3#usize) 5#usize)
  := do
  loop
    (fun (iter1, macs1) => gates.Gates.coin_loop0_loop0.body p i i1 a v v1 o w
      v2 w1 v3 a1 i2 i3 w2 program k l iter1 macs1)
    (iter, macs)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::coin]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.coin_loop0.body
  (p : place.Placement) (i : Std.U64) (i1 : Std.Usize)
  (a : Array moulin_core.field.Fp 128#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (a1 : Array moulin_mpc.program.Opened 3#usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (w2 : moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program) (k : Std.Usize)
  (tie : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (key : Array glaze_proof.field.Fp 3#usize)
  (macs : Array (Array glaze_proof.field.Fp 3#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 3#usize) × (Array (Array glaze_proof.field.Fp 3#usize)
    5#usize)) ((Array glaze_proof.field.Fp 3#usize) × (Array (Array
    glaze_proof.field.Fp 3#usize) 5#usize)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (key, macs))
  | some l =>
    let i4 ← place.Placement.key p k false l
    let w3 ← moulin_mpc.program.Wire.slot i4
    let delta ← moulin_mpc.program.Program.share program w3
    let f ← gates.moved delta
    let a2 ← Array.update key l f
    let f1 ←
      gates.Gates.mac
        {
          place := p,
          far := i,
          stage := i1,
          coefficients := a,
          inverses := v,
          stored := v1,
          next_bit := o,
          chain := w,
          pairs := v2,
          triple := w1,
          level := v3,
          links := a1,
          tie := { first := i2, step := i3 },
          e := w2
        } program k 0#usize l
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul tie delta
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f1 f2
    let f4 ← gates.moved f3
    let (a3, index_mut_back) ← Array.index_mut_usize macs 0#usize
    let a4 ← Array.update a3 l f4
    let a5 := index_mut_back a4
    let macs1 ←
      gates.Gates.coin_loop0_loop0 { start := 1#usize, «end» := place.ROW } p i
        i1 a v v1 o w v2 w1 v3 a1 i2 i3 w2 program k a5 l
    ok (cont (iter1, a2, macs1))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::coin]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.coin_loop0
  (iter : core.ops.range.Range Std.Usize) (p : place.Placement) (i : Std.U64)
  (i1 : Std.Usize) (a : Array moulin_core.field.Fp 128#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (a1 : Array moulin_mpc.program.Opened 3#usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (w2 : moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program) (k : Std.Usize)
  (key : Array glaze_proof.field.Fp 3#usize)
  (macs : Array (Array glaze_proof.field.Fp 3#usize) 5#usize)
  (tie : moulin_core.field.Fp) :
  Result ((Array glaze_proof.field.Fp 3#usize) × (Array (Array
    glaze_proof.field.Fp 3#usize) 5#usize))
  := do
  loop
    (fun (iter1, key1, macs1) => gates.Gates.coin_loop0.body p i i1 a v v1 o w
      v2 w1 v3 a1 i2 i3 w2 program k tie iter1 key1 macs1)
    (iter, key, macs)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::coin]: loop body 2:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.coin_loop1.body
  (p : place.Placement) (program : moulin_mpc.program.Program) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (mu : Array glaze_proof.field.Fp 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    glaze_proof.field.Fp 4#usize)) (Array glaze_proof.field.Fp 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mu)
  | some j =>
    let i ← j + 1#usize
    let (i1, _) ← place.Placement.mask p k i
    let w ← moulin_mpc.program.Wire.slot i1
    let f ← moulin_mpc.program.Program.share program w
    let f1 ← gates.moved f
    let a ← Array.update mu j f1
    ok (cont (iter1, a))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::coin]: loop 2:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.coin_loop1
  (iter : core.ops.range.Range Std.Usize) (p : place.Placement)
  (program : moulin_mpc.program.Program) (k : Std.Usize)
  (mu : Array glaze_proof.field.Fp 4#usize) :
  Result (Array glaze_proof.field.Fp 4#usize)
  := do
  loop
    (fun (iter1, mu1) => gates.Gates.coin_loop1.body p program k iter1 mu1)
    (iter, mu)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::coin]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.coin
  (self : gates.Gates) (program : moulin_mpc.program.Program) (k : Std.Usize) :
  Result glaze.session.Coin
  := do
  let f ← glaze_proof.field.Fp.new 0#u64
  let key := Array.repeat 3#usize f
  let f1 ← glaze_proof.field.Fp.new 0#u64
  let a := Array.repeat 3#usize f1
  let macs := Array.repeat 5#usize a
  let i ← self.tie.first + k
  let tie ← moulin_mpc.program.Program.opened program i
  let (key1, macs1) ←
    gates.Gates.coin_loop0 { start := 0#usize, «end» := 3#usize } self.place
      self.far self.stage self.coefficients self.inverses self.stored
      self.next_bit self.chain self.pairs self.triple self.level self.links
      self.tie.first self.tie.step self.e program k key macs tie
  let f2 ← glaze_proof.field.Fp.new 0#u64
  let mu := Array.repeat 4#usize f2
  let mu1 ←
    gates.Gates.coin_loop1 { start := 0#usize, «end» := 4#usize } self.place
      program k mu
  let w ← moulin_mpc.program.Program.at program self.e k
  let f3 ← moulin_mpc.program.Program.share program w
  let e ← gates.moved f3
  ok { e, mu := mu1, key := key1, macs := macs1 }

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::keep]: loop body 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.gates.Gates.keep_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (s : moulin_mpc.mac.Stacks)
  (a : Array Std.Usize 4#usize) (a1 : Array Std.Usize 4#usize)
  (l : moulin_mpc.layout.Layout) (i2 : Std.U64) (i3 : Std.Usize)
  (a2 : Array moulin_core.field.Fp 128#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (a3 : Array moulin_mpc.program.Opened 3#usize)
  (o1 : moulin_mpc.program.Opened) (w2 : moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program)
  (iter : core.ops.range.Range Std.Usize)
  (coins : alloc.vec.Vec glaze.session.Coin) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze.session.Coin)) (alloc.vec.Vec glaze.session.Coin))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done coins)
  | some k =>
    let c ←
      gates.Gates.coin
        {
          place :=
            {
              attempts := i,
              chain := i1,
              «stacks» := s,
              first := a,
              groups := a1,
              layout := l
            },
          far := i2,
          stage := i3,
          coefficients := a2,
          inverses := v,
          stored := v1,
          next_bit := o,
          chain := w,
          pairs := v2,
          triple := w1,
          level := v3,
          links := a3,
          tie := o1,
          e := w2
        } program k
    let coins1 ← alloc.vec.Vec.push coins c
    ok (cont (iter1, coins1))

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::keep]: loop 0:
    Source: 'glaze/engine/src/gates.rs' -/
@[rust_loop]
def _root_.glaze_engine.gates.Gates.keep_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (s : moulin_mpc.mac.Stacks) (a : Array Std.Usize 4#usize)
  (a1 : Array Std.Usize 4#usize) (l : moulin_mpc.layout.Layout) (i2 : Std.U64)
  (i3 : Std.Usize) (a2 : Array moulin_core.field.Fp 128#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  (v1 : alloc.vec.Vec moulin_mpc.program.Stored) (o : Option Std.Usize)
  (w : moulin_mpc.program.Wires)
  (v2 : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored))
  (w1 : moulin_mpc.program.Wires) (v3 : alloc.vec.Vec moulin_mpc.program.Wires)
  (a3 : Array moulin_mpc.program.Opened 3#usize)
  (o1 : moulin_mpc.program.Opened) (w2 : moulin_mpc.program.Wires)
  (program : moulin_mpc.program.Program)
  (coins : alloc.vec.Vec glaze.session.Coin) :
  Result (alloc.vec.Vec glaze.session.Coin)
  := do
  loop
    (fun (iter1, coins1) => gates.Gates.keep_loop.body i i1 s a a1 l i2 i3 a2 v
      v1 o w v2 w1 v3 a3 o1 w2 program iter1 coins1)
    (iter, coins)

/-- [glaze_engine::gates::{glaze_engine::gates::Gates}::keep]:
    Source: 'glaze/engine/src/gates.rs' -/
def _root_.glaze_engine.gates.Gates.keep
  (self : gates.Gates) (program : moulin_mpc.program.Program) :
  Result (alloc.vec.Vec glaze.session.Coin)
  := do
  let coins :=
    alloc.vec.Vec.with_capacity glaze.session.Coin self.place.attempts
  gates.Gates.keep_loop { start := 0#usize, «end» := self.place.attempts }
    self.place.attempts self.place.chain self.place.stacks self.place.first
    self.place.groups self.place.layout self.far self.stage self.coefficients
    self.inverses self.stored self.next_bit self.chain self.pairs self.triple
    self.level self.links self.tie self.e program coins

end glaze_engine
