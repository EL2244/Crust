-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversCoin.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::claims::SEVEN]
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.claims.SEVEN : Result moulin_core.field.Fp :=
  moulin_core.field.Fp.from_i64 7#i64

/-- [glaze_lasting_levers::claims::weight]:
    Source: 'glaze/lasting-levers/src/claims.rs' -/
def _root_.glaze_lasting_levers.claims.weight
  (layout1 : layout.Layout) (i : Std.Usize) : Result moulin_core.field.Fp := do
  let i1 ← layout.Layout.sevens layout1
  if i < i1
  then claims.SEVEN
  else ok moulin_core.field.Fp.ONE

/-- [glaze_lasting_levers::program::crosses]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.crosses_loop0_loop0.body
  (u : Std.Usize) (first : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 3#usize))) (alloc.vec.Vec (Array Std.Usize 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let a ← x / size
    let b ← x % size
    if a < b
    then
      let i ← 1#usize <<< a
      let i1 ← 1#usize <<< b
      let set ← i + i1
      let i2 ← first + a
      let i3 ← first + b
      if u < 2#usize
      then
        let i4 ← program.HIGH
        let i5 ← Array.index_usize (Array.make 2#usize [ i4, program.LOW ]) u
        let i6 ← i5 + set
        let out1 ←
          alloc.vec.Vec.push out (Array.make 3#usize [ i2, i3, i6 ] : Array
            Std.Usize 3#usize)
        ok (cont (iter1, out1))
      else
        let i4 ← first + b
        let out1 ←
          alloc.vec.Vec.push out (Array.make 3#usize [ i2, i3, i4 ] : Array
            Std.Usize 3#usize)
        ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_lasting_levers::program::crosses]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.crosses_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 3#usize)) (u : Std.Usize)
  (first : Std.Usize) (size : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 3#usize))
  := do
  loop
    (fun (iter1, out1) => program.crosses_loop0_loop0.body u first size iter1
      out1)
    (iter, out)

/-- [glaze_lasting_levers::program::crosses]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.crosses_loop0.body
  (units : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 3#usize))) (alloc.vec.Vec (Array Std.Usize 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) units u
    let first ← Array.index_usize a 0#usize
    let size ← Array.index_usize a 1#usize
    let i ← size * size
    let out1 ←
      program.crosses_loop0_loop0 { start := 0#usize, «end» := i } out u first
        size
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::crosses]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.crosses_loop0
  (iter : core.ops.range.Range Std.Usize)
  (units : alloc.vec.Vec (Array Std.Usize 2#usize))
  (out : alloc.vec.Vec (Array Std.Usize 3#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 3#usize))
  := do
  loop
    (fun (iter1, out1) => program.crosses_loop0.body units iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::crosses]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.crosses
  (layout1 : layout.Layout) :
  Result (alloc.vec.Vec (Array Std.Usize 3#usize))
  := do
  let units ← layout.Layout.units layout1
  let i := alloc.vec.Vec.len units
  program.crosses_loop0 { start := 0#usize, «end» := i } units
    (alloc.vec.Vec.new (Array Std.Usize 3#usize))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Record}::opened_of]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Record.opened_of
  (self : program.Record) (layout1 : layout.Layout) (k : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← k % layout1.per_block
  let i1 ← layout.Layout.impl.masks layout1
  let i2 ← i1 + 1#usize
  let i3 ← i * i2
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
    moulin_core.field.Fp) self.opened { start := i3 }

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Record}::squares_of]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Record.squares_of
  (self : program.Record) (layout1 : layout.Layout) (k : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← k % layout1.per_block
  let i1 ← layout.Layout.sources layout1
  let i2 ← i * i1
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
    moulin_core.field.Fp) self.squares { start := i2 }

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::plain]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.plain (self : program.Tape) : Result Std.Usize := do
  self.sources + self.masks

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::one]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.one (self : program.Tape) : Result Std.Usize := do
  let i ← program.Tape.plain self
  i + 1#usize

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::crossed]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.crossed (self : program.Tape) : Result Std.Usize := do
  let i ← program.Tape.one self
  let i1 ← i + 1#usize
  i1 + self.masks

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::atoms]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.atoms (self : program.Tape) : Result Std.Usize := do
  let i ← program.Tape.crossed self
  let i1 := alloc.vec.Vec.len self.crosses
  i + i1

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::put]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.put
  (self : program.Tape) (cells : Slice moulin_core.field.Fp)
  (formed : Std.Usize) (value : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← program.Tape.atoms self
  let i1 ← i + formed
  let i2 := Slice.len value
  let «at» ← i1 * i2
  let i3 := Slice.len value
  let i4 ← «at» + i3
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) cells
      { start := «at», «end» := i4 }
  let s1 ←
    core.slice.Slice.copy_from_slice moulin_core.field.Fp.Insts.CoreMarkerCopy
      s value
  ok (index_mut_back s1)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::add]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Tape.add_loop.body
  (cells : Slice moulin_core.field.Fp) (cell : Std.Usize)
  (c : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize out i
    let i1 := Slice.len out
    let i2 ← cell * i1
    let i3 ← i2 + i
    let f1 ← Slice.index_usize cells i3
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul c f1
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f2
    let s ← Slice.update out i f3
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::add]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Tape.add_loop
  (iter : core.ops.range.Range Std.Usize) (cells : Slice moulin_core.field.Fp)
  (cell : Std.Usize) (c : moulin_core.field.Fp)
  (out : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => program.Tape.add_loop.body cells cell c iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::add]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.add
  (cells : Slice moulin_core.field.Fp) (cell : Std.Usize)
  (c : moulin_core.field.Fp) (out : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len out
  program.Tape.add_loop { start := 0#usize, «end» := i } cells cell c out

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::add_sum]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Tape.add_sum_loop.body
  (self : program.Tape) (cells : Slice moulin_core.field.Fp)
  (sum : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (c : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← program.Tape.atoms self
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) sum j
    let i2 ← i + i1
    let (_, f) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        moulin_core.field.Fp)) sum j
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul c f
    let out1 ← program.Tape.add cells i2 f1 out
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::add_sum]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Tape.add_sum_loop
  (iter : core.ops.range.Range Std.Usize) (self : program.Tape)
  (cells : Slice moulin_core.field.Fp)
  (sum : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (c : moulin_core.field.Fp) (out : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => program.Tape.add_sum_loop.body self cells sum c iter1
      out1)
    (iter, out)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::add_sum]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.add_sum
  (self : program.Tape) (cells : Slice moulin_core.field.Fp)
  (sum : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (c : moulin_core.field.Fp) (out : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := alloc.vec.Vec.len sum
  program.Tape.add_sum_loop { start := 0#usize, «end» := i } self cells sum c
    out

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::take]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Tape.take_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
  (r : Std.Usize) (used : Std.Usize) (opened : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (cells : Slice moulin_core.field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some j =>
    let v3 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO width
    let value ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
    let t ← Slice.index_usize opened j
    let i3 ←
      program.Tape.one
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        }
    let f ← moulin_mpc.program.HALF
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f t
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 t
    let (v4, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let s1 ← program.Tape.add cells i3 f2 s
    let i4 ← i1 + used
    let i5 ← i4 + j
    let v5 := deref_mut_back1 s1
    let value1 := deref_mut_back v5
    let (v6, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value1
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
    let s3 ← program.Tape.add cells i5 t s2
    let i6 ←
      program.Tape.one
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        }
    let i7 ← i6 + 1#usize
    let i8 ← i7 + used
    let i9 ← i8 + j
    let v7 := deref_mut_back3 s3
    let value2 := deref_mut_back2 v7
    let (v8, deref_mut_back4) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value2
    let (s4, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v8)
    let f3 ← moulin_mpc.program.HALF
    let s5 ← program.Tape.add cells i9 f3 s4
    let v9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Times)) v1 r
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Times)
        v9 j
    let f4 ← moulin_mpc.program.HALF
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f4
    let v10 := deref_mut_back5 s5
    let value3 := deref_mut_back4 v10
    let (v11, deref_mut_back6) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value3
    let (s6, deref_mut_back7) ← lift (alloc.vec.Vec.deref_mut v11)
    let s7 ←
      program.Tape.add_sum
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        } cells t1.squares f5 s6
    let v12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Times)) v1 r
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Times)
        v12 j
    let v13 := deref_mut_back7 s7
    let value4 := deref_mut_back6 v13
    let v14 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value4
    let s8 := alloc.vec.Vec.deref v14
    let cells1 ←
      program.Tape.put
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        } cells t2.target s8
    ok (cont (iter1, cells1))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::take]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Tape.take_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (cells : Slice moulin_core.field.Fp) (width : Std.Usize) (r : Std.Usize)
  (used : Std.Usize) (opened : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, cells1) => program.Tape.take_loop.body i i1 i2 v v1 v2 width r
      used opened iter1 cells1)
    (iter, cells)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::take]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.take
  (self : program.Tape) (cells : Slice moulin_core.field.Fp)
  (width : Std.Usize) (r : Std.Usize) (used : Std.Usize)
  (opened : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      program.Times)) self.rounds r
  let i := alloc.vec.Vec.len v
  program.Tape.take_loop { start := 0#usize, «end» := i } self.chain
    self.sources self.masks self.crosses self.rounds self.end cells width r
    used opened

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::open]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Tape.open_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (sum : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (cells : Slice moulin_core.field.Fp) (width : Std.Usize) (r : Std.Usize)
  (used : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v2 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO width
    let value ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let i3 := alloc.vec.Vec.len v1
    let sum1 ←
      if r < i3
      then
        do
        let v3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec program.Times)) v1 r
        let t ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Times) v3 j
        ok t.sum
      else ok sum
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
    let s1 ←
      program.Tape.add_sum
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := sum
        } cells sum1 moulin_core.field.Fp.ONE s
    let i4 ← i1 + used
    let i5 ← i4 + j
    let f ←
      moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
    let v4 := deref_mut_back1 s1
    let value1 := deref_mut_back v4
    let (v5, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value1
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
    let s3 ← program.Tape.add cells i5 f s2
    let v6 := deref_mut_back3 s3
    let value2 := deref_mut_back2 v6
    let v7 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value2
    let s4 := alloc.vec.Vec.deref v7
    let out1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out s4
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::open]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Tape.open_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (sum : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (cells : Slice moulin_core.field.Fp) (width : Std.Usize) (r : Std.Usize)
  (used : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.Tape.open_loop.body i i1 i2 v v1 sum cells
      width r used iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::open]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.open
  (self : program.Tape) (cells : Slice moulin_core.field.Fp)
  (width : Std.Usize) (r : Std.Usize) (used : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := alloc.vec.Vec.len self.rounds
  let i1 ←
    if r < i
    then
      do
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec program.Times)) self.rounds r
      ok (alloc.vec.Vec.len v)
    else ok 1#usize
  program.Tape.open_loop { start := 0#usize, «end» := i1 } self.chain
    self.sources self.masks self.crosses self.rounds self.end cells width r
    used out

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::start]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Tape.start_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
  (inverses : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (cells : Slice moulin_core.field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some i3 =>
    let v3 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO width
    let value ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
    let value1 ←
      if i3 < i1
      then
        do
        let f ← Slice.index_usize inverses i3
        let f1 ← moulin_mpc.program.HALF
        let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f
        let (v4, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value
        let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
        let s1 ← program.Tape.add cells i3 f2 s
        let i4 ←
          program.Tape.one
            {
              chain := i,
              sources := i1,
              masks := i2,
              crosses := v,
              rounds := v1,
              «end» := v2
            }
        let v5 := deref_mut_back1 s1
        let value2 := deref_mut_back v5
        let (v6, deref_mut_back2) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value2
        let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
        let f3 ← moulin_mpc.program.HALF
        let s3 ← program.Tape.add cells i4 f3 s2
        let v7 := deref_mut_back3 s3
        ok (deref_mut_back2 v7)
      else
        do
        let i4 ←
          program.Tape.one
            {
              chain := i,
              sources := i1,
              masks := i2,
              crosses := v,
              rounds := v1,
              «end» := v2
            }
        let (v4, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value
        let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
        let s1 ← program.Tape.add cells i4 moulin_core.field.Fp.ONE s
        let v5 := deref_mut_back1 s1
        ok (deref_mut_back v5)
    let formed ←
      if i3 < i
      then ok i3
      else
        do
        let i4 ← i + 3#usize
        if i3 < i4
        then let i5 ← i3 - i
             let i6 ← 1#usize <<< i5
             program.LOW + i6
        else
          if i3 < i1
          then
            let i5 ← i3 - i
            let i6 ← i5 - 3#usize
            let i7 ← 1#usize <<< i6
            let i8 ← program.HIGH
            i8 + i7
          else if i3 = i1
               then ok program.LOW
               else program.HIGH
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value1
    let s := alloc.vec.Vec.deref v4
    let cells1 ←
      program.Tape.put
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        } cells formed s
    ok (cont (iter1, cells1))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::start]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Tape.start_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (cells : Slice moulin_core.field.Fp) (width : Std.Usize)
  (inverses : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, cells1) => program.Tape.start_loop0.body i i1 i2 v v1 v2 width
      inverses iter1 cells1)
    (iter, cells)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::start]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Tape.start_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
  (inverses : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (cells : Slice moulin_core.field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some x =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 3#usize)) v x
    let v3 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO width
    let value ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
    let s ← Array.index_usize a 0#usize
    let t ← Array.index_usize a 1#usize
    let target ← Array.index_usize a 2#usize
    let f ← Slice.index_usize inverses s
    let f1 ← moulin_mpc.program.HALF
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f
    let f3 ← Slice.index_usize inverses t
    let f4 ← moulin_mpc.program.HALF
    let g ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 f3
    let i3 ←
      program.Tape.one
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        }
    let f5 ← moulin_mpc.program.HALF
    let f6 ← moulin_mpc.program.HALF
    let f7 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f5 f6
    let (v4, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let s2 ← program.Tape.add cells i3 f7 s1
    let f8 ← moulin_mpc.program.HALF
    let f9 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f8 f2
    let v5 := deref_mut_back1 s2
    let value1 := deref_mut_back v5
    let (v6, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value1
    let (s3, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v6)
    let s4 ← program.Tape.add cells s f9 s3
    let f10 ← moulin_mpc.program.HALF
    let f11 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f10 g
    let v7 := deref_mut_back3 s4
    let value2 := deref_mut_back2 v7
    let (v8, deref_mut_back4) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value2
    let (s5, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v8)
    let s6 ← program.Tape.add cells t f11 s5
    let i4 ←
      program.Tape.crossed
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        }
    let i5 ← i4 + x
    let f12 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 g
    let v9 := deref_mut_back5 s6
    let value3 := deref_mut_back4 v9
    let (v10, deref_mut_back6) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value3
    let (s7, deref_mut_back7) ← lift (alloc.vec.Vec.deref_mut v10)
    let s8 ← program.Tape.add cells i5 f12 s7
    let v11 := deref_mut_back7 s8
    let value4 := deref_mut_back6 v11
    let v12 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value4
    let s9 := alloc.vec.Vec.deref v12
    let cells1 ←
      program.Tape.put
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        } cells target s9
    ok (cont (iter1, cells1))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::start]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Tape.start_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (cells : Slice moulin_core.field.Fp) (width : Std.Usize)
  (inverses : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, cells1) => program.Tape.start_loop1.body i i1 i2 v v1 v2 width
      inverses iter1 cells1)
    (iter, cells)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::start]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.start
  (self : program.Tape) (cells : Slice moulin_core.field.Fp)
  (width : Std.Usize) (inverses : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← self.sources + 2#usize
  let cells1 ←
    program.Tape.start_loop0 { start := 0#usize, «end» := i } self.chain
      self.sources self.masks self.crosses self.rounds self.end cells width
      inverses
  let i1 := alloc.vec.Vec.len self.crosses
  program.Tape.start_loop1 { start := 0#usize, «end» := i1 } self.chain
    self.sources self.masks self.crosses self.rounds self.end cells1 width
    inverses

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::new]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Tape.new_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  («end» : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × moulin_core.field.Fp))) (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «end»)
  | some i =>
    let i1 ← glaze.params.UNITS_PER_LN2
    let i2 ← lift (UScalar.hcast .I64 i1)
    let f ← moulin_core.field.Fp.from_i64 i2
    let end1 ← alloc.vec.Vec.push «end» (i, f)
    ok (cont (iter1, end1))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::new]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Tape.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  («end» : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, end1) => program.Tape.new_loop0.body iter1 end1)
    (iter, «end»)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::new]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Tape.new_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  («end» : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × moulin_core.field.Fp))) (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «end»)
  | some set =>
    let i ← program.TERMS
    let i1 ← i + set
    let end1 ← alloc.vec.Vec.push «end» (i1, moulin_core.field.Fp.ONE)
    ok (cont (iter1, end1))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::new]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Tape.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  («end» : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, end1) => program.Tape.new_loop1.body iter1 end1)
    (iter, «end»)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Tape}::new]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Tape.new
  (layout1 : layout.Layout) (far : Std.U64) : Result program.Tape := do
  let v ← program.forms_of layout1.index
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) v 0#usize
  let v1 ← Array.index_usize a 0#usize
  let s := alloc.vec.Vec.deref v1
  let i ← program.TERMS
  let i1 ← program.HIGH
  let «end» ← program.with i i1 s
  let i2 ← core.num.Usize.div_ceil layout1.chain 2#usize
  let end1 ← program.Tape.new_loop0 { start := 0#usize, «end» := i2 } «end»
  let end2 ← program.Tape.new_loop1 { start := 1#usize, «end» := 8#usize } end1
  let rounds ← program.rounds layout1.chain layout1.index layout1.tree far
  let crosses ← program.crosses layout1
  let i3 ← layout.Layout.sources layout1
  let i4 ← layout.Layout.impl.masks layout1
  ok
    {
      chain := layout1.chain,
      sources := i3,
      masks := i4,
      crosses,
      rounds,
      «end» := end2
    }

/-- [glaze_lasting_levers::program::FORMED]
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.program.FORMED : Result Std.Usize := do let i ← program.TERMS
                                                                        i + 8#usize

/-- [glaze_lasting_levers::program::formulas]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.formulas_loop0.body
  (width : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (cells : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some i =>
    let i1 ← i * width
    let i2 ← i1 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) cells i2
    let cells1 := index_mut_back moulin_core.field.Fp.ONE
    ok (cont (iter1, cells1))

/-- [glaze_lasting_levers::program::formulas]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.formulas_loop0
  (iter : core.ops.range.Range Std.Usize) (width : Std.Usize)
  (cells : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, cells1) => program.formulas_loop0.body width iter1 cells1)
    (iter, cells)

/-- [glaze_lasting_levers::program::formulas]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.formulas_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
  (opened : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (used : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (cells : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec moulin_core.field.Fp)) (Std.Usize ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (used, out, cells))
  | some r =>
    let s := alloc.vec.Vec.deref cells
    let out1 ←
      program.Tape.open
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        } s width r used out
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut cells)
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp)
        opened { start := used }
    let s3 ←
      program.Tape.take
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        } s1 width r used s2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Times)) v1 r
    let i3 := alloc.vec.Vec.len v3
    let used1 ← used + i3
    let cells1 := deref_mut_back s3
    ok (cont (iter1, used1, out1, cells1))

/-- [glaze_lasting_levers::program::formulas]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.formulas_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
  (used : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (cells : alloc.vec.Vec moulin_core.field.Fp)
  (opened : Slice moulin_core.field.Fp) :
  Result (Std.Usize × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, used1, out1, cells1) => program.formulas_loop1.body i i1 i2 v
      v1 v2 width opened iter1 used1 out1 cells1)
    (iter, used, out, cells)

/-- [glaze_lasting_levers::program::formulas]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.formulas
  (layout1 : layout.Layout) (far : Std.U64) (record : program.Record)
  (k : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let tape ← program.Tape.new layout1 far
  let width ← program.Tape.atoms tape
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let i ← program.FORMED
  let i1 ← width + i
  let i2 ← i1 * width
  let cells ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i2
  let cells1 ←
    program.formulas_loop0 { start := 0#usize, «end» := width } width cells
  let squares ← program.Record.squares_of record layout1 k
  let opened ← program.Record.opened_of record layout1 k
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut cells1)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) squares { «end» := tape.sources }
  let v ← moulin_core.field.Fp.inverse_roots s1
  let s2 := alloc.vec.Vec.deref v
  let s3 ← program.Tape.start tape s width s2
  let i3 := alloc.vec.Vec.len tape.rounds
  let cells2 := deref_mut_back s3
  let (used, out1, cells3) ←
    program.formulas_loop1 { start := 0#usize, «end» := i3 } tape.chain
      tape.sources tape.masks tape.crosses tape.rounds tape.end width 0#usize
      out cells2 opened
  let s4 := alloc.vec.Vec.deref cells3
  let i4 := alloc.vec.Vec.len tape.rounds
  let out2 ← program.Tape.open tape s4 width i4 used out1
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out2
  let s5 := alloc.vec.Vec.deref v1
  alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s5

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Record}::last]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Record.last
  (self : program.Record) (layout1 : layout.Layout) (k : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let s ← program.Record.opened_of self layout1 k
  let i ← layout.Layout.impl.masks layout1
  Slice.index_usize s i

/-- [glaze_lasting_levers::program::square_places]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.square_places_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i8 ← block * i
    let i9 ←
      layout.Layout.sources
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        }
    let i10 ← x / i9
    let i11 ← i8 + i10
    let i12 ←
      layout.Layout.sources
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        }
    let i13 ← x % i12
    let i14 ←
      layout.Layout.source
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } i11 i13
    let out1 ← alloc.vec.Vec.push out i14
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::square_places]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.square_places_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize) (block : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.square_places_loop.body i i1 i2 i3 i4 b c v
      i5 v1 i6 v2 i7 block iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::square_places]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.square_places
  (layout1 : layout.Layout) (block : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← layout.Layout.sources layout1
  let i1 ← layout1.per_block * i
  let out := alloc.vec.Vec.with_capacity Std.Usize i1
  let i2 ← layout.Layout.sources layout1
  let i3 ← layout1.per_block * i2
  program.square_places_loop { start := 0#usize, «end» := i3 }
    layout1.per_block layout1.blocks layout1.groups layout1.chain layout1.index
    layout1.tree layout1.class layout1.asked layout1.masks layout1.slots
    layout1.samples layout1.crosses layout1.last block out

/-- [glaze_lasting_levers::program::squares]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.squares_loop.body
  (products : Slice moulin_core.field.Fp) (places : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places x
    let f ← Slice.index_usize products i
    let out1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out f
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::squares]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.squares_loop
  (iter : core.ops.range.Range Std.Usize)
  (products : Slice moulin_core.field.Fp) (places : alloc.vec.Vec Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.squares_loop.body products places iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::squares]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.squares
  (layout1 : layout.Layout) (block : Std.Usize)
  (products : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let places ← program.square_places layout1 block
  let i := alloc.vec.Vec.len places
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := alloc.vec.Vec.len places
  program.squares_loop { start := 0#usize, «end» := i1 } products places out

/-- [glaze_lasting_levers::program::spare_sums]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.spare_sums_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (products : Slice moulin_core.field.Fp) (x : Std.Usize) (group : Std.Usize)
  (lane : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i8 =>
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 x
    let f1 ←
      claims.weight
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } i8
    let i9 ←
      layout.Layout.spare
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } group lane i8
    let f2 ← Slice.index_usize products i9
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (v4, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v4 x
    let v5 := index_mut_back f4
    let out1 := deref_mut_back v5
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::spare_sums]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.spare_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (products : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (x : Std.Usize) (group : Std.Usize) (lane : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.spare_sums_loop0_loop0.body i i1 i2 i3 i4 b c
      v i5 v1 i6 v2 i7 products x group lane iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::spare_sums]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.spare_sums_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (slots : Slice moulin_core.field.Fp) (products : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let group ← x / claims.LANES
    let lane ← x % claims.LANES
    let i8 ←
      layout.Layout.spare_plain
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } group lane
    let f ← Slice.index_usize slots i8
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 x
    let i9 ←
      layout.Layout.squares
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        }
    let v4 := index_mut_back f1
    let out1 := deref_mut_back v4
    let out2 ←
      program.spare_sums_loop0_loop0 { start := 0#usize, «end» := i9 } i i1 i2
        i3 i4 b c v i5 v1 i6 v2 i7 products out1 x group lane
    ok (cont (iter1, out2))

/-- [glaze_lasting_levers::program::spare_sums]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.spare_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (slots : Slice moulin_core.field.Fp) (products : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.spare_sums_loop0.body i i1 i2 i3 i4 b c v i5
      v1 i6 v2 i7 slots products iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::spare_sums]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.spare_sums
  (layout1 : layout.Layout) (slots : Slice moulin_core.field.Fp)
  (products : Slice moulin_core.field.Fp) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← claims.LANES * layout1.groups
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
  let i1 := alloc.vec.Vec.len v1
  program.spare_sums_loop0 { start := 0#usize, «end» := i1 } layout1.per_block
    layout1.blocks layout1.groups layout1.chain layout1.index layout1.tree
    layout1.class layout1.asked layout1.masks layout1.slots layout1.samples
    layout1.crosses layout1.last slots products out

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Program.start_loop0.body
  (inverses : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (sound : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sound)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) inverses i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, sound && b))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Program.start_loop0
  (iter : core.ops.range.Range Std.Usize)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) (sound : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, sound1) => program.Program.start_loop0.body inverses iter1
      sound1)
    (iter, sound)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop body 2:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Program.start_loop1_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (slots : Slice moulin_core.field.Fp) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (own : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some i8 =>
    let i9 ←
      layout.Layout.source
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } k i8
    let f ← Slice.index_usize slots i9
    let s ← Slice.update own i8 f
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop 2:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Program.start_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (slots : Slice moulin_core.field.Fp) (own : Slice moulin_core.field.Fp)
  (k : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, own1) => program.Program.start_loop1_loop0.body i i1 i2 i3 i4
      b c v i5 v1 i6 v2 i7 slots k iter1 own1)
    (iter, own)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop body 3:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Program.start_loop1_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (products : Slice moulin_core.field.Fp) (i8 : Std.Usize) (i9 : Std.Usize)
  (i10 : Std.Usize) (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v5 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (own : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some m =>
    let i11 ←
      layout.Layout.mask
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } k m
    let f ← Slice.index_usize products i11
    let i12 ←
      program.Tape.one
        {
          chain := i8,
          sources := i9,
          masks := i10,
          crosses := v3,
          rounds := v4,
          «end» := v5
        }
    let i13 ← i12 + 1#usize
    let i14 ← i13 + m
    let s ← Slice.update own i14 f
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop 3:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Program.start_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (products : Slice moulin_core.field.Fp) (i8 : Std.Usize) (i9 : Std.Usize)
  (i10 : Std.Usize) (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v5 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (own : Slice moulin_core.field.Fp) (k : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, own1) => program.Program.start_loop1_loop1.body i i1 i2 i3 i4
      b c v i5 v1 i6 v2 i7 products i8 i9 i10 v3 v4 v5 k iter1 own1)
    (iter, own)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop body 4:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Program.start_loop1_loop2.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (products : Slice moulin_core.field.Fp) (i8 : Std.Usize) (i9 : Std.Usize)
  (i10 : Std.Usize) (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v5 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (own : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some x =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 3#usize)) v3 x
    let i11 ← Array.index_usize a 0#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 3#usize)) v3 x
    let i12 ← Array.index_usize a1 1#usize
    let i13 ←
      layout.Layout.cross
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          «class» := c,
          asked := v,
          masks := i5,
          slots := v1,
          samples := i6,
          crosses := v2,
          last := i7
        } k i11 i12
    let f ← Slice.index_usize products i13
    let i14 ←
      program.Tape.crossed
        {
          chain := i8,
          sources := i9,
          masks := i10,
          crosses := v3,
          rounds := v4,
          «end» := v5
        }
    let i15 ← i14 + x
    let s ← Slice.update own i15 f
    ok (cont (iter1, s))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop 4:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Program.start_loop1_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (c : class.Class) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (products : Slice moulin_core.field.Fp) (i8 : Std.Usize) (i9 : Std.Usize)
  (i10 : Std.Usize) (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v5 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (own : Slice moulin_core.field.Fp) (k : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, own1) => program.Program.start_loop1_loop2.body i i1 i2 i3 i4
      b c v i5 v1 i6 v2 i7 products i8 i9 i10 v3 v4 v5 k iter1 own1)
    (iter, own)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop body 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Program.start_loop1.body
  (layout1 : layout.Layout) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool) (c : class.Class)
  (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (i6 : Std.Usize) (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize)
  (block : Std.Usize) (slots : Slice moulin_core.field.Fp)
  (products : Slice moulin_core.field.Fp) (least : Bool) (i8 : Std.Usize)
  (i9 : Std.Usize) (i10 : Std.Usize)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v5 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (inverses : alloc.vec.Vec moulin_core.field.Fp) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cells : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cells)
  | some within =>
    let (v6, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) cells
    let i11 ← within * size
    let i12 ← within + 1#usize
    let i13 ← i12 * size
    let (own, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v6 { start := i11, «end» := i13 }
    let i14 ← block * layout1.per_block
    let k ← i14 + within
    let i15 ←
      program.Tape.one
        {
          chain := i8,
          sources := i9,
          masks := i10,
          crosses := v3,
          rounds := v4,
          «end» := v5
        }
    let own1 ←
      program.Program.start_loop1_loop0 { start := 0#usize, «end» := i15 } i i1
        i2 i3 i4 b c v i5 v1 i6 v2 i7 slots own k
    let f ←
      if least
      then ok moulin_core.field.Fp.ONE
      else ok moulin_core.field.Fp.ZERO
    let i16 ←
      program.Tape.one
        {
          chain := i8,
          sources := i9,
          masks := i10,
          crosses := v3,
          rounds := v4,
          «end» := v5
        }
    let s ← Slice.update own1 i16 f
    let own2 ←
      program.Program.start_loop1_loop1 { start := 0#usize, «end» := i10 } i i1
        i2 i3 i4 b c v i5 v1 i6 v2 i7 products i8 i9 i10 v3 v4 v5 s k
    let i17 := alloc.vec.Vec.len v3
    let own3 ←
      program.Program.start_loop1_loop2 { start := 0#usize, «end» := i17 } i i1
        i2 i3 i4 b c v i5 v1 i6 v2 i7 products i8 i9 i10 v3 v4 v5 own2 k
    let i18 ← within * i9
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) inverses { start := i18 }
    let own4 ←
      program.Tape.start
        {
          chain := i8,
          sources := i9,
          masks := i10,
          crosses := v3,
          rounds := v4,
          «end» := v5
        } own3 1#usize s1
    let v7 := index_mut_back own4
    let cells1 := deref_mut_back v7
    ok (cont (iter1, cells1))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]: loop 1:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Program.start_loop1
  (layout1 : layout.Layout) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (c : class.Class) (v : alloc.vec.Vec Std.Usize)
  (i5 : Std.Usize) (v1 : alloc.vec.Vec Std.Usize) (i6 : Std.Usize)
  (v2 : alloc.vec.Vec Std.Usize) (i7 : Std.Usize) (block : Std.Usize)
  (slots : Slice moulin_core.field.Fp) (products : Slice moulin_core.field.Fp)
  (least : Bool) (i8 : Std.Usize) (i9 : Std.Usize) (i10 : Std.Usize)
  (v3 : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v4 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v5 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (inverses : alloc.vec.Vec moulin_core.field.Fp) (size : Std.Usize)
  (cells : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, cells1) => program.Program.start_loop1.body layout1 i i1 i2 i3
      i4 b c v i5 v1 i6 v2 i7 block slots products least i8 i9 i10 v3 v4 v5
      inverses size iter1 cells1)
    (iter, cells)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::start]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Program.start
  (layout1 : layout.Layout) (far : Std.U64) (block : Std.Usize)
  (slots : Slice moulin_core.field.Fp) (products : Slice moulin_core.field.Fp)
  (least : Bool) (opened : alloc.vec.Vec moulin_core.field.Fp) :
  Result (core.result.Result program.Program glaze_lasting.error.Abort)
  := do
  let tape ← program.Tape.new layout1 far
  let i := alloc.vec.Vec.len opened
  let i1 ← layout1.per_block * tape.sources
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Form (i = i1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref opened
    let inverses ← moulin_core.field.Fp.inverse_roots s
    let i2 := alloc.vec.Vec.len inverses
    let sound ←
      program.Program.start_loop0 { start := 0#usize, «end» := i2 } inverses
        true
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Square sound
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i3 ← program.Tape.atoms tape
      let i4 ← program.FORMED
      let size ← i3 + i4
      let i5 ← layout1.per_block * size
      let v ←
        alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
          moulin_core.field.Fp.ZERO i5
      let cells ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
      let cells1 ←
        program.Program.start_loop1 layout1
          { start := 0#usize, «end» := layout1.per_block } layout1.per_block
          layout1.blocks layout1.groups layout1.chain layout1.index
          layout1.tree layout1.class layout1.asked layout1.masks layout1.slots
          layout1.samples layout1.crosses layout1.last block slots products
          least tape.chain tape.sources tape.masks tape.crosses tape.rounds
          tape.end inverses size cells
      let i6 ← tape.masks + 1#usize
      let i7 ← layout1.per_block * i6
      let v1 ←
        alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
          moulin_core.field.Fp.ZERO i7
      ok (core.result.Result.Ok
        {
          tape,
          coins := layout1.per_block,
          cells := cells1,
          round := 0#usize,
          used := 0#usize,
          record := { squares := opened, opened := v1 }
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        program.Program (core.convert.FromSame glaze_lasting.error.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      program.Program (core.convert.FromSame glaze_lasting.error.Abort)
      residual

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::next]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Program.next_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i3 : Std.Usize) (i4 : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i5 ← k * size
    let i6 ← k + 1#usize
    let i7 ← i6 * size
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v3 { start := i5, «end» := i7 }
    let out1 ←
      program.Tape.open
        {
          chain := i,
          sources := i1,
          masks := i2,
          crosses := v,
          rounds := v1,
          «end» := v2
        } s1 1#usize i3 i4 out
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::next]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Program.next_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i3 : Std.Usize) (i4 : Std.Usize) (size : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.Program.next_loop.body i i1 i2 v v1 v2 s i3
      i4 size iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::next]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Program.next
  (self : program.Program) :
  Result (Option (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let i := alloc.vec.Vec.len self.tape.rounds
  if self.round > i
  then ok none
  else
    let i1 ← program.Tape.atoms self.tape
    let i2 ← program.FORMED
    let size ← i1 + i2
    let i3 ← self.coins * self.tape.masks
    let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i3
    let out ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let out1 ←
      program.Program.next_loop { start := 0#usize, «end» := self.coins }
        self.tape.chain self.tape.sources self.tape.masks self.tape.crosses
        self.tape.rounds self.tape.end self.cells self.round self.used size out
    ok (some out1)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::take]: loop body 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.program.Program.take_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (r : Std.Usize)
  (i3 : Std.Usize) (sums : Slice moulin_core.field.Fp) (size : Std.Usize)
  (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r1 : program.Record) (last : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    program.Record × Bool) ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × program.Record))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, r1))
  | some k =>
    let i4 ← k * each
    let i5 ← k + 1#usize
    let i6 ← i5 * each
    let own ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) sums { start := i4, «end» := i6 }
    let i7 ← i2 + 1#usize
    let i8 ← k * i7
    let «at» ← i8 + i3
    let i9 ← «at» + each
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) r1.opened { start := «at», «end» := i9 }
    let s2 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.Fp.Insts.CoreMarkerCopy s1 own
    if last
    then
      let v3 := index_mut_back s2
      ok (cont (iter1, s, { r1 with opened := v3 }, true))
    else
      let (v3, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
      let i10 ← k * size
      let i11 ← k + 1#usize
      let i12 ← i11 * size
      let (s3, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) v3 { start := i10, «end» := i12 }
      let s4 ←
        program.Tape.take
          {
            chain := i,
            sources := i1,
            masks := i2,
            crosses := v,
            rounds := v1,
            «end» := v2
          } s3 1#usize r i3 own
      let v4 := index_mut_back1 s4
      let s5 := deref_mut_back v4
      let v5 := index_mut_back s2
      ok (cont (iter1, s5, { r1 with opened := v5 }, false))

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::take]: loop 0:
    Source: 'glaze/lasting-levers/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.program.Program.take_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (Array Std.Usize 3#usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v2 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : Std.Usize) (i3 : Std.Usize) (r1 : program.Record)
  (sums : Slice moulin_core.field.Fp) (size : Std.Usize) (last : Bool)
  (each : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    program.Record)
  := do
  loop
    (fun (iter1, s1, r2, last1) => program.Program.take_loop.body i i1 i2 v v1
      v2 r i3 sums size each iter1 s1 r2 last1)
    (iter, s, r1, last)

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::take]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Program.take
  (self : program.Program) (sums : Slice moulin_core.field.Fp) :
  Result program.Program
  := do
  let i ← program.Tape.atoms self.tape
  let i1 ← program.FORMED
  let size ← i + i1
  let i2 := alloc.vec.Vec.len self.tape.rounds
  let (last, each) ←
    if self.round = i2
    then ok (true, 1#usize)
    else
      do
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec program.Times)) self.tape.rounds self.round
      let each1 := alloc.vec.Vec.len v
      ok (false, each1)
  let (s, r) ←
    program.Program.take_loop { start := 0#usize, «end» := self.coins }
      self.tape.chain self.tape.sources self.tape.masks self.tape.crosses
      self.tape.rounds self.tape.end self.cells self.round self.used
      self.record sums size last each
  let i3 ← self.round + 1#usize
  let i4 ← self.used + each
  ok { self with cells := s, round := i3, used := i4, record := r }

/-- [glaze_lasting_levers::program::{glaze_lasting_levers::program::Program}::record]:
    Source: 'glaze/lasting-levers/src/program.rs' -/
def _root_.glaze_lasting_levers.program.Program.impl.record
  (self : program.Program) : Result program.Record := do
  ok self.record

end glaze_lasting_levers
