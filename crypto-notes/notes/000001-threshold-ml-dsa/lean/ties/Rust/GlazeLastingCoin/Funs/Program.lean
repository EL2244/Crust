-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingCoin.Types
import Rust.GlazeLastingCoin.Funs.Layout
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::plain]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.plain (self : program.Tape) : Result Std.Usize := do
  self.sources + self.masks

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::one]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.one (self : program.Tape) : Result Std.Usize := do
  let i ← program.Tape.plain self
  i + 1#usize

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::atoms]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.atoms (self : program.Tape) : Result Std.Usize := do
  let i ← program.Tape.one self
  let i1 ← i + 1#usize
  i1 + self.masks

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::put]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.put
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

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::add]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Tape.add_loop.body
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

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::add]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Tape.add_loop
  (iter : core.ops.range.Range Std.Usize) (cells : Slice moulin_core.field.Fp)
  (cell : Std.Usize) (c : moulin_core.field.Fp)
  (out : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => program.Tape.add_loop.body cells cell c iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::add]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.add
  (cells : Slice moulin_core.field.Fp) (cell : Std.Usize)
  (c : moulin_core.field.Fp) (out : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len out
  program.Tape.add_loop { start := 0#usize, «end» := i } cells cell c out

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::add_sum]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Tape.add_sum_loop.body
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

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::add_sum]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Tape.add_sum_loop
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

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::add_sum]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.add_sum
  (self : program.Tape) (cells : Slice moulin_core.field.Fp)
  (sum : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (c : moulin_core.field.Fp) (out : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := alloc.vec.Vec.len sum
  program.Tape.add_sum_loop { start := 0#usize, «end» := i } self cells sum c
    out

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::take]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Tape.take_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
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
    let v2 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO width
    let value ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let t ← Slice.index_usize opened j
    let i3 ←
      program.Tape.one
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
    let f ← moulin_mpc.program.HALF
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f t
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 t
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
    let s1 ← program.Tape.add cells i3 f2 s
    let i4 ← i1 + used
    let i5 ← i4 + j
    let v4 := deref_mut_back1 s1
    let value1 := deref_mut_back v4
    let (v5, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value1
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
    let s3 ← program.Tape.add cells i5 t s2
    let i6 ←
      program.Tape.one
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
    let i7 ← i6 + 1#usize
    let i8 ← i7 + used
    let i9 ← i8 + j
    let v6 := deref_mut_back3 s3
    let value2 := deref_mut_back2 v6
    let (v7, deref_mut_back4) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value2
    let (s4, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut v7)
    let f3 ← moulin_mpc.program.HALF
    let s5 ← program.Tape.add cells i9 f3 s4
    let v8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Times)) v r
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Times)
        v8 j
    let f4 ← moulin_mpc.program.HALF
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f4
    let v9 := deref_mut_back5 s5
    let value3 := deref_mut_back4 v9
    let (v10, deref_mut_back6) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value3
    let (s6, deref_mut_back7) ← lift (alloc.vec.Vec.deref_mut v10)
    let s7 ←
      program.Tape.add_sum
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
        cells t1.squares f5 s6
    let v11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Times)) v r
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Times)
        v11 j
    let v12 := deref_mut_back7 s7
    let value4 := deref_mut_back6 v12
    let v13 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value4
    let s8 := alloc.vec.Vec.deref v13
    let cells1 ←
      program.Tape.put
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
        cells t2.target s8
    ok (cont (iter1, cells1))

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::take]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Tape.take_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (cells : Slice moulin_core.field.Fp) (width : Std.Usize) (r : Std.Usize)
  (used : Std.Usize) (opened : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, cells1) => program.Tape.take_loop.body i i1 i2 v v1 width r
      used opened iter1 cells1)
    (iter, cells)

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::take]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.take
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
    self.sources self.masks self.rounds self.end cells width r used opened

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::open]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Tape.open_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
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
    let v1 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO width
    let value ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    let i3 := alloc.vec.Vec.len v
    let sum1 ←
      if r < i3
      then
        do
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec program.Times)) v r
        let t ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Times) v2 j
        ok t.sum
      else ok sum
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let s1 ←
      program.Tape.add_sum
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := sum }
        cells sum1 moulin_core.field.Fp.ONE s
    let i4 ← i1 + used
    let i5 ← i4 + j
    let f ←
      moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg moulin_core.field.Fp.ONE
    let v3 := deref_mut_back1 s1
    let value1 := deref_mut_back v3
    let (v4, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value1
    let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
    let s3 ← program.Tape.add cells i5 f s2
    let v5 := deref_mut_back3 s3
    let value2 := deref_mut_back2 v5
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value2
    let s4 := alloc.vec.Vec.deref v6
    let out1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out s4
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::open]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Tape.open_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (sum : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (cells : Slice moulin_core.field.Fp) (width : Std.Usize) (r : Std.Usize)
  (used : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.Tape.open_loop.body i i1 i2 v sum cells width
      r used iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::open]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.open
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
    self.sources self.masks self.rounds self.end cells width r used out

/-- [glaze_lasting::program::LOW]
    Source: 'glaze/lasting/src/program.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.program.LOW : Std.Usize := 23#usize

/-- [glaze_lasting::program::HIGH]
    Source: 'glaze/lasting/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.program.HIGH : Result Std.Usize := program.LOW + 8#usize

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::start]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Tape.start_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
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
    let v2 ←
      alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
        moulin_core.field.Fp.ZERO width
    let value ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v2
    let value1 ←
      if i3 < i1
      then
        do
        let f ← Slice.index_usize inverses i3
        let f1 ← moulin_mpc.program.HALF
        let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f
        let (v3, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value
        let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
        let s1 ← program.Tape.add cells i3 f2 s
        let i4 ←
          program.Tape.one
            { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1
            }
        let v4 := deref_mut_back1 s1
        let value2 := deref_mut_back v4
        let (v5, deref_mut_back2) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value2
        let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
        let f3 ← moulin_mpc.program.HALF
        let s3 ← program.Tape.add cells i4 f3 s2
        let v6 := deref_mut_back3 s3
        ok (deref_mut_back2 v6)
      else
        do
        let i4 ←
          program.Tape.one
            { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1
            }
        let (v3, deref_mut_back) ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value
        let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
        let s1 ← program.Tape.add cells i4 moulin_core.field.Fp.ONE s
        let v4 := deref_mut_back1 s1
        ok (deref_mut_back v4)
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
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) value1
    let s := alloc.vec.Vec.deref v3
    let cells1 ←
      program.Tape.put
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
        cells formed s
    ok (cont (iter1, cells1))

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::start]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Tape.start_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  (cells : Slice moulin_core.field.Fp) (width : Std.Usize)
  (inverses : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, cells1) => program.Tape.start_loop.body i i1 i2 v v1 width
      inverses iter1 cells1)
    (iter, cells)

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::start]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.start
  (self : program.Tape) (cells : Slice moulin_core.field.Fp)
  (width : Std.Usize) (inverses : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← self.sources + 2#usize
  program.Tape.start_loop { start := 0#usize, «end» := i } self.chain
    self.sources self.masks self.rounds self.end cells width inverses

/-- [glaze_lasting::program::and]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.and
  (x : Std.Usize) (y : Std.Usize) (target : Std.Usize) :
  Result program.Times
  := do
  let y1 ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [
         (x, moulin_core.field.Fp.ONE), (y, moulin_core.field.Fp.ONE)
         ] : Array (Std.Usize × moulin_core.field.Fp) 2#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let y2 ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [
         (x, moulin_core.field.Fp.ONE), (y, moulin_core.field.Fp.ONE)
         ] : Array (Std.Usize × moulin_core.field.Fp) 2#usize))
  let ret1 := alloc.slice.Slice.into_vec y2
  ok { sum := ret, squares := ret1, target }

/-- [glaze_lasting::program::pair]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.pair
  (first : Std.Usize) (set : Std.Usize) : Result program.Times := do
  let i ← set - 1#usize
  let i1 ← lift (set &&& i)
  let i2 ← first + i1
  let i3 ← core.num.Usize.trailing_zeros set
  let i4 ← 1#usize <<< i3
  let i5 ← first + i4
  let i6 ← first + set
  program.and i2 i5 i6

/-- [glaze_lasting::program::with]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.with_loop.body
  (first : Std.Usize) (factors : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × moulin_core.field.Fp))) (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← first + i
    let f ← Slice.index_usize factors i
    let out1 ← alloc.vec.Vec.push out (i1, f)
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::with]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.with_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize)
  (factors : Slice moulin_core.field.Fp)
  (out : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.with_loop.body first factors iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::with]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.with
  (x : Std.Usize) (first : Std.Usize) (factors : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  let y ←
    lift (Std.Array.to_slice
      (Array.make 1#usize [ (x, moulin_core.field.Fp.ONE) ] : Array (Std.Usize
      × moulin_core.field.Fp) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := Slice.len factors
  program.with_loop { start := 0#usize, «end» := i } first factors ret

/-- [glaze_lasting::program::on_products]: loop body 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.on_products_loop0_loop0.body
  (bit : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some s =>
    let i ← lift (s &&& bit)
    if i != 0#usize
    then
      let f ← Slice.index_usize values s
      let i1 ← lift (s ^^^ bit)
      let f1 ← Slice.index_usize values i1
      let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
      let s1 ← Slice.update values s f2
      ok (cont (iter1, s1))
    else ok (cont (iter1, values))

/-- [glaze_lasting::program::on_products]: loop 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.on_products_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice moulin_core.field.Fp)
  (bit : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => program.on_products_loop0_loop0.body bit iter1
      values1)
    (iter, values)

/-- [glaze_lasting::program::on_products]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.on_products_loop0.body
  (values : Slice moulin_core.field.Fp) (bit : Std.Usize) :
  Result (ControlFlow ((Slice moulin_core.field.Fp) × Std.Usize) (Slice
    moulin_core.field.Fp))
  := do
  let i := Slice.len values
  if bit < i
  then
    let i1 := Slice.len values
    let values1 ←
      program.on_products_loop0_loop0 { start := 0#usize, «end» := i1 } values
        bit
    let bit1 ← bit * 2#usize
    ok (cont (values1, bit1))
  else ok (done values)

/-- [glaze_lasting::program::on_products]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.on_products_loop0
  (values : Slice moulin_core.field.Fp) (bit : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (values1, bit1) => program.on_products_loop0.body values1 bit1)
    (values, bit)

/-- [glaze_lasting::program::on_products]:
    Source: 'glaze/lasting/src/program.rs' -/
@[reducible]
def _root_.glaze_lasting.program.on_products
  (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  program.on_products_loop0 values 1#usize

/-- [glaze_lasting::program::forms]: loop body 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.forms_loop0_loop0.body
  (table : Slice Std.U64) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (c : Array moulin_core.field.Fp 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    moulin_core.field.Fp 8#usize)) (Array moulin_core.field.Fp 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some l =>
    let i ← 8#usize * h
    let i1 ← l + i
    let i2 ← Slice.index_usize table i1
    let i3 ← lift (UScalar.hcast .I64 i2)
    let f ← moulin_core.field.Fp.from_i64 i3
    let a ← Array.update c l f
    ok (cont (iter1, a))

/-- [glaze_lasting::program::forms]: loop 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.forms_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U64)
  (h : Std.Usize) (c : Array moulin_core.field.Fp 8#usize) :
  Result (Array moulin_core.field.Fp 8#usize)
  := do
  loop
    (fun (iter1, c1) => program.forms_loop0_loop0.body table h iter1 c1)
    (iter, c)

/-- [glaze_lasting::program::forms]: loop body 2:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.forms_loop0_loop1.body
  (c : Array moulin_core.field.Fp 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize))) (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) out set
    let (v, index_mut_back1) ← Array.index_mut_usize a 0#usize
    let f ← Array.index_usize c set
    let v1 ← alloc.vec.Vec.push v f
    let a1 := index_mut_back1 v1
    let out1 := index_mut_back a1
    let (a2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) out1 set
    let (v2, index_mut_back3) ← Array.index_mut_usize a2 1#usize
    let f1 ← Array.index_usize c set
    let f2 ← Array.index_usize c set
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let v3 ← alloc.vec.Vec.push v2 f3
    let a3 := index_mut_back3 v3
    let v4 := index_mut_back2 a3
    ok (cont (iter1, v4))

/-- [glaze_lasting::program::forms]: loop 2:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.forms_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  (c : Array moulin_core.field.Fp 8#usize) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  loop
    (fun (iter1, out1) => program.forms_loop0_loop1.body c iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::forms]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.forms_loop0.body
  (table : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize))) (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some h =>
    let c := Array.repeat 8#usize moulin_core.field.Fp.ZERO
    let c1 ←
      program.forms_loop0_loop0 { start := 0#usize, «end» := 8#usize } table h
        c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut c1)
    let s1 ← program.on_products s
    let c2 := to_slice_mut_back s1
    let out1 ←
      program.forms_loop0_loop1 { start := 0#usize, «end» := 8#usize } out c2
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::forms]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.forms_loop0
  (iter : core.ops.range.Range Std.Usize) (table : Slice Std.U64)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  loop
    (fun (iter1, out1) => program.forms_loop0.body table iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::forms]: loop body 3:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.forms_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize))) (alloc.vec.Vec (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) out set
    let (v, index_mut_back1) ← Array.index_mut_usize a 0#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← program.on_products s
    let v1 := deref_mut_back s1
    let a1 := index_mut_back1 v1
    let out1 := index_mut_back a1
    let (a2, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) out1 set
    let (v2, index_mut_back3) ← Array.index_mut_usize a2 1#usize
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
    let s3 ← program.on_products s2
    let v3 := deref_mut_back1 s3
    let a3 := index_mut_back3 v3
    let v4 := index_mut_back2 a3
    ok (cont (iter1, v4))

/-- [glaze_lasting::program::forms]: loop 3:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.forms_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  loop
    (fun (iter1, out1) => program.forms_loop1.body iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::forms]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.forms
  (table : Slice Std.U64) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize
      (core.clone.CloneallocvecVec moulin_core.field.Fp.Insts.CoreCloneClone))
      (Array.make 2#usize [
        alloc.vec.Vec.new moulin_core.field.Fp, alloc.vec.Vec.new
        moulin_core.field.Fp
        ]) 8#usize
  let i := Slice.len table
  let i1 ← i / 8#usize
  let out1 ← program.forms_loop0 { start := 0#usize, «end» := i1 } table out
  program.forms_loop1 { start := 0#usize, «end» := 8#usize } out1

/-- [glaze_lasting::program::COMB_64]
    Source: 'glaze/lasting/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.program.COMB_64 : Array Std.U64 64#usize :=
  Array.make 64#usize [
    3927599708#u64, 5595215979#u64, 12514039749#u64, 16092576927#u64,
    21287963256#u64, 26442310687#u64, 30651793590#u64, 36192126143#u64,
    40822341555#u64, 45770255273#u64, 51165414621#u64, 55795028112#u64,
    61254744501#u64, 66345627256#u64, 71396116803#u64, 76988152972#u64,
    81948559695#u64, 87545822628#u64, 92902238229#u64, 98225135647#u64,
    104002659922#u64, 109240124282#u64, 115135851100#u64, 120618759588#u64,
    126386346587#u64, 132254029521#u64, 137876483739#u64, 144058564421#u64,
    149668864465#u64, 156025111199#u64, 161763337717#u64, 168193232056#u64,
    174135333480#u64, 180606126440#u64, 186768261392#u64, 193293010640#u64,
    199662070964#u64, 206270417459#u64, 212828097776#u64, 219548891480#u64,
    226282457750#u64, 233138147200#u64, 240042357285#u64, 247049431230#u64,
    254124962263#u64, 261296086854#u64, 268547495021#u64, 275893429296#u64,
    283327671593#u64, 290858528207#u64, 298484119827#u64, 306210092729#u64,
    314036704317#u64, 321968475312#u64, 330006782045#u64, 338155764558#u64,
    346417425720#u64, 354795942030#u64, 363293637968#u64, 371915102266#u64,
    380662532120#u64, 389541882352#u64, 398552782642#u64, 407713757321#u64
    ]

/-- [glaze_lasting::program::forms_of]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.forms_of
  (index : Std.Usize) :
  Result (alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  if index = 6#usize
  then let s ← lift (Array.to_slice program.COMB_64)
       program.forms s
  else let s ← lift (Array.to_slice glaze.tables.COMB)
       program.forms s

/-- [glaze_lasting::program::TERMS]
    Source: 'glaze/lasting/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.program.TERMS : Result Std.Usize := do let i ← program.HIGH
                                                                i + 16#usize

/-- [glaze_lasting::program::PAIRS]
    Source: 'glaze/lasting/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.program.PAIRS : Array Std.Usize 6#usize :=
  Array.make 6#usize [ 3#usize, 5#usize, 6#usize, 9#usize, 10#usize, 12#usize ]

/-- [glaze_lasting::program::JOINS]
    Source: 'glaze/lasting/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.program.JOINS : Array (Array Std.Usize 3#usize) 5#usize :=
  Array.make 5#usize [
    Array.make 3#usize [ 7#usize, 4#usize, 3#usize ],
    Array.make 3#usize [ 11#usize, 8#usize, 3#usize ],
    Array.make 3#usize [ 13#usize, 8#usize, 5#usize ],
    Array.make 3#usize [ 14#usize, 8#usize, 6#usize ],
    Array.make 3#usize [ 15#usize, 5#usize, 10#usize ]
    ]

/-- [glaze_lasting::program::points]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.points_loop0.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← Array.index_usize program.PAIRS p
    let t ← program.pair program.LOW i
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::points]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.points_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop0.body iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::points]: loop body 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.points_loop1.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← Array.index_usize program.PAIRS p
    let i1 ← program.HIGH
    let t ← program.pair i1 i
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::points]: loop 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.points_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop1.body iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::points]: loop body 2:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.points_loop2.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Array.index_usize program.JOINS j
    let i ← Array.index_usize a 1#usize
    let i1 ← program.HIGH
    let i2 ← i1 + i
    let a1 ← Array.index_usize program.JOINS j
    let i3 ← Array.index_usize a1 2#usize
    let i4 ← program.HIGH
    let i5 ← i4 + i3
    let a2 ← Array.index_usize program.JOINS j
    let i6 ← Array.index_usize a2 0#usize
    let i7 ← program.HIGH
    let i8 ← i7 + i6
    let t ← program.and i2 i5 i8
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::points]: loop 2:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.points_loop2
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop2.body iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::points]: loop body 3:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.points_loop3.body
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← program.LOW + set
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v ← Array.index_usize a 0#usize
    let s := alloc.vec.Vec.deref v
    let i1 ← program.HIGH
    let sum ← program.with i i1 s
    let i2 ← program.LOW + set
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v1 ← Array.index_usize a1 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let i3 ← program.HIGH
    let squares ← program.with i2 i3 s1
    let i4 ← program.TERMS
    let i5 ← i4 + set
    let out1 ←
      alloc.vec.Vec.push out ({ sum, squares, target := i5 } : program.Times)
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::points]: loop 3:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.points_loop3
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times)
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop3.body c iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::points]: loop body 4:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.points_loop4.body
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← program.LOW + set
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v ← Array.index_usize a 0#usize
    let s := alloc.vec.Vec.deref v
    let i1 ← program.HIGH
    let sum ← program.with i i1 s
    let i2 ← program.LOW + set
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v1 ← Array.index_usize a1 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let i3 ← program.HIGH
    let squares ← program.with i2 i3 s1
    let i4 ← program.TERMS
    let i5 ← i4 + set
    let out1 ←
      alloc.vec.Vec.push out ({ sum, squares, target := i5 } : program.Times)
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::points]: loop 4:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.points_loop4
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times)
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop4.body c iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::points]: loop body 5:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.points_loop5.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Array.index_usize program.JOINS j
    let i ← Array.index_usize a 1#usize
    let i1 ← program.HIGH
    let i2 ← i1 + i
    let a1 ← Array.index_usize program.JOINS j
    let i3 ← Array.index_usize a1 2#usize
    let i4 ← program.HIGH
    let i5 ← i4 + i3
    let a2 ← Array.index_usize program.JOINS j
    let i6 ← Array.index_usize a2 0#usize
    let i7 ← program.HIGH
    let i8 ← i7 + i6
    let t ← program.and i2 i5 i8
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::points]: loop 5:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.points_loop5
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop5.body iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::points]: loop body 6:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.points_loop6.body
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← program.LOW + set
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v ← Array.index_usize a 0#usize
    let s := alloc.vec.Vec.deref v
    let i1 ← program.HIGH
    let sum ← program.with i i1 s
    let i2 ← program.LOW + set
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v1 ← Array.index_usize a1 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let i3 ← program.HIGH
    let squares ← program.with i2 i3 s1
    let i4 ← program.TERMS
    let i5 ← i4 + set
    let out1 ←
      alloc.vec.Vec.push out ({ sum, squares, target := i5 } : program.Times)
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::points]: loop 6:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.points_loop6
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times)
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop6.body c iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::points]: loop body 7:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.points_loop7.body
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Times)) (alloc.vec.Vec program.Times))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some set =>
    let i ← program.LOW + set
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v ← Array.index_usize a 0#usize
    let s := alloc.vec.Vec.deref v
    let i1 ← program.HIGH
    let sum ← program.with i i1 s
    let i2 ← program.LOW + set
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) c set
    let v1 ← Array.index_usize a1 1#usize
    let s1 := alloc.vec.Vec.deref v1
    let i3 ← program.HIGH
    let squares ← program.with i2 i3 s1
    let i4 ← program.TERMS
    let i5 ← i4 + set
    let out1 ←
      alloc.vec.Vec.push out ({ sum, squares, target := i5 } : program.Times)
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::points]: loop 7:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.points_loop7
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Times)
  (c : alloc.vec.Vec (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)) :
  Result (alloc.vec.Vec program.Times)
  := do
  loop
    (fun (iter1, out1) => program.points_loop7.body c iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::points]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.points
  (index : Std.Usize) (round : Std.Usize) (out : alloc.vec.Vec program.Times) :
  Result (alloc.vec.Vec program.Times)
  := do
  let wide ← index - 6#usize
  if round = 1#usize
  then
    let out1 ← program.points_loop0 { start := 0#usize, «end» := 3#usize } out
    let i ← 3#usize * wide
    let i1 ← 3#usize + i
    let out2 ← program.points_loop1 { start := 0#usize, «end» := i1 } out1
    if round = 2#usize
    then
      let i2 ← program.LOW + 3#usize
      let i3 ← program.LOW + 4#usize
      let i4 ← program.LOW + 7#usize
      let t ← program.and i2 i3 i4
      let out3 ← alloc.vec.Vec.push out2 t
      let i5 ← 4#usize * wide
      let i6 ← 1#usize + i5
      let out4 ← program.points_loop2 { start := 0#usize, «end» := i6 } out3
      if round = 3#usize
      then
        let c ← program.forms_of index
        program.points_loop3 { start := 1#usize, «end» := 8#usize } out4 c
      else ok out4
    else
      if round = 3#usize
      then
        let c ← program.forms_of index
        program.points_loop4 { start := 1#usize, «end» := 8#usize } out2 c
      else ok out2
  else
    if round = 2#usize
    then
      let i ← program.LOW + 3#usize
      let i1 ← program.LOW + 4#usize
      let i2 ← program.LOW + 7#usize
      let t ← program.and i i1 i2
      let out1 ← alloc.vec.Vec.push out t
      let i3 ← 4#usize * wide
      let i4 ← 1#usize + i3
      let out2 ← program.points_loop5 { start := 0#usize, «end» := i4 } out1
      if round = 3#usize
      then
        let c ← program.forms_of index
        program.points_loop6 { start := 1#usize, «end» := 8#usize } out2 c
      else ok out2
    else
      if round = 3#usize
      then
        let c ← program.forms_of index
        program.points_loop7 { start := 1#usize, «end» := 8#usize } out c
      else ok out

/-- [glaze_lasting::program::join_round]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.join_round
  (chain : Std.Usize) (tree : Bool) : Result Std.Usize := do
  let half ← core.num.Usize.div_ceil chain 2#usize
  if tree
  then
    let i ← half - 1#usize
    let i1 ← core.num.Usize.ilog2 i
    let i2 ← lift (UScalar.cast .Usize i1)
    i2 + 2#usize
  else ok half

/-- [glaze_lasting::program::upper]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.upper_loop.body
  (chain : Std.Usize) (far : Std.U64) (unit : moulin_core.field.Fp)
  (low : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)
  (before : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    moulin_core.field.Fp) 2#usize) × moulin_core.field.Fp) (Array
    (alloc.vec.Vec moulin_core.field.Fp) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.hcast .I64 far)
    let f ← moulin_core.field.Fp.from_i64 i1
    let i2 ← lift (UScalar.hcast .I64 low)
    let f1 ← moulin_core.field.Fp.from_i64 i2
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul unit f1
    let last ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f2
    let i3 ← low + i
    let value ←
      if i3 = chain
      then ok last
      else
        do
        let i4 ← lift (UScalar.hcast .I64 i)
        let f3 ← moulin_core.field.Fp.from_i64 i4
        moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul unit f3
    let (v, index_mut_back) ← Array.index_mut_usize out 0#usize
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub value before
    let v1 ← alloc.vec.Vec.push v f3
    let out1 := index_mut_back v1
    let (v2, index_mut_back1) ← Array.index_mut_usize out1 1#usize
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul value value
    let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul before before
    let f6 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f4 f5
    let v3 ← alloc.vec.Vec.push v2 f6
    let a := index_mut_back1 v3
    ok (cont (iter1, a, value))

/-- [glaze_lasting::program::upper]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.upper_loop
  (iter : core.ops.range.Range Std.Usize) (chain : Std.Usize) (far : Std.U64)
  (unit : moulin_core.field.Fp) (low : Std.Usize)
  (out : Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)
  (before : moulin_core.field.Fp) :
  Result (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)
  := do
  loop
    (fun (iter1, out1, before1) => program.upper_loop.body chain far unit low
      iter1 out1 before1)
    (iter, out, before)

/-- [glaze_lasting::program::upper]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.upper
  (chain : Std.Usize) (far : Std.U64) :
  Result (Array (alloc.vec.Vec moulin_core.field.Fp) 2#usize)
  := do
  let i ← glaze.params.UNITS_PER_LN2
  let i1 ← lift (UScalar.hcast .I64 i)
  let unit ← moulin_core.field.Fp.from_i64 i1
  let low ← core.num.Usize.div_ceil chain 2#usize
  let i2 ← chain - low
  let i3 ← i2 + 1#usize
  program.upper_loop { start := 1#usize, «end» := i3 } chain far unit low
    (Array.make 2#usize [
      alloc.vec.Vec.new moulin_core.field.Fp, alloc.vec.Vec.new
      moulin_core.field.Fp
      ]) moulin_core.field.Fp.ZERO

/-- [glaze_lasting::program::halves]: loop body 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.halves_loop0_loop0.body
  (round : Std.Usize) (d : Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (tree : Bool)
  (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    program.Times)) (Bool × (alloc.vec.Vec program.Times)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tree, out))
  | some i =>
    let (out1, iter2) ←
      if tree
      then
        do
        let i1 ← i >>> d
        let i2 ← lift (i1 &&& 1#usize)
        let v ←
          if i2 = 1#usize
          then
            do
            let i3 ← i >>> d
            let i4 ← i3 <<< d
            let i5 ← «from» + i4
            let i6 ← i5 - 1#usize
            let i7 ← «from» + i
            let i8 ← «from» + i
            let t ← program.and i6 i7 i8
            alloc.vec.Vec.push out t
          else ok out
        ok (v, iter1)
      else ok (out, iter1)
    if tree
    then ok (cont (iter2, true, out1))
    else
      if i = round
      then
        let i1 ← «from» + i
        let i2 ← i1 - 1#usize
        let i3 ← «from» + i
        let i4 ← «from» + i
        let t ← program.and i2 i3 i4
        let out2 ← alloc.vec.Vec.push out1 t
        ok (cont (iter2, false, out2))
      else ok (cont (iter2, false, out1))

/-- [glaze_lasting::program::halves]: loop 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.halves_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (tree : Bool) (round : Std.Usize)
  (out : alloc.vec.Vec program.Times) (d : Std.Usize) («from» : Std.Usize) :
  Result (Bool × (alloc.vec.Vec program.Times))
  := do
  loop
    (fun (iter1, tree1, out1) => program.halves_loop0_loop0.body round d «from»
      iter1 tree1 out1)
    (iter, tree, out)

/-- [glaze_lasting::program::halves]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.halves_loop0.body
  (chain : Std.Usize) (round : Std.Usize) (half : Std.Usize) (d : Std.Usize)
  (iter : core.ops.range.Range Std.I32) (tree : Bool)
  (out : alloc.vec.Vec program.Times) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Bool × (alloc.vec.Vec
    program.Times)) (Bool × (alloc.vec.Vec program.Times)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done (tree, out))
  | some h =>
    let («from», len) ←
      if h = 0#i32
      then ok (0#usize, half)
      else do
           let i ← chain - half
           ok (half, i)
    let (tree1, out1) ←
      program.halves_loop0_loop0 { start := 1#usize, «end» := len } tree round
        out d «from»
    ok (cont (iter1, tree1, out1))

/-- [glaze_lasting::program::halves]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.halves_loop0
  (iter : core.ops.range.Range Std.I32) (chain : Std.Usize) (tree : Bool)
  (round : Std.Usize) (out : alloc.vec.Vec program.Times) (half : Std.Usize)
  (d : Std.Usize) :
  Result (Bool × (alloc.vec.Vec program.Times))
  := do
  loop
    (fun (iter1, tree1, out1) => program.halves_loop0.body chain round half d
      iter1 tree1 out1)
    (iter, tree, out)

/-- [glaze_lasting::program::halves]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.halves
  (chain : Std.Usize) (tree : Bool) (far : Std.U64) (round : Std.Usize)
  (out : alloc.vec.Vec program.Times) :
  Result (alloc.vec.Vec program.Times)
  := do
  let half ← core.num.Usize.div_ceil chain 2#usize
  let d ← round - 1#usize
  let (tree1, out1) ←
    program.halves_loop0 { start := 0#i32, «end» := 2#i32 } chain tree round
      out half d
  let i ← program.join_round chain tree1
  if round = i
  then
    let c ← program.upper chain far
    let i1 ← half - 1#usize
    let v ← Array.index_usize c 0#usize
    let s := alloc.vec.Vec.deref v
    let v1 ← program.with i1 half s
    let i2 ← half - 1#usize
    let v2 ← Array.index_usize c 1#usize
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← program.with i2 half s1
    let i3 ← program.TERMS
    alloc.vec.Vec.push out1 ({ sum := v1, squares := v3, target := i3 } :
      program.Times)
  else ok out1

/-- [glaze_lasting::program::rounds]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.rounds_loop.body
  (chain : Std.Usize) (index : Std.Usize) (tree : Bool) (far : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec program.Times)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec program.Times))) (alloc.vec.Vec (alloc.vec.Vec
    program.Times)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some round =>
    let now ←
      program.halves chain tree far round (alloc.vec.Vec.new program.Times)
    let now1 ← program.points index round now
    let out1 ← alloc.vec.Vec.push out now1
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::rounds]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.rounds_loop
  (iter : core.ops.range.Range Std.Usize) (chain : Std.Usize)
  (index : Std.Usize) (tree : Bool) (far : Std.U64)
  (out : alloc.vec.Vec (alloc.vec.Vec program.Times)) :
  Result (alloc.vec.Vec (alloc.vec.Vec program.Times))
  := do
  loop
    (fun (iter1, out1) => program.rounds_loop.body chain index tree far iter1
      out1)
    (iter, out)

/-- [glaze_lasting::program::rounds]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.rounds
  (chain : Std.Usize) (index : Std.Usize) (tree : Bool) (far : Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec program.Times))
  := do
  let join ← program.join_round chain tree
  let i ← if join > 3#usize
          then join + 1#usize
          else ok 4#usize
  program.rounds_loop { start := 1#usize, «end» := i } chain index tree far
    (alloc.vec.Vec.new (alloc.vec.Vec program.Times))

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::new]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Tape.new_loop0.body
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

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::new]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Tape.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  («end» : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, end1) => program.Tape.new_loop0.body iter1 end1)
    (iter, «end»)

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::new]: loop body 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Tape.new_loop1.body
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

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::new]: loop 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Tape.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  («end» : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, end1) => program.Tape.new_loop1.body iter1 end1)
    (iter, «end»)

/-- [glaze_lasting::program::{glaze_lasting::program::Tape}::new]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Tape.new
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
  let i3 ← layout.Layout.sources layout1
  let i4 ← layout.Layout.impl.masks layout1
  ok
    { chain := layout1.chain, sources := i3, masks := i4, rounds, «end» := end2
    }

/-- [glaze_lasting::program::FORMED]
    Source: 'glaze/lasting/src/program.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.program.FORMED : Result Std.Usize := do let i ← program.TERMS
                                                                 i + 8#usize

/-- [glaze_lasting::program::formulas]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.formulas_loop0.body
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

/-- [glaze_lasting::program::formulas]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.formulas_loop0
  (iter : core.ops.range.Range Std.Usize) (width : Std.Usize)
  (cells : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, cells1) => program.formulas_loop0.body width iter1 cells1)
    (iter, cells)

/-- [glaze_lasting::program::formulas]: loop body 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.formulas_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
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
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 } s
        width r used out
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut cells)
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp)
        opened { start := used }
    let s3 ←
      program.Tape.take
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 } s1
        width r used s2
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Times)) v r
    let i3 := alloc.vec.Vec.len v2
    let used1 ← used + i3
    let cells1 := deref_mut_back s3
    ok (cont (iter1, used1, out1, cells1))

/-- [glaze_lasting::program::formulas]: loop 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.formulas_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
  (used : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (cells : alloc.vec.Vec moulin_core.field.Fp)
  (opened : Slice moulin_core.field.Fp) :
  Result (Std.Usize × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, used1, out1, cells1) => program.formulas_loop1.body i i1 i2 v
      v1 width opened iter1 used1 out1 cells1)
    (iter, used, out, cells)

/-- [glaze_lasting::program::formulas]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.formulas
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
  let i3 ← k * tape.sources
  let squares ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) record.squares { start := i3 }
  let i4 ← tape.masks + 1#usize
  let i5 ← k * i4
  let opened ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) record.opened { start := i5 }
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut cells1)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) squares { «end» := tape.sources }
  let v ← moulin_core.field.Fp.inverse_roots s1
  let s2 := alloc.vec.Vec.deref v
  let s3 ← program.Tape.start tape s width s2
  let i6 := alloc.vec.Vec.len tape.rounds
  let cells2 := deref_mut_back s3
  let (used, out1, cells3) ←
    program.formulas_loop1 { start := 0#usize, «end» := i6 } tape.chain
      tape.sources tape.masks tape.rounds tape.end width 0#usize out cells2
      opened
  let s4 := alloc.vec.Vec.deref cells3
  let i7 := alloc.vec.Vec.len tape.rounds
  let out2 ← program.Tape.open tape s4 width i7 used out1
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out2
  let s5 := alloc.vec.Vec.deref v1
  alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s5

/-- [glaze_lasting::layout::CHAIN]
    Source: 'glaze/lasting/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.layout.CHAIN : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 4#usize, 23#usize ]

/-- [glaze_lasting::program::asked]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.asked_loop.body
  (all : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        program.Times)) all r
    let i := alloc.vec.Vec.len v
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::asked]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.asked_loop
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => program.asked_loop.body all iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::asked]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.asked
  (chain : Std.Usize) (index : Std.Usize) (tree : Bool) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let all ← program.rounds chain index tree 0#u64
  let i := alloc.vec.Vec.len all
  program.asked_loop { start := 0#usize, «end» := i } all (alloc.vec.Vec.new
    Std.Usize)

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::new]: loop body 0:
    Source: 'glaze/lasting/src/layout.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.layout.Layout.new_loop.body
  (asked : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (masks : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some r =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        asked r
    let masks1 ← masks + i
    ok (cont (iter1, masks1))

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::new]: loop 0:
    Source: 'glaze/lasting/src/layout.rs' -/
@[rust_loop]
def _root_.glaze_lasting.layout.Layout.new_loop
  (iter : core.ops.range.Range Std.Usize) (asked : alloc.vec.Vec Std.Usize)
  (masks : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, masks1) => layout.Layout.new_loop.body asked iter1 masks1)
    (iter, masks)

/-- [glaze_lasting::layout::{glaze_lasting::layout::Layout}::new]:
    Source: 'glaze/lasting/src/layout.rs' -/
def _root_.glaze_lasting.layout.Layout.new
  (per_block : Std.Usize) (blocks : Std.Usize) (groups : Std.Usize)
  (chain : Std.Usize) (comb : Std.Usize) (tree : Bool) :
  Result (Option layout.Layout)
  := do
  let counts : Bool ←
    if 1#usize <= per_block
    then
      if per_block <= params.MOST_SLOTS
      then
        if 1#usize <= blocks
        then ok (blocks <= params.MOST_SLOTS)
        else ok false
      else ok false
    else ok false
  let i ← Array.index_usize layout.CHAIN 0#usize
  let sized : Bool ←
    if i <= chain
    then
      do
      let i1 ← Array.index_usize layout.CHAIN 1#usize
      if chain <= i1
      then if comb = 128#usize
           then ok true
           else ok (comb = 64#usize)
      else ok false
    else ok false
  if counts
  then
    if sized
    then
      if groups < 1#usize
      then ok none
      else
        if groups > params.MOST_GROUPS
        then ok none
        else
          let i1 ← core.num.Usize.ilog2 comb
          let index ← lift (UScalar.cast .Usize i1)
          let asked ← program.asked chain index tree
          let i2 := alloc.vec.Vec.len asked
          let masks ←
            layout.Layout.new_loop { start := 0#usize, «end» := i2 } asked
              0#usize
          let i3 ←
            layout.Layout.used
              { per_block, blocks, groups, chain, index, tree, asked, masks }
          if i3 <= params.MOST_SLOTS
          then
            let i4 ←
              layout.Layout.sevens
                { per_block, blocks, groups, chain, index, tree, asked, masks }
            let i5 ←
              layout.Layout.sources
                { per_block, blocks, groups, chain, index, tree, asked, masks }
            if i4 <= i5
            then
              ok (some
                { per_block, blocks, groups, chain, index, tree, asked, masks })
            else ok none
          else ok none
    else ok none
  else ok none

/-- [glaze_lasting::program::{glaze_lasting::program::Record}::last]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Record.last
  (self : program.Record) (layout1 : layout.Layout) (k : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let i ← layout.Layout.impl.masks layout1
  let i1 ← i + 1#usize
  let i2 ← k * i1
  let i3 ← layout.Layout.impl.masks layout1
  let i4 ← i2 + i3
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
    moulin_core.field.Fp) self.opened i4

/-- [glaze_lasting::program::spare_sums]: loop body 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.spare_sums_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (squares : Slice moulin_core.field.Fp) (x : Std.Usize) (group : Std.Usize)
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
  | some i6 =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 x
    let f1 ←
      claims.weight
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          asked := v,
          masks := i5
        } i6
    let i7 ←
      layout.Layout.spare
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          asked := v,
          masks := i5
        } group lane i6
    let f2 ← Slice.index_usize squares i7
    let f3 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let f4 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f3
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 x
    let v3 := index_mut_back f4
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::spare_sums]: loop 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.spare_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (squares : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (x : Std.Usize) (group : Std.Usize) (lane : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.spare_sums_loop0_loop0.body i i1 i2 i3 i4 b v
      i5 squares x group lane iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::spare_sums]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.spare_sums_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (slots : Slice moulin_core.field.Fp) (squares : Slice moulin_core.field.Fp)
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
    let i6 ←
      layout.Layout.spare_plain
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          asked := v,
          masks := i5
        } group lane
    let f ← Slice.index_usize slots i6
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg f
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 x
    let i7 ←
      layout.Layout.squares
        {
          per_block := i,
          blocks := i1,
          groups := i2,
          chain := i3,
          index := i4,
          tree := b,
          asked := v,
          masks := i5
        }
    let v2 := index_mut_back f1
    let out1 := deref_mut_back v2
    let out2 ←
      program.spare_sums_loop0_loop0 { start := 0#usize, «end» := i7 } i i1 i2
        i3 i4 b v i5 squares out1 x group lane
    ok (cont (iter1, out2))

/-- [glaze_lasting::program::spare_sums]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.spare_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (b : Bool)
  (v : alloc.vec.Vec Std.Usize) (i5 : Std.Usize)
  (slots : Slice moulin_core.field.Fp) (squares : Slice moulin_core.field.Fp)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.spare_sums_loop0.body i i1 i2 i3 i4 b v i5
      slots squares iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::spare_sums]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.spare_sums
  (layout1 : layout.Layout) (slots : Slice moulin_core.field.Fp)
  (squares : Slice moulin_core.field.Fp) :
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
    layout1.asked layout1.masks slots squares out

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::start]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Program.start_loop0.body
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

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::start]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Program.start_loop0
  (iter : core.ops.range.Range Std.Usize)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) (sound : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, sound1) => program.Program.start_loop0.body inverses iter1
      sound1)
    (iter, sound)

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::start]: loop body 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Program.start_loop1.body
  (layout1 : layout.Layout) (slots : Slice moulin_core.field.Fp)
  (squares : Slice moulin_core.field.Fp) (least : Bool) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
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
  | some k =>
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) cells
    let i3 ← k * size
    let i4 ← k + 1#usize
    let i5 ← i4 * size
    let (own, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v2 { start := i3, «end» := i5 }
    let i6 ←
      program.Tape.one
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
    let (s, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice moulin_core.field.Fp) own
        { «end» := i6 }
    let i7 ← layout.Layout.source layout1 k 0#usize
    let i8 ← layout.Layout.plain layout1 k
    let i9 ← i8 + 1#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) slots { start := i7, «end» := i9 }
    let s2 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.Fp.Insts.CoreMarkerCopy s s1
    let (own1, f) ←
      if least
      then let own2 := index_mut_back1 s2
           ok (own2, moulin_core.field.Fp.ONE)
      else let own2 := index_mut_back1 s2
           ok (own2, moulin_core.field.Fp.ZERO)
    let i10 ←
      program.Tape.one
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
    let own2 ← Slice.update own1 i10 f
    let i11 ←
      program.Tape.one
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
    let i12 ← i11 + 1#usize
    let i13 ←
      program.Tape.atoms
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
    let (s3, index_mut_back2) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) own2
        { start := i12, «end» := i13 }
    let i14 ← layout.Layout.mask layout1 k 0#usize
    let i15 ← layout.Layout.plain layout1 k
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) squares { start := i14, «end» := i15 }
    let s5 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.Fp.Insts.CoreMarkerCopy s3 s4
    let own3 := index_mut_back2 s5
    let i16 ← k * i1
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        moulin_core.field.Fp) inverses { start := i16 }
    let own4 ←
      program.Tape.start
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
        own3 width s6
    let v3 := index_mut_back own4
    let cells1 := deref_mut_back v3
    ok (cont (iter1, cells1))

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::start]: loop 1:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Program.start_loop1
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (slots : Slice moulin_core.field.Fp) (squares : Slice moulin_core.field.Fp)
  (least : Bool) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (width : Std.Usize)
  (inverses : alloc.vec.Vec moulin_core.field.Fp) (size : Std.Usize)
  (cells : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, cells1) => program.Program.start_loop1.body layout1 slots
      squares least i i1 i2 v v1 width inverses size iter1 cells1)
    (iter, cells)

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::start]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Program.start
  (layout1 : layout.Layout) (far : Std.U64)
  (slots : Slice moulin_core.field.Fp) (squares : Slice moulin_core.field.Fp)
  (least : Bool) (opened : alloc.vec.Vec moulin_core.field.Fp) :
  Result (core.result.Result program.Program error.Abort)
  := do
  let tape ← program.Tape.new layout1 far
  let coins ← layout.Layout.coins layout1
  let b ← core.slice.Slice.is_empty slots
  let width ← lift (UScalar.cast_fromBool .Usize (¬ b))
  let i := alloc.vec.Vec.len opened
  let i1 ← coins * tape.sources
  let r ← error.check error.Abort.Form (i = i1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s := alloc.vec.Vec.deref opened
    let inverses ← moulin_core.field.Fp.inverse_roots s
    let i2 := alloc.vec.Vec.len inverses
    let sound ←
      program.Program.start_loop0 { start := 0#usize, «end» := i2 } inverses
        true
    let r1 ← error.check error.Abort.Square sound
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i3 ← program.Tape.atoms tape
      let i4 ← program.FORMED
      let i5 ← i3 + i4
      let size ← i5 * width
      let i6 ← coins * size
      let v ←
        alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
          moulin_core.field.Fp.ZERO i6
      let cells ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
      let i7 ← coins * width
      let cells1 ←
        program.Program.start_loop1 { start := 0#usize, «end» := i7 } layout1
          slots squares least tape.chain tape.sources tape.masks tape.rounds
          tape.end width inverses size cells
      let spare ←
        if width = 1#usize
        then program.spare_sums layout1 slots squares
        else
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
            (alloc.vec.Vec.new moulin_core.field.Fp)
      let i8 ← tape.masks + 1#usize
      let i9 ← coins * i8
      let all ←
        alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
          moulin_core.field.Fp.ZERO i9
      let i10 ← claims.LANES * layout1.groups
      let sums ←
        alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
          moulin_core.field.Fp.ZERO i10
      ok (core.result.Result.Ok
        {
          tape,
          coins,
          width,
          cells := cells1,
          spare,
          round := 0#usize,
          used := 0#usize,
          record := { squares := opened, opened := all, spare := sums }
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        program.Program (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      program.Program (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::next]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Program.next_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (i3 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i4 : Std.Usize) (i5 : Std.Usize) (size : Std.Usize)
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
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let i6 ← k * size
    let i7 ← k + 1#usize
    let i8 ← i7 * size
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) v2 { start := i6, «end» := i8 }
    let out1 ←
      program.Tape.open
        { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 } s1
        i3 i4 i5 out
    ok (cont (iter1, out1))

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::next]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Program.next_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (i3 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (i4 : Std.Usize) (i5 : Std.Usize) (size : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => program.Program.next_loop.body i i1 i2 v v1 i3 s i4
      i5 size iter1 out1)
    (iter, out)

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::next]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Program.next
  (self : program.Program) :
  Result ((Option (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) × program.Program)
  := do
  let i := alloc.vec.Vec.len self.tape.rounds
  if self.round > i
  then ok (none, self)
  else
    let i1 ← program.Tape.atoms self.tape
    let i2 ← program.FORMED
    let i3 ← i1 + i2
    let size ← i3 * self.width
    let i4 ← self.coins * self.tape.masks
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.spare
    let i5 := alloc.vec.Vec.len v
    let i6 ← i4 + i5
    let v1 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i6
    let out ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v1
    let out1 ←
      program.Program.next_loop { start := 0#usize, «end» := self.coins }
        self.tape.chain self.tape.sources self.tape.masks self.tape.rounds
        self.tape.end self.width self.cells self.round self.used size out
    if self.round = 0#usize
    then
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.spare
      let s := alloc.vec.Vec.deref v2
      let out2 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out1 s
      ok (some out2, self)
    else ok (some out1, self)

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::take]: loop body 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.program.Program.take_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (i3 : Std.Usize)
  (r : Std.Usize) (i4 : Std.Usize) (sums : Slice moulin_core.field.Fp)
  (size : Std.Usize) (each : Std.Usize) (iter : core.ops.range.Range Std.Usize)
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
    let i5 ← k * each
    let i6 ← k + 1#usize
    let i7 ← i6 * each
    let own ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) sums { start := i5, «end» := i7 }
    let i8 ← i2 + 1#usize
    let i9 ← k * i8
    let «at» ← i9 + i4
    let i10 ← «at» + each
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) r1.opened { start := «at», «end» := i10 }
    let s2 ←
      core.slice.Slice.copy_from_slice
        moulin_core.field.Fp.Insts.CoreMarkerCopy s1 own
    if last
    then
      let v2 := index_mut_back s2
      ok (cont (iter1, s, { r1 with opened := v2 }, true))
    else
      let (v2, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
      let i11 ← k * size
      let i12 ← k + 1#usize
      let i13 ← i12 * size
      let (s3, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          moulin_core.field.Fp) v2 { start := i11, «end» := i13 }
      let s4 ←
        program.Tape.take
          { chain := i, sources := i1, masks := i2, rounds := v, «end» := v1 }
          s3 i3 r i4 own
      let v3 := index_mut_back1 s4
      let s5 := deref_mut_back v3
      let v4 := index_mut_back s2
      ok (cont (iter1, s5, { r1 with opened := v4 }, false))

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::take]: loop 0:
    Source: 'glaze/lasting/src/program.rs' -/
@[rust_loop]
def _root_.glaze_lasting.program.Program.take_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec program.Times))
  (v1 : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)) (i3 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (r : Std.Usize) (i4 : Std.Usize) (r1 : program.Record)
  (sums : Slice moulin_core.field.Fp) (size : Std.Usize) (last : Bool)
  (each : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    program.Record)
  := do
  loop
    (fun (iter1, s1, r2, last1) => program.Program.take_loop.body i i1 i2 v v1
      i3 r i4 sums size each iter1 s1 r2 last1)
    (iter, s, r1, last)

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::take]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Program.take
  (self : program.Program) (sums : Slice moulin_core.field.Fp) :
  Result program.Program
  := do
  let i ← program.Tape.atoms self.tape
  let i1 ← program.FORMED
  let i2 ← i + i1
  let size ← i2 * self.width
  let i3 := alloc.vec.Vec.len self.tape.rounds
  let (last, each) ←
    if self.round = i3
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
      self.tape.chain self.tape.sources self.tape.masks self.tape.rounds
      self.tape.end self.width self.cells self.round self.used self.record sums
      size last each
  let (s1, r1) ←
    if self.round = 0#usize
    then
      do
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut r.spare)
      let i4 ← self.coins * each
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice moulin_core.field.Fp)
          sums { start := i4 }
      let s4 ←
        core.slice.Slice.copy_from_slice
          moulin_core.field.Fp.Insts.CoreMarkerCopy s2 s3
      let s5 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
          moulin_core.field.Fp)
      let v := deref_mut_back s4
      ok (s5, { r with spare := v })
    else ok (self.spare, r)
  let i4 ← self.round + 1#usize
  let i5 ← self.used + each
  ok
    { self with cells := s, spare := s1, round := i4, used := i5, record := r1
    }

/-- [glaze_lasting::program::{glaze_lasting::program::Program}::record]:
    Source: 'glaze/lasting/src/program.rs' -/
def _root_.glaze_lasting.program.Program.impl.record
  (self : program.Program) : Result program.Record := do
  ok self.record

end glaze_lasting
