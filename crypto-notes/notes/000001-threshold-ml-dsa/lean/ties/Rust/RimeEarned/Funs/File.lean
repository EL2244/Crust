-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.CappedWipe
import Rust.RimeEarned.Funs.Frame
import Rust.RimeEarned.Funs.Pack
import Rust.RimeEarned.Funs.Params
import Rust.RimeEarned.Funs.Pick
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::file::FILE_BYTES]
    Source: 'rime-earned/src/file.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.file.FILE_BYTES : Std.Usize := 619072#usize

/-- [rime_earned::file::DIM]
    Source: 'rime-earned/src/file.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.file.DIM : Std.Usize := 512#usize

/-- [rime_earned::file::PLANES]
    Source: 'rime-earned/src/file.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.file.PLANES : Std.Usize := 192#usize

/-- [rime_earned::file::MU_AT]
    Source: 'rime-earned/src/file.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.file.MU_AT : Std.Usize := 65536#usize

/-- [rime_earned::file::Y_AT]
    Source: 'rime-earned/src/file.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.file.Y_AT : Std.Usize := 225088#usize

/-- [rime_earned::file::WIDEST]
    Source: 'rime-earned/src/file.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.file.WIDEST : Result Std.U32 := 1#u32 <<< 18#i32

/-- [rime_earned::file::TRIALS]
    Source: 'rime-earned/src/file.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.file.TRIALS : Std.U64 := 64#u64

/-- [rime_earned::file::{impl core::clone::Clone for rime_earned::file::Rate}::clone]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.Rate.Insts.CoreCloneClone.clone
  (self : file.Rate) : Result file.Rate := do
  ok self

/-- Trait implementation: [rime_earned::file::{impl core::clone::Clone for rime_earned::file::Rate}]
    Source: 'rime-earned/src/file.rs' -/
@[reducible]
def _root_.rime_earned.file.Rate.Insts.CoreCloneClone : core.clone.Clone file.Rate := {
  clone := file.Rate.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::file::{impl core::marker::Copy for rime_earned::file::Rate}]
    Source: 'rime-earned/src/file.rs' -/
@[reducible]
def _root_.rime_earned.file.Rate.Insts.CoreMarkerCopy : core.marker.Copy file.Rate := {
  cloneInst := file.Rate.Insts.CoreCloneClone
}

/-- Trait implementation: [rime_earned::file::{impl core::marker::StructuralPartialEq for rime_earned::file::Rate}]
    Source: 'rime-earned/src/file.rs' -/
@[reducible]
def _root_.rime_earned.file.Rate.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq file.Rate := {
}

/-- [rime_earned::file::{impl core::cmp::PartialEq<rime_earned::file::Rate> for rime_earned::file::Rate}::eq]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.Rate.Insts.CoreCmpPartialEqRate.eq
  (self : file.Rate) (other : file.Rate) : Result Bool := do
  if self.hints = other.hints
  then
    if self.squares = other.squares
    then
      if self.largest = other.largest
      then
        if self.most = other.most
        then ok (self.turns = other.turns)
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [rime_earned::file::{impl core::cmp::PartialEq<rime_earned::file::Rate> for rime_earned::file::Rate}]
    Source: 'rime-earned/src/file.rs' -/
@[reducible]
impl_def file.Rate.Insts.CoreCmpPartialEqRate : core.cmp.PartialEq file.Rate
  file.Rate := {
  eq := file.Rate.Insts.CoreCmpPartialEqRate.eq
  ne := core.cmp.PartialEq.ne.trait_default
    file.Rate.Insts.CoreCmpPartialEqRate
}

/-- [rime_earned::file::{impl core::cmp::Eq for rime_earned::file::Rate}::assert_fields_are_eq]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.Rate.Insts.CoreCmpEq.assert_fields_are_eq
  (self : file.Rate) : Result Unit := do
  ok ()

/-- Trait implementation: [rime_earned::file::{impl core::cmp::Eq for rime_earned::file::Rate}]
    Source: 'rime-earned/src/file.rs' -/
@[reducible]
def _root_.rime_earned.file.Rate.Insts.CoreCmpEq : core.cmp.Eq file.Rate := {
  partialEqInst := file.Rate.Insts.CoreCmpPartialEqRate
  assert_fields_are_eq := file.Rate.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [rime_earned::file::{impl core::fmt::Debug for rime_earned::file::Rate}::fmt]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.Rate.Insts.CoreFmtDebug.fmt
  (self : file.Rate) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugU64 self.hints
  let dyn1 := Dyn.mk _ core.fmt.DebugU64 self.squares
  let dyn2 := Dyn.mk _ core.fmt.DebugU32 self.largest
  let dyn3 := Dyn.mk _ core.fmt.DebugU64 self.most
  let dyn4 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugBool) self.turns
  core.fmt.Formatter.debug_struct_field5_finish f (Rust.toStr "Rate") (Rust.toStr
    "hints") dyn (Rust.toStr "squares") dyn1 (Rust.toStr "largest") dyn2 (Rust.toStr "most")
    dyn3 (Rust.toStr "turns") dyn4

/-- Trait implementation: [rime_earned::file::{impl core::fmt::Debug for rime_earned::file::Rate}]
    Source: 'rime-earned/src/file.rs' -/
@[reducible]
def _root_.rime_earned.file.Rate.Insts.CoreFmtDebug : core.fmt.Debug file.Rate := {
  fmt := file.Rate.Insts.CoreFmtDebug.fmt
}

/-- [rime_earned::file::{rime_earned::file::Rate}::passes]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.Rate.passes (self : file.Rate) : Result Bool := do
  if self.turns
  then
    let i ← file.WIDEST
    if self.largest < i
    then
      let i1 ← 1#u64 <<< 20#i32
      if self.most <= i1
      then
        let i2 ← file.TRIALS * 4#u64
        let i3 ← i2 <<< 17#i32
        if self.hints <= i3
        then
          let i4 ← file.TRIALS * 256#u64
          let i5 ← i4 <<< 32#i32
          ok (self.squares <= i5)
        else ok false
      else ok false
    else ok false
  else ok false

/-- [rime_earned::file::signed24]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.signed24_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← 3#usize * p
    let i1 ← Slice.index_usize b i
    let i2 ← 3#usize * p
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize b i3
    let i5 ← 3#usize * p
    let i6 ← i5 + 2#usize
    let i7 ← Slice.index_usize b i6
    let i8 ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ 0#u8, i1, i4, i7 ]))
    let i9 ← lift (UScalar.hcast .I32 i8)
    let i10 ← i9 >>> 8#i32
    let a ← Array.update out p i10
    ok (cont (iter1, a))

/-- [rime_earned::file::signed24]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.signed24_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, out1) => file.signed24_loop.body b iter1 out1)
    (iter, out)

/-- [rime_earned::file::signed24]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.signed24 (b : Slice Std.U8) : Result (Array Std.I32 256#usize) := do
  let out := Array.repeat 256#usize 0#i32
  file.signed24_loop { start := 0#usize, «end» := 256#usize } b out

/-- [rime_earned::file::read_dual]: loop body 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.read_dual_loop0_loop0.body
  (b : Slice Std.U8) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← 128#usize * j
    let i1 ← p / 2#usize
    let i2 ← i + i1
    let i3 ← Slice.index_usize b i2
    let i4 ← p % 2#usize
    let i5 ← 4#usize * i4
    let i6 ← i3 >>> i5
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 256#usize)) out j
    let i7 ← lift (i6 &&& 15#u8)
    let a1 ← Array.update a p i7
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_earned::file::read_dual]: loop 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.read_dual_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U8 256#usize)) (j : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, out1) => file.read_dual_loop0_loop0.body b j iter1 out1)
    (iter, out)

/-- [rime_earned::file::read_dual]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.read_dual_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      file.read_dual_loop0_loop0 { start := 0#usize, «end» := 256#usize } b out
        j
    ok (cont (iter1, out1))

/-- [rime_earned::file::read_dual]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.read_dual_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, out1) => file.read_dual_loop0.body b iter1 out1)
    (iter, out)

/-- [rime_earned::file::read_dual]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.read_dual
  (b : Slice Std.U8) : Result (alloc.vec.Vec (Array Std.U8 256#usize)) := do
  let a := Array.repeat 256#usize 0#u8
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU8) a
      file.DIM
  file.read_dual_loop0 { start := 0#usize, «end» := file.DIM } b out

/-- [rime_earned::file::read_mu]: loop body 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.read_mu_loop0_loop0.body
  (b : Slice Std.U8) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I16 512#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I16 512#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.I16 512#usize))
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, «at»))
  | some i =>
    let i1 ← Slice.index_usize b «at»
    let i2 ← «at» + 1#usize
    let i3 ← Slice.index_usize b i2
    let i4 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i1, i3 ]))
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I16 512#usize)) out j
    let i5 ← lift (UScalar.hcast .I16 i4)
    let a1 ← Array.update a i i5
    let at1 ← «at» + 2#usize
    let v := index_mut_back a1
    ok (cont (iter1, v, at1))

/-- [rime_earned::file::read_mu]: loop 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.read_mu_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.I16 512#usize)) («at» : Std.Usize)
  (j : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I16 512#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, at1) => file.read_mu_loop0_loop0.body b j iter1 out1
      at1)
    (iter, out, «at»)

/-- [rime_earned::file::read_mu]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.read_mu_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I16 512#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I16 512#usize)) × Std.Usize) (alloc.vec.Vec (Array Std.I16 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j + 1#usize
    let (out1, at1) ←
      file.read_mu_loop0_loop0 { start := i, «end» := file.DIM } b out «at» j
    ok (cont (iter1, out1, at1))

/-- [rime_earned::file::read_mu]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.read_mu_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.I16 512#usize)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I16 512#usize))
  := do
  loop
    (fun (iter1, out1, at1) => file.read_mu_loop0.body b iter1 out1 at1)
    (iter, out, «at»)

/-- [rime_earned::file::read_mu]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.read_mu
  (b : Slice Std.U8) : Result (alloc.vec.Vec (Array Std.I16 512#usize)) := do
  let a := Array.repeat 512#usize 0#i16
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize core.clone.CloneI16) a
      file.PLANES
  file.read_mu_loop0 { start := 0#usize, «end» := file.PLANES } b out
    file.MU_AT

/-- [rime_earned::file::read_y]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.read_y_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 768#usize * j
    let i1 ← file.Y_AT + i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i1 }
    let a ← file.signed24 s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [rime_earned::file::read_y]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.read_y_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, out1) => file.read_y_loop.body b iter1 out1)
    (iter, out)

/-- [rime_earned::file::read_y]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.read_y
  (b : Slice Std.U8) : Result (alloc.vec.Vec (Array Std.I32 256#usize)) := do
  let out := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) file.DIM
  file.read_y_loop { start := 0#usize, «end» := file.DIM } b out

/-- [rime_earned::file::high_part]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.high_part_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t1)
  | some p =>
    let i ← p / 256#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) t1 i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let i3 ← i2 <<< 13#i32
    let a1 ← Array.update a i1 i3
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_earned::file::high_part]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.high_part_loop
  (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t11) => file.high_part_loop.body iter1 t11)
    (iter, t1)

/-- [rime_earned::file::high_part]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.high_part
  (set : mldsa.params.Set) (pk : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let p ← mldsa.params.Set.params set
  let t1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      p.k
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t1)
  let (_, s1) ← mldsa.encode.pk_decode set pk s
  let t11 := deref_mut_back s1
  let i := alloc.vec.Vec.len t11
  let i1 ← 256#usize * i
  file.high_part_loop { start := 0#usize, «end» := i1 } t11

/-- [rime_earned::file::sixteenth]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.sixteenth (w : Std.U32) : Result Std.U16 := do
  let i ← lift (core.convert.num.FromU64U32.from w)
  let i1 ← i <<< 16#i32
  let i2 ← mldsa.ring.Q / 2#u32
  let i3 ← lift (core.convert.num.FromU64U32.from i2)
  let i4 ← i1 + i3
  let i5 ← lift (core.convert.num.FromU64U32.from mldsa.ring.Q)
  let phase ← i4 / i5
  let i6 ← phase + 128#u64
  let i7 ← i6 >>> 8#i32
  let i8 ← lift (UScalar.cast .U16 i7)
  ok (i8 &&& 15#u16)

/-- [rime_earned::file::turned]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.turned
  (a : Array Std.U32 256#usize) (e : Std.Usize) (i : Std.Usize) :
  Result Std.U32
  := do
  let i1 ← i + 512#usize
  let i2 ← i1 - e
  let «from» ← i2 % 512#usize
  if «from» < 256#usize
  then Array.index_usize a «from»
  else
    let i3 ← «from» - 256#usize
    let i4 ← Array.index_usize a i3
    let i5 ← mldsa.ring.Q - i4
    i5 % mldsa.ring.Q

/-- [rime_earned::file::turned_signed]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.turned_signed
  (a : Array Std.I32 256#usize) (e : Std.Usize) (i : Std.Usize) :
  Result Std.I32
  := do
  let i1 ← i + 512#usize
  let i2 ← i1 - e
  let «from» ← i2 % 512#usize
  if «from» < 256#usize
  then Array.index_usize a «from»
  else let i3 ← «from» - 256#usize
       let i4 ← Array.index_usize a i3
       -. i4

/-- [rime_earned::file::lifted]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.lifted_loop.body
  (x : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← lift (core.convert.num.FromI64I32.from i1)
    let i3 ← mldsa.ring.reduce_signed i2
    let a ← Array.update out i i3
    ok (cont (iter1, a))

/-- [rime_earned::file::lifted]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.lifted_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => file.lifted_loop.body x iter1 out1)
    (iter, out)

/-- [rime_earned::file::lifted]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.lifted
  (x : Array Std.I32 256#usize) : Result (Array Std.U32 256#usize) := do
  let out := Array.repeat 256#usize 0#u32
  file.lifted_loop { start := 0#usize, «end» := 256#usize } x out

/-- [rime_earned::file::first_column]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.first_column_loop.body
  (m : mldsa.ring.Matrix) (hat : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let a ← Array.index_usize m.rows r
    let a1 ← Array.index_usize a 0#usize
    let a2 ← mldsa.ring.multiply_out a1 hat
    let out1 ← alloc.vec.Vec.push out a2
    ok (cont (iter1, out1))

/-- [rime_earned::file::first_column]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.first_column_loop
  (iter : core.ops.range.Range Std.Usize) (m : mldsa.ring.Matrix)
  (hat : Array Std.U32 256#usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => file.first_column_loop.body m hat iter1 out1)
    (iter, out)

/-- [rime_earned::file::first_column]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.first_column
  (g : group.Group) (x : Array Std.I32 256#usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let hat ← file.lifted x
  let i ← params.Row.k2 g.row
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) i
  let hat1 ← mldsa.ring.ntt hat
  let i1 ← params.Row.k2 g.row
  file.first_column_loop { start := 0#usize, «end» := i1 } g.a hat1 out

/-- [rime_earned::file::hints]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.hints_loop.body
  (i : Std.U32) (base : Slice Std.U16) (o : Slice Std.U32) (width : pick.Width)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done sum)
  | some p =>
    let i1 ← Slice.index_usize base p
    let i2 ← lift (core.convert.num.FromU32U16.from i1)
    let beta ← i2 % i
    let i3 ← params.CELL / i
    let i4 ← i3 * beta
    let i5 ← Slice.index_usize o p
    let i6 ← i4 + i5
    let i7 ← mldsa.ring.Q - 1#u32
    let i8 ← i6 % i7
    let i9 ← pick.centred i8
    let i10 ← pick.Width.tri width i9
    let i11 ← lift (core.convert.num.FromU64U32.from i10)
    let sum1 ← sum + i11
    ok (cont (iter1, sum1))

/-- [rime_earned::file::hints]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.hints_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (base : Slice Std.U16)
  (o : Slice Std.U32) (width : pick.Width) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => file.hints_loop.body i base o width iter1 sum1)
    (iter, sum)

/-- [rime_earned::file::hints]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.hints
  (g : group.Group) (base : Slice Std.U16) (o : Slice Std.U32) :
  Result Std.U64
  := do
  let i ← lift (UScalar.cast .U64 g.row.t)
  let i1 ← i <<< 40#i32
  let i2 ← i1 / g.row.bw
  let i3 ← 1#u64 <<< 28#i32
  let i4 ← i2 + i3
  let i5 ← 6#u64 * i4
  let width ← pick.Width.new i5
  file.hints_loop { start := 0#usize, «end» := 256#usize } g.row.l0 base o
    width 0#u64

/-- [rime_earned::file::serves]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.serves
  (g : group.Group) (base : Slice Std.U16) (x : file.Offset) :
  Result Bool
  := do
  let i ← mldsa.ring.signed_norm x.u0
  let i1 ← file.WIDEST
  if i < i1
  then
    let s := alloc.vec.Vec.deref x.o
    let i2 ← file.hints g base s
    let i3 ← 8#u64 <<< 17#i32
    ok (i2 <= i3)
  else ok false

/-- [rime_earned::file::{rime_earned::file::File}::install]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.install
  (g : group.Group) (bytes : Slice Std.U8) :
  Result (core.result.Result file.File Abort)
  := do
  let i := Slice.len bytes
  if i != file.FILE_BYTES
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 102#u8, 105#u8, 108#u8, 101#u8 ]))
    let f ← frame.h s
    let s1 ← lift (Array.to_slice g.gid)
    let f1 ← frame.Framed.part f s1
    let f2 ← frame.Framed.part f1 bytes
    let a ← frame.Framed.public 64#usize f2
    let v ← file.read_dual bytes
    let v1 ← file.read_mu bytes
    let v2 ← file.read_y bytes
    let i1 ← 768#usize * file.DIM
    let i2 ← file.Y_AT + i1
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := i2 }
    let a1 ← file.signed24 s2
    let s3 := alloc.vec.Vec.deref g.pk
    let v3 ← file.high_part g.row.set s3
    ok (core.result.Result.Ok
      {
        gid := g.gid,
        fd := a,
        dual := v,
        mu := v1,
        y := v2,
        v0 := a1,
        high := v3
      })

/-- [rime_earned::file::{rime_earned::file::File}::name]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.name (self : file.File) : Result (Array Std.U8 64#usize) := do
  ok self.fd

/-- [rime_earned::file::{rime_earned::file::File}::gid]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.impl.gid
  (self : file.File) : Result (Array Std.U8 64#usize) := do
  ok self.gid

/-- [rime_earned::file::{rime_earned::file::File}::start]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.start_loop0.body
  (w : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (f : Array Std.U16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    256#usize)) (Array Std.U16 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some p =>
    let i ← Array.index_usize w p
    let i1 ← file.sixteenth i
    let a ← Array.update f p i1
    ok (cont (iter1, a))

/-- [rime_earned::file::{rime_earned::file::File}::start]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.start_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 256#usize)
  (f : Array Std.U16 256#usize) :
  Result (Array Std.U16 256#usize)
  := do
  loop
    (fun (iter1, f1) => file.File.start_loop0.body w iter1 f1)
    (iter, f)

/-- [rime_earned::file::{rime_earned::file::File}::start]: loop body 2:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.start_loop1_loop0.body
  (self : file.File) (f : Array Std.U16 256#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) (file.File ×
    Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some p =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        256#usize)) self.dual j
    let i ← Array.index_usize a p
    let i1 ← lift (core.convert.num.FromU16U8.from i)
    let i2 ← Array.index_usize f p
    let i3 ← lift (core.num.U16.wrapping_mul i1 i2)
    let sum1 ← lift (core.num.U16.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [rime_earned::file::{rime_earned::file::File}::start]: loop 2:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.start_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : file.File)
  (f : Array Std.U16 256#usize) (j : Std.Usize) (sum : Std.U16) :
  Result (file.File × Std.U16)
  := do
  loop
    (fun (iter1, sum1) => file.File.start_loop1_loop0.body self f j iter1 sum1)
    (iter, sum)

/-- [rime_earned::file::{rime_earned::file::File}::start]: loop body 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.start_loop1.body
  (f : Array Std.U16 256#usize) (iter : core.ops.range.Range Std.Usize)
  (self : file.File) (g : Array Std.I16 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × file.File × (Array
    Std.I16 512#usize)) (Array Std.I16 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some j =>
    let (self1, sum) ←
      file.File.start_loop1_loop0 { start := 0#usize, «end» := 256#usize } self
        f j 8#u16
    let i ← lift (sum &&& 15#u16)
    let i1 ← lift (UScalar.hcast .I16 i)
    let i2 ← i1 - 8#i16
    let a ← Array.update g j i2
    ok (cont (iter1, self1, a))

/-- [rime_earned::file::{rime_earned::file::File}::start]: loop 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.start_loop1
  (iter : core.ops.range.Range Std.Usize) (self : file.File)
  (f : Array Std.U16 256#usize) (g : Array Std.I16 512#usize) :
  Result (Array Std.I16 512#usize)
  := do
  loop
    (fun (iter1, self1, g1) => file.File.start_loop1.body f iter1 self1 g1)
    (iter, self, g)

/-- [rime_earned::file::{rime_earned::file::File}::start]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.start
  (self : file.File) (w : Array Std.U32 256#usize) :
  Result (Array Std.I16 512#usize)
  := do
  let f := Array.repeat 256#usize 0#u16
  let g := Array.repeat 512#usize 0#i16
  let f1 ← file.File.start_loop0 { start := 0#usize, «end» := 256#usize } w f
  file.File.start_loop1 { start := 0#usize, «end» := file.DIM } self f1 g

/-- [rime_earned::file::{rime_earned::file::File}::planes]: loop body 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.planes_loop0_loop0.body
  (self : file.File) (g : Array Std.I16 512#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) (file.File ×
    Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, a))
  | some i =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        512#usize)) self.mu j
    let i1 ← Array.index_usize a1 i
    let i2 ← lift (core.convert.num.FromI32I16.from i1)
    let i3 ← Array.index_usize g i
    let i4 ← lift (core.convert.num.FromI32I16.from i3)
    let i5 ← lift (core.num.I32.wrapping_mul i2 i4)
    let a2 ← lift (core.num.I32.wrapping_add a i5)
    ok (cont (iter1, a2))

/-- [rime_earned::file::{rime_earned::file::File}::planes]: loop 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.planes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : file.File)
  (g : Array Std.I16 512#usize) (j : Std.Usize) (a : Std.I32) :
  Result (file.File × Std.I32)
  := do
  loop
    (fun (iter1, a1) => file.File.planes_loop0_loop0.body self g j iter1 a1)
    (iter, a)

/-- [rime_earned::file::{rime_earned::file::File}::planes]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.planes_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : file.File)
  (g : Array Std.I16 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × file.File × (Array
    Std.I16 512#usize)) (Array Std.I16 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some back =>
    let i ← file.PLANES - 1#usize
    let j ← i - back
    let i1 ← Array.index_usize g j
    let i2 ← lift (core.convert.num.FromI32I16.from i1)
    let i3 ← 512#i32 * i2
    let a ← i3 + 4096#i32
    let i4 ← j + 1#usize
    let i5 ← lift (~~~ 31#usize)
    let i6 ← lift (i4 &&& i5)
    let (self1, a1) ←
      file.File.planes_loop0_loop0 { start := i6, «end» := file.DIM } self g j
        a
    let i7 ← Array.index_usize g j
    let i8 ← lift (core.convert.num.FromI32I16.from i7)
    let i9 ← a1 >>> 13#i32
    let i10 ← 16#i32 * i9
    let i11 ← lift (core.num.I32.wrapping_sub i8 i10)
    let i12 ← lift (IScalar.cast .I16 i11)
    let a2 ← Array.update g j i12
    ok (cont (iter1, self1, a2))

/-- [rime_earned::file::{rime_earned::file::File}::planes]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.planes_loop0
  (iter : core.ops.range.Range Std.Usize) (self : file.File)
  (g : Array Std.I16 512#usize) :
  Result (Array Std.I16 512#usize)
  := do
  loop
    (fun (iter1, self1, g1) => file.File.planes_loop0.body iter1 self1 g1)
    (iter, self, g)

/-- [rime_earned::file::{rime_earned::file::File}::planes]:
    Source: 'rime-earned/src/file.rs' -/
@[reducible]
def _root_.rime_earned.file.File.planes
  (self : file.File) (g : Array Std.I16 512#usize) :
  Result (Array Std.I16 512#usize)
  := do
  file.File.planes_loop0 { start := 0#usize, «end» := file.PLANES } self g

/-- [rime_earned::file::{rime_earned::file::File}::centre]: loop body 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.centre_loop0_loop0.body
  (self : file.File) (j : Std.Usize) (c : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (file.File × (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, y))
  | some p =>
    let i ← Array.index_usize y p
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) self.y j
    let i1 ← Array.index_usize a p
    let i2 ← lift (core.num.I32.wrapping_mul c i1)
    let i3 ← lift (core.num.I32.wrapping_add i i2)
    let a1 ← Array.update y p i3
    ok (cont (iter1, a1))

/-- [rime_earned::file::{rime_earned::file::File}::centre]: loop 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.centre_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : file.File)
  (y : Array Std.I32 256#usize) (j : Std.Usize) (c : Std.I32) :
  Result (file.File × (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, y1) => file.File.centre_loop0_loop0.body self j c iter1 y1)
    (iter, y)

/-- [rime_earned::file::{rime_earned::file::File}::centre]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.centre_loop0.body
  (g : Array Std.I16 512#usize) (iter : core.ops.range.Range Std.Usize)
  (self : file.File) (y : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × file.File × (Array
    Std.I32 256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some j =>
    let i ← Array.index_usize g j
    let c ← lift (core.convert.num.FromI32I16.from i)
    let (self1, y1) ←
      file.File.centre_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        self y j c
    ok (cont (iter1, self1, y1))

/-- [rime_earned::file::{rime_earned::file::File}::centre]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.centre_loop0
  (iter : core.ops.range.Range Std.Usize) (self : file.File)
  (g : Array Std.I16 512#usize) (y : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, self1, y1) => file.File.centre_loop0.body g iter1 self1 y1)
    (iter, self, y)

/-- [rime_earned::file::{rime_earned::file::File}::centre]: loop body 2:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.centre_loop1.body
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some p =>
    let i ← Array.index_usize y p
    let i1 ← lift (core.num.I32.wrapping_shl i 8#u32)
    let i2 ← i1 >>> 12#i32
    let a ← Array.update y p i2
    ok (cont (iter1, a))

/-- [rime_earned::file::{rime_earned::file::File}::centre]: loop 2:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.centre_loop1
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, y1) => file.File.centre_loop1.body iter1 y1)
    (iter, y)

/-- [rime_earned::file::{rime_earned::file::File}::centre]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.centre
  (self : file.File) (w : Array Std.U32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  let g ← file.File.start self w
  let y := Array.repeat 256#usize 0#i32
  let g1 ← file.File.planes self g
  let y1 ←
    file.File.centre_loop0 { start := 0#usize, «end» := file.DIM } self g1 y
  file.File.centre_loop1 { start := 0#usize, «end» := 256#usize } y1

/-- [rime_earned::file::{rime_earned::file::File}::centre_for]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.centre_for_loop.body
  (self : file.File) (i : Std.U32)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (b : Std.Usize)
  (base : Slice Std.U16) (step : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (file.File × (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, w))
  | some p =>
    let i1 ← Slice.index_usize base p
    let i2 ← lift (core.convert.num.FromU32U16.from i1)
    let beta ← i2 % i
    let i3 ← step * beta
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v 0#usize
    let i4 ← file.turned a b p
    let i5 ← i3 + i4
    let i6 ← i5 + mldsa.ring.Q
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) self.high 0#usize
    let i7 ← Array.index_usize a1 p
    let i8 ← i6 - i7
    let i9 ← i8 % mldsa.ring.Q
    let a2 ← Array.update w p i9
    ok (cont (iter1, a2))

/-- [rime_earned::file::{rime_earned::file::File}::centre_for]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.centre_for_loop
  (iter : core.ops.range.Range Std.Usize) (self : file.File) (i : Std.U32)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (b : Std.Usize)
  (base : Slice Std.U16) (step : Std.U32) (w : Array Std.U32 256#usize) :
  Result (file.File × (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, w1) => file.File.centre_for_loop.body self i v b base step
      iter1 w1)
    (iter, w)

/-- [rime_earned::file::{rime_earned::file::File}::centre_for]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.centre_for
  (self : file.File) (g : group.Group) (b : Std.Usize) (base : Slice Std.U16) :
  Result (Array Std.I32 256#usize)
  := do
  let step ← params.CELL / g.row.l0
  let w := Array.repeat 256#usize 0#u32
  let (self1, w1) ←
    file.File.centre_for_loop { start := 0#usize, «end» := 256#usize } self
      g.row.l0 g.a1 b base step w
  file.File.centre self1 w1

/-- [rime_earned::file::{rime_earned::file::File}::image]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.image_loop.body
  (self : file.File) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (b : Std.Usize) (first : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (o : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some p =>
    let r ← p / 256#usize
    let i ← p % 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) first r
    let i1 ← Array.index_usize a i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v r
    let i2 ← file.turned a1 b i
    let i3 ← i1 + i2
    let i4 ← i3 + mldsa.ring.Q
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) self.high r
    let i5 ← Array.index_usize a2 i
    let i6 ← i4 - i5
    let i7 ← i6 % mldsa.ring.Q
    let o2 ← alloc.vec.Vec.push o i7
    ok (cont (iter1, o2))

/-- [rime_earned::file::{rime_earned::file::File}::image]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.image_loop
  (iter : core.ops.range.Range Std.Usize) (self : file.File)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) (b : Std.Usize)
  (first : alloc.vec.Vec (Array Std.U32 256#usize)) (o : alloc.vec.Vec Std.U32)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, o1) => file.File.image_loop.body self v b first iter1 o1)
    (iter, o)

/-- [rime_earned::file::{rime_earned::file::File}::image]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.image
  (self : file.File) (g : group.Group) (u0 : Array Std.I32 256#usize)
  (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let first ← file.first_column g u0
  let i ← params.Row.places g.row
  let o := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← params.Row.places g.row
  file.File.image_loop { start := 0#usize, «end» := i1 } self g.a1 b first o

/-- [rime_earned::file::{rime_earned::file::File}::off]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.off_loop.body
  (self : file.File) (turn : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (u0 : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (file.File × (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, u0))
  | some i =>
    let i1 ← file.turned_signed self.v0 turn i
    let i2 ← Array.index_usize u0 i
    let i3 ← i2 + i1
    let a ← Array.update u0 i i3
    ok (cont (iter1, a))

/-- [rime_earned::file::{rime_earned::file::File}::off]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.off_loop
  (iter : core.ops.range.Range Std.Usize) (self : file.File) (turn : Std.Usize)
  (u0 : Array Std.I32 256#usize) :
  Result (file.File × (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, u01) => file.File.off_loop.body self turn iter1 u01)
    (iter, u0)

/-- [rime_earned::file::{rime_earned::file::File}::off]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.off
  (self : file.File) (g : group.Group) (e : Std.U16) (base : Slice Std.U16) :
  Result file.Offset
  := do
  let i ← e / 512#u16
  let b ← lift (core.convert.num.FromUsizeU16.from i)
  let i1 ← e % 512#u16
  let turn ← lift (core.convert.num.FromUsizeU16.from i1)
  let u0 ← file.File.centre_for self g b base
  let (self1, u01) ←
    file.File.off_loop { start := 0#usize, «end» := 256#usize } self turn u0
  let o ← file.File.image self1 g u01 b
  ok { u0 := u01, b, o }

/-- [rime_earned::file::{rime_earned::file::File}::trial]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.trial_loop0.body
  (beta : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (base : Array Std.U16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    256#usize)) (Array Std.U16 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done base)
  | some p =>
    let i ← Slice.index_usize beta p
    let i1 ← lift (core.convert.num.FromU16U8.from i)
    let a ← Array.update base p i1
    ok (cont (iter1, a))

/-- [rime_earned::file::{rime_earned::file::File}::trial]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.trial_loop0
  (iter : core.ops.range.Range Std.Usize) (beta : Slice Std.U8)
  (base : Array Std.U16 256#usize) :
  Result (Array Std.U16 256#usize)
  := do
  loop
    (fun (iter1, base1) => file.File.trial_loop0.body beta iter1 base1)
    (iter, base)

/-- [rime_earned::file::{rime_earned::file::File}::trial]: loop body 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.trial_loop1.body
  (a : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (i : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done i)
  | some p =>
    let i1 ← Array.index_usize a p
    let i2 ← core.num.I32.unsigned_abs i1
    let i3 ← lift (core.convert.num.FromU64U32.from i2)
    let i4 ← Array.index_usize a p
    let i5 ← core.num.I32.unsigned_abs i4
    let i6 ← lift (core.convert.num.FromU64U32.from i5)
    let i7 ← i3 * i6
    let i8 ← i + i7
    ok (cont (iter1, i8))

/-- [rime_earned::file::{rime_earned::file::File}::trial]: loop 1:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.trial_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (a : Array Std.I32 256#usize) :
  Result Std.U64
  := do
  loop
    (fun (iter1, i1) => file.File.trial_loop1.body a iter1 i1)
    (iter, i)

/-- [rime_earned::file::{rime_earned::file::File}::trial]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.trial
  (self : file.File) (g : group.Group) (e : Std.U16) (beta : Slice Std.U8)
  (sum : file.Rate) :
  Result file.Rate
  := do
  let base := Array.repeat 256#usize 0#u16
  let base1 ←
    file.File.trial_loop0 { start := 0#usize, «end» := 256#usize } beta base
  let s ← lift (Array.to_slice base1)
  let x ← file.File.off self g e s
  let i ← mldsa.ring.signed_norm x.u0
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU32 sum.largest i
  let s1 ← lift (Array.to_slice base1)
  let s2 := alloc.vec.Vec.deref x.o
  let row ← file.hints g s1 s2
  let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 sum.most row
  let i3 ← sum.hints + row
  let i4 ←
    file.File.trial_loop1 { start := 0#usize, «end» := 256#usize } sum.squares
      x.u0
  ok { sum with hints := i3, squares := i4, largest := i1, most := i2 }

/-- [rime_earned::file::{rime_earned::file::File}::rate]: loop body 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop_body]
def _root_.rime_earned.file.File.rate_loop.body
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 256#usize))
  (v1 : alloc.vec.Vec (Array Std.I16 512#usize))
  (v2 : alloc.vec.Vec (Array Std.I32 256#usize)) (a2 : Array Std.I32 256#usize)
  (v3 : alloc.vec.Vec (Array Std.U32 256#usize)) (r : params.Row)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v4 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v5 : alloc.vec.Vec Std.U8) (a5 : Array Std.U8 64#usize)
  (v6 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a6 : admit.Admit) (v8 : alloc.vec.Vec Std.U16)
  (i : Std.U64) (seed : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.U8) (sum : file.Rate) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × file.Rate × Bool)
    (file.Rate × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done (sum, whole))
  | some r1 =>
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ 114#u8, 97#u8, 116#u8, 101#u8 ]))
    let f ← frame.h s
    let s1 ← lift (Array.to_slice a1)
    let f1 ← frame.Framed.part f s1
    let s2 ← lift (Array.to_slice seed)
    let f2 ← frame.Framed.part f1 s2
    let s3 ← lift (Array.to_slice (Array.make 1#usize [ r1 ]))
    let f3 ← frame.Framed.part f2 s3
    let i1 ← pack.room r.l0 256#usize
    let i2 ← 2#usize + i1
    let b ← frame.Framed.stream f3 i2
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) b { start := 2#usize }
    let o1 ← pack.digits s4 r.l0 256#usize
    match o1 with
    | none => ok (cont (iter1, sum, false))
    | some beta =>
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) b
          0#usize
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) b
          1#usize
      let i5 ←
        lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i3, i4 ]))
      let s5 := alloc.vec.Vec.deref beta
      let sum1 ←
        file.File.trial
          {
            gid := a,
            fd := a1,
            dual := v,
            mu := v1,
            y := v2,
            v0 := a2,
            high := v3
          }
          {
            row := r,
            did := a3,
            gid := a4,
            a := m,
            a1 := v4,
            pk := v5,
            tr := a5,
            low := v6,
            images := v7,
            «public» := pk,
            wide := g,
            coarse := g1,
            fine := g2,
            first := p,
            tables := t,
            admit := a6,
            moves := v8,
            «seal» := i
          } i5 s5 sum
      ok (cont (iter1, sum1, whole))

/-- [rime_earned::file::{rime_earned::file::File}::rate]: loop 0:
    Source: 'rime-earned/src/file.rs' -/
@[rust_loop]
def _root_.rime_earned.file.File.rate_loop
  (iter : core.ops.range.Range Std.U8) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 256#usize))
  (v1 : alloc.vec.Vec (Array Std.I16 512#usize))
  (v2 : alloc.vec.Vec (Array Std.I32 256#usize)) (a2 : Array Std.I32 256#usize)
  (v3 : alloc.vec.Vec (Array Std.U32 256#usize)) (r : params.Row)
  (a3 : Array Std.U8 64#usize) (a4 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v4 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v5 : alloc.vec.Vec Std.U8) (a5 : Array Std.U8 64#usize)
  (v6 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v7 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a6 : admit.Admit) (v8 : alloc.vec.Vec Std.U16)
  (i : Std.U64) (seed : Array Std.U8 32#usize) (sum : file.Rate) (whole : Bool)
  :
  Result (file.Rate × Bool)
  := do
  loop
    (fun (iter1, sum1, whole1) => file.File.rate_loop.body a a1 v v1 v2 a2 v3 r
      a3 a4 m v4 v5 a5 v6 v7 pk g g1 g2 p t a6 v8 i seed iter1 sum1 whole1)
    (iter, sum, whole)

/-- [rime_earned::file::{rime_earned::file::File}::rate]:
    Source: 'rime-earned/src/file.rs' -/
def _root_.rime_earned.file.File.rate
  (self : file.File) (g : group.Group) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result file.Rate Abort)
  := do
  let s ← lift (Array.to_slice seed)
  ct.open_slice core.marker.CopyU8 s
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 self.gid g.gid
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let a := Array.repeat 32#usize 0#u8
    let s1 ← lift (Array.to_slice seed)
    let s2 ← lift (Array.to_slice a)
    let b1 ← capped.wipe.same s1 s2
    if b1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let short ← mldsa.ring.signed_norm self.v0
      let turns : Bool ←
        if short != 0#u32
        then do
             let i ← 1#u32 <<< 17#i32
             ok (short <= i)
        else ok false
      let i ← lift (UScalar.cast .U8 file.TRIALS)
      let (sum, whole) ←
        file.File.rate_loop { start := 0#u8, «end» := i } self.gid self.fd
          self.dual self.mu self.y self.v0 self.high g.row g.did g.gid 
          g.a g.a1 g.pk g.tr g.low g.images g.public g.wide g.coarse 
          g.fine g.first g.tables g.admit g.moves g.seal seed
          {
            hints := 0#u64,
            squares := 0#u64,
            largest := 0#u32,
            most := 0#u64,
            turns
          } true
      if whole
      then ok (core.result.Result.Ok sum)
      else ok (core.result.Result.Err Abort.Nobody)

end rime_earned
