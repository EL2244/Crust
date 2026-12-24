-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.AllocSrcVecMod
import Rust.GyreHelpedBatch.Funs.Pack
import Rust.GyreHelpedBatch.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::shows::{gyre_helped::shows::View}::lanes]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.View.lanes (self : shows.View) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.row)

/-- [gyre_helped::shows::{gyre_helped::shows::View}::at]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.View.at
  (self : shows.View) (lanes : Slice Std.U32) : Result Std.U32 := do
  let s := alloc.vec.Vec.deref self.row
  pack.dot s lanes

/-- [gyre_helped::shows::{gyre_helped::shows::Show}::value]: loop body 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.shows.Show.value_loop.body
  (v : alloc.vec.Vec (Std.U32 × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let i2 ← lift (UScalar.cast .U64 i1)
    let (_, i3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) v i
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i2 * i4
    let sum1 ← sum + i5
    let i6 ← i % 32#usize
    if i6 = 31#usize
    then
      let i7 ← mldsa.ring.reduce sum1
      let sum2 ← lift (UScalar.cast .U64 i7)
      ok (cont (iter1, sum2))
    else ok (cont (iter1, sum1))

/-- [gyre_helped::shows::{gyre_helped::shows::Show}::value]: loop 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop]
def _root_.gyre_helped.shows.Show.value_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × Std.U32)) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => shows.Show.value_loop.body v iter1 sum1)
    (iter, sum)

/-- [gyre_helped::shows::{gyre_helped::shows::Show}::value]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Show.value (self : shows.Show) : Result Std.U32 := do
  let sum ← lift (UScalar.cast .U64 self.lin)
  let i := alloc.vec.Vec.len self.pairs
  let sum1 ←
    shows.Show.value_loop { start := 0#usize, «end» := i } self.pairs sum
  mldsa.ring.reduce sum1

/-- [gyre_helped::shows::{impl core::ops::drop::Drop for gyre_helped::shows::Show}::drop]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Show.Insts.CoreOpsDropDrop.drop
  (self : shows.Show) : Result shows.Show := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Pair.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) self.pairs
  let i ←
    zeroize.Zeroize.Blanket.zeroize U32.Insts.ZeroizeDefaultIsZeroes self.lin
  ok { self with pairs := v, lin := i }

/-- [gyre_helped::shows::{gyre_helped::shows::Show}::plus]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Show.plus (self : shows.Show) (v : Std.U32) : Result shows.Show := do
  let i ← mldsa.ring.add self.lin v
  ok { self with lin := i }

/-- [gyre_helped::shows::{gyre_helped::shows::Show}::new]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Show.new (kind : shows.Kind) : Result shows.Show := do
  ok { pairs := (alloc.vec.Vec.new (Std.U32 × Std.U32)), lin := 0#u32, kind }

/-- [gyre_helped::shows::{gyre_helped::shows::Show}::pair]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Show.pair
  (self : shows.Show) (x : Std.U32) (y : Std.U32) : Result shows.Show := do
  let i := alloc.vec.Vec.len self.pairs
  let i1 ← 2#usize * i
  let twice ← i1 + 4#usize
  let v ←
    shows.make_room (BuiltinCopy (Std.U32 × Std.U32))
      (Pair.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.pairs 1#usize twice
  let v1 ← alloc.vec.Vec.push v (x, y)
  ok { self with pairs := v1 }

/-- [gyre_helped::shows::{gyre_helped::shows::Fresh}::take]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Fresh.take
  (self : shows.Fresh) : Result (Std.U32 × shows.Fresh) := do
  let i := alloc.vec.Vec.len self.values
  let v ←
    if self.next < i
    then
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.values self.next
    else ok 0#u32
  let i1 ← self.next + 1#usize
  ok (v, { self with next := i1 })

/-- [gyre_helped::shows::{gyre_helped::shows::Show}::sized]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Show.sized
  (kind : shows.Kind) (n : Std.Usize) : Result shows.Show := do
  let v := alloc.vec.Vec.with_capacity (Std.U32 × Std.U32) n
  ok { pairs := v, lin := 0#u32, kind }

/-- [gyre_helped::shows::{gyre_helped::shows::Show}::product]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Show.product
  (x : Std.U32) (y : Std.U32) (kind : shows.Kind) : Result shows.Show := do
  let s ← shows.Show.sized kind 1#usize
  shows.Show.pair s x y

/-- [gyre_helped::shows::apply]: loop body 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.shows.apply_loop0.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (input : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some c =>
    let i ← Slice.index_usize v c
    let i1 ← c / 256#usize
    let i2 ← c % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize input i1
    let a1 ← Array.update a i2 i
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [gyre_helped::shows::apply]: loop 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop]
def _root_.gyre_helped.shows.apply_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (input : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, input1) => shows.apply_loop0.body v iter1 input1)
    (iter, input)

/-- [gyre_helped::shows::apply]: loop body 1:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.shows.apply_loop1.body
  (output : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c / 256#usize
    let i1 ← c % 256#usize
    let a ← Array.index_usize output i
    let i2 ← Array.index_usize a i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [gyre_helped::shows::apply]: loop 1:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop]
def _root_.gyre_helped.shows.apply_loop1
  (iter : core.ops.range.Range Std.Usize)
  (output : Array (Array Std.U32 256#usize) 6#usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => shows.apply_loop1.body output iter1 out1)
    (iter, out)

/-- [gyre_helped::shows::apply]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.apply
  (a : mldsa.ring.Matrix) (v : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let input := Array.repeat 5#usize a1
  let input1 ←
    shows.apply_loop0 { start := 0#usize, «end» := 1280#usize } v input
  let a2 := Array.repeat 256#usize 0#u32
  let output := Array.repeat 6#usize a2
  let s ← lift (Array.to_slice input1)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut output)
  let s2 ← mldsa.ring.Matrix.times a s s1
  let out := alloc.vec.Vec.with_capacity Std.U32 1536#usize
  let output1 := to_slice_mut_back s2
  let out1 ←
    shows.apply_loop1 { start := 0#usize, «end» := 1536#usize } output1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) input1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) output1
  ok out1

/-- [gyre_helped::shows::{impl core::ops::drop::Drop for gyre_helped::shows::Fresh}::drop]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Fresh.Insts.CoreOpsDropDrop.drop
  (self : shows.Fresh) : Result shows.Fresh := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.values
  ok { self with values := v }

/-- [gyre_helped::shows::{gyre_helped::shows::Fresh}::of]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Fresh.of (values : alloc.vec.Vec Std.U32) : Result shows.Fresh := do
  ok { values, next := 0#usize }

/-- [gyre_helped::shows::{gyre_helped::shows::View}::of]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.View.of (row : alloc.vec.Vec Std.U32) : Result shows.View := do
  ok { row }

/-- [gyre_helped::shows::{gyre_helped::shows::Out}::point]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Out.point (self : shows.Out) : Result Std.U32 := do
  match self with
  | shows.Out.Kept p => ok p
  | shows.Out.Opened _ p => ok p

/-- [gyre_helped::shows::{impl core::ops::drop::Drop for gyre_helped::shows::Out}::drop]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Out.Insts.CoreOpsDropDrop.drop
  (self : shows.Out) : Result shows.Out := do
  match self with
  | shows.Out.Kept point =>
    let point1 ←
      zeroize.Zeroize.Blanket.zeroize U32.Insts.ZeroizeDefaultIsZeroes point
    ok (shows.Out.Kept point1)
  | shows.Out.Opened v point =>
    let point1 ←
      zeroize.Zeroize.Blanket.zeroize U32.Insts.ZeroizeDefaultIsZeroes point
    ok (shows.Out.Opened v point1)

/-- [gyre_helped::shows::{impl core::cmp::PartialEq<gyre_helped::shows::Kind> for gyre_helped::shows::Kind}::eq]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : shows.Kind) (other : shows.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [gyre_helped::shows::{gyre_helped::shows::Fresh}::taken]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Fresh.taken (self : shows.Fresh) : Result Std.Usize := do
  ok self.next

/-- [gyre_helped::shows::{gyre_helped::shows::Out}::lanes]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Out.lanes (self : shows.Out) : Result (alloc.vec.Vec Std.U32) := do
  match self with
  | shows.Out.Kept _ => ok (alloc.vec.Vec.new Std.U32)
  | shows.Out.Opened l _ => alloc.vec.CloneVec.clone core.clone.CloneU32 l

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::take]: loop body 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.take_loop.body
  {P : Type} (ProgramInst : shows.Program P) (v : alloc.vec.Vec Std.Usize)
  (outs : Slice shows.Out) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec P) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec P) ×
    Std.Usize) (alloc.vec.Vec P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let v2 ←
      if n > 0#usize
      then
        do
        let (t, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice P) v1
            i
        let i1 ← «at» + n
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice shows.Out) outs
            { start := «at», «end» := i1 }
        let t1 ← ProgramInst.take t s
        ok (index_mut_back t1)
      else ok v1
    let at1 ← «at» + n
    ok (cont (iter1, v2, at1))

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::take]: loop 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.take_loop
  {P : Type} (ProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec P)
  (v1 : alloc.vec.Vec Std.Usize) (outs : Slice shows.Out) («at» : Std.Usize) :
  Result (alloc.vec.Vec P)
  := do
  loop
    (fun (iter1, v2, at1) =>
      shows.Many.Insts.Gyre_helpedShowsProgram.take_loop.body ProgramInst v1
      outs iter1 v2 at1)
    (iter, v, «at»)

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::take]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.take
  {P : Type} (ProgramInst : shows.Program P) (self : shows.Many P)
  (outs : Slice shows.Out) :
  Result (shows.Many P)
  := do
  let i := alloc.vec.Vec.len self.parts
  let v ←
    shows.Many.Insts.Gyre_helpedShowsProgram.take_loop ProgramInst
      { start := 0#usize, «end» := i } self.parts self.counts outs 0#usize
  ok { self with parts := v }

/-- [gyre_helped::shows::move_onto]: loop body 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.shows.move_onto_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec shows.Show)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    shows.Show) × (alloc.vec.Vec shows.Show)) (alloc.vec.Vec shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        shows.Show) shows1 i
    let (pairs, v) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Std.U32 ×
        Std.U32)) s.pairs
    let shows2 := index_mut_back { s with pairs := v }
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice shows.Show)
        shows2 i
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice shows.Show)
        shows2 i
    let out1 ← alloc.vec.Vec.push out { s1 with pairs, kind := s2.kind }
    ok (cont (iter1, out1, shows2))

/-- [gyre_helped::shows::move_onto]: loop 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop]
def _root_.gyre_helped.shows.move_onto_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec shows.Show)
  (shows1 : alloc.vec.Vec shows.Show) :
  Result (alloc.vec.Vec shows.Show)
  := do
  loop
    (fun (iter1, out1, shows2) => shows.move_onto_loop.body iter1 out1 shows2)
    (iter, out, shows1)

/-- [gyre_helped::shows::move_onto]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.move_onto
  (out : alloc.vec.Vec shows.Show) (shows1 : alloc.vec.Vec shows.Show) :
  Result (alloc.vec.Vec shows.Show)
  := do
  let i := alloc.vec.Vec.len shows1
  shows.move_onto_loop { start := 0#usize, «end» := i } out shows1

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::ask]: loop body 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop0.body
  {P : Type} (ProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec P)
  (v1 : alloc.vec.Vec Std.Usize) (fresh : shows.Fresh)
  (asked : alloc.vec.Vec (alloc.vec.Vec shows.Show)) (total : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec P) ×
    (alloc.vec.Vec Std.Usize) × shows.Fresh × (alloc.vec.Vec (alloc.vec.Vec
    shows.Show)) × Std.Usize) ((alloc.vec.Vec P) × (alloc.vec.Vec Std.Usize) ×
    shows.Fresh × (alloc.vec.Vec (alloc.vec.Vec shows.Show)) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, fresh, asked, total))
  | some i =>
    let (t, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice P) v i
    let (shows1, t1, fresh1) ← ProgramInst.ask t fresh
    let i1 := alloc.vec.Vec.len shows1
    let v2 ← alloc.vec.Vec.push v1 i1
    let i2 := alloc.vec.Vec.len shows1
    let total1 ← total + i2
    let asked1 ← alloc.vec.Vec.push asked shows1
    let v3 := index_mut_back t1
    ok (cont (iter1, v3, v2, fresh1, asked1, total1))

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::ask]: loop 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop0
  {P : Type} (ProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec P)
  (v1 : alloc.vec.Vec Std.Usize) (fresh : shows.Fresh)
  (asked : alloc.vec.Vec (alloc.vec.Vec shows.Show)) (total : Std.Usize) :
  Result ((alloc.vec.Vec P) × (alloc.vec.Vec Std.Usize) × shows.Fresh ×
    (alloc.vec.Vec (alloc.vec.Vec shows.Show)) × Std.Usize)
  := do
  loop
    (fun (iter1, v2, v3, fresh1, asked1, total1) =>
      shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop0.body ProgramInst iter1
      v2 v3 fresh1 asked1 total1)
    (iter, v, v1, fresh, asked, total)

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::ask]: loop body 1:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (asked : alloc.vec.Vec (alloc.vec.Vec shows.Show))
  (out : alloc.vec.Vec shows.Show) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec shows.Show)) × (alloc.vec.Vec shows.Show)) (alloc.vec.Vec
    shows.Show))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec shows.Show)) asked i
    let (v1, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault shows.Show) v
    let out1 ← shows.move_onto out v1
    let asked1 := index_mut_back v2
    ok (cont (iter1, asked1, out1))

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::ask]: loop 1:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop1
  (iter : core.ops.range.Range Std.Usize)
  (asked : alloc.vec.Vec (alloc.vec.Vec shows.Show))
  (out : alloc.vec.Vec shows.Show) :
  Result (alloc.vec.Vec shows.Show)
  := do
  loop
    (fun (iter1, asked1, out1) =>
      shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop1.body iter1 asked1
      out1)
    (iter, asked, out)

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::ask]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.ask
  {P : Type} (ProgramInst : shows.Program P) (self : shows.Many P)
  (fresh : shows.Fresh) :
  Result ((alloc.vec.Vec shows.Show) × (shows.Many P) × shows.Fresh)
  := do
  let i := alloc.vec.Vec.len self.parts
  let asked := alloc.vec.Vec.with_capacity (alloc.vec.Vec shows.Show) i
  let i1 := alloc.vec.Vec.len self.parts
  let v := alloc.vec.Vec.with_capacity Std.Usize i1
  let i2 := alloc.vec.Vec.len self.parts
  let (v1, v2, fresh1, asked1, total) ←
    shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop0 ProgramInst
      { start := 0#usize, «end» := i2 } self.parts v fresh asked 0#usize
  let out := alloc.vec.Vec.with_capacity shows.Show total
  let i3 := alloc.vec.Vec.len asked1
  let out1 ←
    shows.Many.Insts.Gyre_helpedShowsProgram.ask_loop1
      { start := 0#usize, «end» := i3 } asked1 out
  ok (out1, { parts := v1, counts := v2 }, fresh1)

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::shows]: loop body 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.shows_loop.body
  {P : Type} (ProgramInst : shows.Program P) (v : alloc.vec.Vec P)
  (iter : core.ops.range.Range Std.Usize) (n : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize)) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice P) v i
    let s ← ProgramInst.shows t
    let i1 ← Array.index_usize s 0#usize
    let i2 ← Array.index_usize n 0#usize
    let i3 ← i2 + i1
    let n1 ← Array.update n 0#usize i3
    let i4 ← Array.index_usize s 1#usize
    let i5 ← Array.index_usize n1 1#usize
    let i6 ← i5 + i4
    let a ← Array.update n1 1#usize i6
    ok (cont (iter1, a))

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::shows]: loop 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.shows_loop
  {P : Type} (ProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec P)
  (n : Array Std.Usize 2#usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, n1) =>
      shows.Many.Insts.Gyre_helpedShowsProgram.shows_loop.body ProgramInst v
      iter1 n1)
    (iter, n)

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::shows]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.shows
  {P : Type} (ProgramInst : shows.Program P) (self : shows.Many P) :
  Result (Array Std.Usize 2#usize)
  := do
  let n := Array.repeat 2#usize 0#usize
  let i := alloc.vec.Vec.len self.parts
  shows.Many.Insts.Gyre_helpedShowsProgram.shows_loop ProgramInst
    { start := 0#usize, «end» := i } self.parts n

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::fresh]: loop body 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.fresh_loop.body
  {P : Type} (ProgramInst : shows.Program P) (v : alloc.vec.Vec P)
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done n)
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice P) v i
    let i1 ← ProgramInst.fresh t
    let n1 ← n + i1
    ok (cont (iter1, n1))

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::fresh]: loop 0:
    Source: 'gyre-helped/src/shows.rs' -/
@[rust_loop]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.fresh_loop
  {P : Type} (ProgramInst : shows.Program P)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec P) (n : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (iter1, n1) =>
      shows.Many.Insts.Gyre_helpedShowsProgram.fresh_loop.body ProgramInst v
      iter1 n1)
    (iter, n)

/-- [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}::fresh]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram.fresh
  {P : Type} (ProgramInst : shows.Program P) (self : shows.Many P) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len self.parts
  shows.Many.Insts.Gyre_helpedShowsProgram.fresh_loop ProgramInst
    { start := 0#usize, «end» := i } self.parts 0#usize

/-- Trait implementation: [gyre_helped::shows::{impl gyre_helped::shows::Program for gyre_helped::shows::Many<P>}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Many.Insts.Gyre_helpedShowsProgram {P : Type} (ProgramInst :
  shows.Program P) : shows.Program (shows.Many P) := {
  fresh := shows.Many.Insts.Gyre_helpedShowsProgram.fresh ProgramInst
  shows := shows.Many.Insts.Gyre_helpedShowsProgram.shows ProgramInst
  ask := shows.Many.Insts.Gyre_helpedShowsProgram.ask ProgramInst
  take := shows.Many.Insts.Gyre_helpedShowsProgram.take ProgramInst
}

/-- [gyre_helped::shows::{gyre_helped::shows::Many<P>}::of]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Many.of
  {P : Type} (ProgramInst : shows.Program P) (parts : alloc.vec.Vec P) :
  Result (shows.Many P)
  := do
  ok { parts, counts := (alloc.vec.Vec.new Std.Usize) }

/-- [gyre_helped::shows::{impl core::clone::Clone for gyre_helped::shows::Kind}::clone]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Kind.Insts.CoreCloneClone.clone
  (self : shows.Kind) : Result shows.Kind := do
  ok self

/-- Trait implementation: [gyre_helped::shows::{impl core::clone::Clone for gyre_helped::shows::Kind}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Kind.Insts.CoreCloneClone : core.clone.Clone shows.Kind := {
  clone := shows.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::shows::{impl core::marker::Copy for gyre_helped::shows::Kind}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Kind.Insts.CoreMarkerCopy : core.marker.Copy shows.Kind := {
  cloneInst := shows.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::shows::{impl core::marker::StructuralPartialEq for gyre_helped::shows::Kind}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq shows.Kind := {
}

/-- Trait implementation: [gyre_helped::shows::{impl core::cmp::PartialEq<gyre_helped::shows::Kind> for gyre_helped::shows::Kind}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
impl_def shows.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq shows.Kind
  shows.Kind := {
  eq := shows.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    shows.Kind.Insts.CoreCmpPartialEqKind
}

/-- [gyre_helped::shows::{impl core::cmp::Eq for gyre_helped::shows::Kind}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : shows.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::shows::{impl core::cmp::Eq for gyre_helped::shows::Kind}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Kind.Insts.CoreCmpEq : core.cmp.Eq shows.Kind := {
  partialEqInst := shows.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := shows.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::shows::{impl core::fmt::Debug for gyre_helped::shows::Kind}::fmt]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Kind.Insts.CoreFmtDebug.fmt
  (self : shows.Kind) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | shows.Kind.Open => core.fmt.Formatter.write_str f (Rust.toStr "Open")
  | shows.Kind.Keep => core.fmt.Formatter.write_str f (Rust.toStr "Keep")

/-- Trait implementation: [gyre_helped::shows::{impl core::fmt::Debug for gyre_helped::shows::Kind}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Kind.Insts.CoreFmtDebug : core.fmt.Debug shows.Kind := {
  fmt := shows.Kind.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [gyre_helped::shows::{impl core::ops::drop::Drop for gyre_helped::shows::Show}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Show.Insts.CoreOpsDropDrop : core.ops.drop.Drop shows.Show := {
  drop := shows.Show.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::shows::{impl core::clone::Clone for gyre_helped::shows::Out}::clone]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Out.Insts.CoreCloneClone.clone
  (self : shows.Out) : Result shows.Out := do
  match self with
  | shows.Out.Kept __self_0 =>
    let i ← lift (core.clone.impls.CloneU32.clone __self_0)
    ok (shows.Out.Kept i)
  | shows.Out.Opened __self_0 __self_1 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 __self_0
    let i ← lift (core.clone.impls.CloneU32.clone __self_1)
    ok (shows.Out.Opened v i)

/-- Trait implementation: [gyre_helped::shows::{impl core::clone::Clone for gyre_helped::shows::Out}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Out.Insts.CoreCloneClone : core.clone.Clone shows.Out := {
  clone := shows.Out.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::shows::{impl core::marker::StructuralPartialEq for gyre_helped::shows::Out}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Out.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq shows.Out := {
}

/-- [gyre_helped::shows::{impl core::cmp::PartialEq<gyre_helped::shows::Out> for gyre_helped::shows::Out}::eq]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Out.Insts.CoreCmpPartialEqOut.eq
  (self : shows.Out) (other : shows.Out) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | shows.Out.Kept __self_0 =>
      match other with
      | shows.Out.Kept __arg1_0 =>
        lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
      | shows.Out.Opened _ _ => fail panic
    | shows.Out.Opened __self_0 __self_1 =>
      match other with
      | shows.Out.Kept _ => fail panic
      | shows.Out.Opened __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqU32.eq __self_1 __arg1_1)
        if b
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 __self_0
            __arg1_0
        else ok false
  else ok false

/-- Trait implementation: [gyre_helped::shows::{impl core::cmp::PartialEq<gyre_helped::shows::Out> for gyre_helped::shows::Out}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
impl_def shows.Out.Insts.CoreCmpPartialEqOut : core.cmp.PartialEq shows.Out
  shows.Out := {
  eq := shows.Out.Insts.CoreCmpPartialEqOut.eq
  ne := core.cmp.PartialEq.ne.trait_default shows.Out.Insts.CoreCmpPartialEqOut
}

/-- [gyre_helped::shows::{impl core::cmp::Eq for gyre_helped::shows::Out}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.Out.Insts.CoreCmpEq.assert_fields_are_eq
  (self : shows.Out) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::shows::{impl core::cmp::Eq for gyre_helped::shows::Out}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Out.Insts.CoreCmpEq : core.cmp.Eq shows.Out := {
  partialEqInst := shows.Out.Insts.CoreCmpPartialEqOut
  assert_fields_are_eq := shows.Out.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [gyre_helped::shows::{impl core::ops::drop::Drop for gyre_helped::shows::Out}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Out.Insts.CoreOpsDropDrop : core.ops.drop.Drop shows.Out := {
  drop := shows.Out.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::shows::{impl core::clone::Clone for gyre_helped::shows::View}::clone]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped.shows.View.Insts.CoreCloneClone.clone
  (self : shows.View) : Result shows.View := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.row
  ok { row := v }

/-- Trait implementation: [gyre_helped::shows::{impl core::clone::Clone for gyre_helped::shows::View}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.View.Insts.CoreCloneClone : core.clone.Clone shows.View := {
  clone := shows.View.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::shows::{impl core::ops::drop::Drop for gyre_helped::shows::Fresh}]
    Source: 'gyre-helped/src/shows.rs' -/
@[reducible]
def _root_.gyre_helped.shows.Fresh.Insts.CoreOpsDropDrop : core.ops.drop.Drop shows.Fresh := {
  drop := shows.Fresh.Insts.CoreOpsDropDrop.drop
}

end gyre_helped
