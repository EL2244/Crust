-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
import Rust.Nunatak.Funs.Field
import Rust.Nunatak.Funs.Lib
import Rust.Nunatak.Funs.Params
import Rust.Nunatak.Funs.Proof
import Rust.Nunatak.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::keygen::S1_LEN]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.S1_LEN : Result Std.Usize := params.L * 256#usize

/-- [nunatak::keygen::S2_LEN]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.S2_LEN : Result Std.Usize := params.K * 256#usize

/-- [nunatak::keygen::COEFFS]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.COEFFS : Result Std.Usize := do
  let i ← keygen.S1_LEN
  let i1 ← keygen.S2_LEN
  i + i1

/-- [nunatak::keygen::DIGITS]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.DIGITS : Result Std.Usize := do let i ← keygen.COEFFS
                                                          2#usize * i

/-- [nunatak::keygen::DEALT]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.DEALT : Result Std.Usize := do let i ← keygen.DIGITS
                                                         2#usize * i

/-- [nunatak::keygen::NONCE]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.nunatak.keygen.NONCE : Std.Usize := 32#usize

/-- [nunatak::keygen::PACKED]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.nunatak.keygen.PACKED : Std.Usize := 736#usize

/-- [nunatak::keygen::DIGEST]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.nunatak.keygen.DIGEST : Std.Usize := 64#usize

/-- [nunatak::keygen::CHAIN]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.CHAIN : Result Std.Usize := do
  let i ← params.LEVELS + 1#usize
  i * keygen.DIGEST

/-- [nunatak::keygen::COINS]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.COINS : Result Std.Usize := do
  let i ← keygen.CHAIN
  let i1 ← i + 32#usize
  let i2 ← field.Fq11.Insts.NunatakFieldFieldU32.BYTES
  let i3 ← params.LEVELS * i2
  i1 + i3

/-- [nunatak::keygen::FINAL]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.FINAL : Result Std.Usize := do
  let i ← field.Fq11.Insts.NunatakFieldFieldU32.BYTES
  3#usize * i

/-- [nunatak::keygen::TAG]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.nunatak.keygen.TAG : Std.Usize := 32#usize

/-- [nunatak::keygen::ECHO]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.nunatak.keygen.ECHO : Std.Usize := 64#usize

/-- [nunatak::keygen::SEAL]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.nunatak.keygen.SEAL : Std.Usize := 64#usize

/-- [nunatak::keygen::HELD]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.nunatak.keygen.HELD : Std.Usize := 64#usize

/-- [nunatak::keygen::RUN]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.nunatak.keygen.RUN : Std.Usize := 64#usize

/-- [nunatak::keygen::HEAD]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.HEAD : Result Std.Usize := 21#usize + keygen.RUN

/-- [nunatak::keygen::{impl core::clone::Clone for nunatak::keygen::Job}::clone]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Job.Insts.CoreCloneClone.clone
  (self : keygen.Job) : Result keygen.Job := do
  ok self

/-- Trait implementation: [nunatak::keygen::{impl core::clone::Clone for nunatak::keygen::Job}]
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.Job.Insts.CoreCloneClone : core.clone.Clone keygen.Job := {
  clone := keygen.Job.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak::keygen::{impl core::marker::Copy for nunatak::keygen::Job}]
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.Job.Insts.CoreMarkerCopy : core.marker.Copy keygen.Job := {
  cloneInst := keygen.Job.Insts.CoreCloneClone
}

/-- [nunatak::keygen::{impl core::fmt::Debug for nunatak::keygen::Job}::fmt]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Job.Insts.CoreFmtDebug.fmt
  (self : keygen.Job) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | keygen.Job.Generate __self_0 =>
    let __self_01 :=
      Dyn.mk _ (core.fmt.DebugShared Roles.Insts.CoreFmtDebug) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Generate") __self_01
  | keygen.Job.Import => core.fmt.Formatter.write_str f (Rust.toStr "Import")

/-- Trait implementation: [nunatak::keygen::{impl core::fmt::Debug for nunatak::keygen::Job}]
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.Job.Insts.CoreFmtDebug : core.fmt.Debug keygen.Job := {
  fmt := keygen.Job.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nunatak::keygen::{impl core::marker::StructuralPartialEq for nunatak::keygen::Job}]
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.Job.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keygen.Job := {
}

/-- [nunatak::keygen::{impl core::cmp::PartialEq<nunatak::keygen::Job> for nunatak::keygen::Job}::eq]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Job.Insts.CoreCmpPartialEqJob.eq
  (self : keygen.Job) (other : keygen.Job) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | keygen.Job.Generate __self_0 =>
      match other with
      | keygen.Job.Generate __arg1_0 =>
        Roles.Insts.CoreCmpPartialEqRoles.eq __self_0 __arg1_0
      | keygen.Job.Import => ok true
    | keygen.Job.Import => ok true
  else ok false

/-- Trait implementation: [nunatak::keygen::{impl core::cmp::PartialEq<nunatak::keygen::Job> for nunatak::keygen::Job}]
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
impl_def keygen.Job.Insts.CoreCmpPartialEqJob : core.cmp.PartialEq keygen.Job
  keygen.Job := {
  eq := keygen.Job.Insts.CoreCmpPartialEqJob.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keygen.Job.Insts.CoreCmpPartialEqJob
}

/-- [nunatak::keygen::{impl core::cmp::Eq for nunatak::keygen::Job}::assert_fields_are_eq]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Job.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keygen.Job) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::keygen::{impl core::cmp::Eq for nunatak::keygen::Job}]
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.Job.Insts.CoreCmpEq : core.cmp.Eq keygen.Job := {
  partialEqInst := keygen.Job.Insts.CoreCmpPartialEqJob
  assert_fields_are_eq := keygen.Job.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Share}::drop]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Share.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 3#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 3#usize) × (Array (alloc.vec.Vec Std.U32) 3#usize)) ((Array
    (alloc.vec.Vec Std.U32) 3#usize) × (Array (alloc.vec.Vec Std.U32)
    3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1))
  | some i =>
    let (v, index_mut_back) ← Array.index_mut_usize a i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let (v2, index_mut_back1) ← Array.index_mut_usize a1 i
    let v3 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v2
    let a2 := index_mut_back1 v3
    let a3 := index_mut_back v1
    ok (cont (iter1, a3, a2))

/-- [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Share}::drop]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Share.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 3#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 3#usize) :
  Result ((Array (alloc.vec.Vec Std.U32) 3#usize) × (Array (alloc.vec.Vec
    Std.U32) 3#usize))
  := do
  loop
    (fun (iter1, a2, a3) => keygen.Share.Insts.CoreOpsDropDrop.drop_loop.body
      iter1 a2 a3)
    (iter, a, a1)

/-- [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Share}::drop]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Share.Insts.CoreOpsDropDrop.drop
  (self : keygen.Share) : Result keygen.Share := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.salts
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seal
  let (a3, a4) ←
    keygen.Share.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := 3#usize } self.s1 self.s2
  ok { self with keys := a, s1 := a3, s2 := a4, salts := a1, «seal» := a2 }

/-- Trait implementation: [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Share}]
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.Share.Insts.CoreOpsDropDrop : core.ops.drop.Drop keygen.Share := {
  drop := keygen.Share.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Keygen}::drop]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 3#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 3#usize) × (Array (alloc.vec.Vec Std.U32) 3#usize)) ((Array
    (alloc.vec.Vec Std.U32) 3#usize) × (Array (alloc.vec.Vec Std.U32)
    3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1))
  | some i =>
    let (v, index_mut_back) ← Array.index_mut_usize a i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let (v2, index_mut_back1) ← Array.index_mut_usize a1 i
    let v3 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v2
    let a2 := index_mut_back1 v3
    let a3 := index_mut_back v1
    ok (cont (iter1, a3, a2))

/-- [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Keygen}::drop]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 3#usize)
  (a1 : Array (alloc.vec.Vec Std.U32) 3#usize) :
  Result ((Array (alloc.vec.Vec Std.U32) 3#usize) × (Array (alloc.vec.Vec
    Std.U32) 3#usize))
  := do
  loop
    (fun (iter1, a2, a3) => keygen.Keygen.Insts.CoreOpsDropDrop.drop_loop.body
      iter1 a2 a3)
    (iter, a, a1)

/-- [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Keygen}::drop]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.Insts.CoreOpsDropDrop.drop
  (self : keygen.Keygen) : Result keygen.Keygen := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.keys
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.held
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket field.Fq11.Insts.ZeroizeDefaultIsZeroes))
      self.work.finals
  let a4 ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.work.chains
  let a5 ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.work.early
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.t
  let (a6, a7) ←
    keygen.Keygen.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := 3#usize } self.pieces self.work.digits
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.work.dealt1
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.work.dealt2
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.work.d1
  ok
    {
      self
        with
        own := a,
        held := a2,
        keys := a1,
        pieces := a6,
        work :=
          {
            digits := a7,
            dealt1 := v1,
            dealt2 := v2,
            d1 := v3,
            finals := a3,
            chains := a4,
            early := a5
          },
        t := v
    }

/-- Trait implementation: [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Keygen}]
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.Keygen.Insts.CoreOpsDropDrop : core.ops.drop.Drop keygen.Keygen := {
  drop := keygen.Keygen.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Messages}::drop]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Messages.Insts.CoreOpsDropDrop.drop
  (self : keygen.Messages) : Result keygen.Messages := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.digests
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.levels
  ok { digests := v, levels := v1 }

/-- Trait implementation: [nunatak::keygen::{impl core::ops::drop::Drop for nunatak::keygen::Messages}]
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.Messages.Insts.CoreOpsDropDrop : core.ops.drop.Drop keygen.Messages
  := {
  drop := keygen.Messages.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::keygen::empty]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.empty : Result (Array (alloc.vec.Vec Std.U8) 3#usize) := do
  ok
    (Array.make 3#usize [
      alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new
      Std.U8
      ])

/-- [nunatak::keygen::last_step]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.last_step (job : keygen.Job) : Result Std.Usize := do
  match job with
  | keygen.Job.Generate _ => ok 9#usize
  | keygen.Job.Import => ok 4#usize

/-- [nunatak::keygen::packed]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.packed (count : Std.Usize) : Result Std.Usize := do
  let i ← count / 256#usize
  i * keygen.PACKED

/-- [nunatak::keygen::DEALT_BODY]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.DEALT_BODY : Result Std.Usize := do
  let i ← keygen.S2_LEN
  let i1 ← keygen.packed i
  let i2 ← params.PK_LEN + i1
  let i3 ← keygen.COEFFS
  let i4 ← keygen.packed i3
  let i5 ← 2#usize * i4
  i2 + i5

/-- [nunatak::keygen::DEALT_LEN]
    Source: 'nunatak/src/keygen.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.keygen.DEALT_LEN : Result Std.Usize := do
  let i ← keygen.DEALT_BODY
  i + keygen.DIGEST

/-- [nunatak::keygen::opened_t]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.opened_t
  («from» : Std.Usize) («to» : Std.Usize) : Result Std.Usize := do
  let i ← «to» + 1#usize
  let i1 ← i % 3#usize
  if «from» = i1
  then let i2 ← keygen.S2_LEN
       keygen.packed i2
  else ok keygen.TAG

/-- [nunatak::keygen::slots]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.slots (p : Std.Usize) : Result Std.Usize := do
  if p = 0#usize
  then let i ← keygen.DEALT
       let i1 ← 3#usize * i
       i1 / params.LANES
  else let i ← keygen.COEFFS
       let i1 ← 4#usize * i
       i1 / params.LANES

/-- [nunatak::keygen::level_sizes]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.level_sizes_loop.body
  (values : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sizes : Array Std.Usize 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    5#usize)) (Array Std.Usize 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sizes)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        values i
    let i2 ← field.Fq11.Insts.NunatakFieldFieldU32.BYTES
    let i3 ← i1 * i2
    let a ← Array.update sizes i i3
    ok (cont (iter1, a))

/-- [nunatak::keygen::level_sizes]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.level_sizes_loop
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.Usize)
  (sizes : Array Std.Usize 5#usize) :
  Result (Array Std.Usize 5#usize)
  := do
  loop
    (fun (iter1, sizes1) => keygen.level_sizes_loop.body values iter1 sizes1)
    (iter, sizes)

/-- [nunatak::keygen::level_sizes]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.level_sizes (p : Std.Usize) : Result (Array Std.Usize 5#usize) := do
  let i ← keygen.slots p
  let values ← proof.sent i
  let sizes := Array.repeat 5#usize 0#usize
  keygen.level_sizes_loop { start := 0#usize, «end» := params.LEVELS } values
    sizes

/-- [nunatak::keygen::levels_len]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.levels_len_loop.body
  (sizes : Array Std.Usize 5#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize sizes i
    let sum1 ← sum + i1
    ok (cont (iter1, sum1))

/-- [nunatak::keygen::levels_len]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.levels_len_loop
  (iter : core.ops.range.Range Std.Usize) (sizes : Array Std.Usize 5#usize)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => keygen.levels_len_loop.body sizes iter1 sum1)
    (iter, sum)

/-- [nunatak::keygen::levels_len]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.levels_len (p : Std.Usize) : Result Std.Usize := do
  let sizes ← keygen.level_sizes p
  keygen.levels_len_loop { start := 0#usize, «end» := params.LEVELS } sizes
    0#usize

/-- [nunatak::keygen::generated]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.generated
  (roles : Roles) (step : Std.Usize) («from» : Std.Usize) («to» : Std.Usize) :
  Result Std.Usize
  := do
  match step.val with
  | 2 =>
    if «from» = roles.dealer
    then
      if «to» = roles.second
      then
        let i ← keygen.DEALT
        let i1 ← keygen.packed i
        let i2 ← keygen.levels_len 0#usize
        i1 + i2
      else
        if «from» = roles.first
        then
          if «to» = roles.second
          then
            let i ← keygen.COEFFS
            let i1 ← keygen.packed i
            let i2 ← keygen.HELD + i1
            let i3 ← keygen.levels_len 1#usize
            i2 + i3
          else if «from» != roles.second
               then keygen.CHAIN
               else ok 0#usize
        else if «from» != roles.second
             then keygen.CHAIN
             else ok 0#usize
    else
      if «from» = roles.first
      then
        if «to» = roles.second
        then
          let i ← keygen.COEFFS
          let i1 ← keygen.packed i
          let i2 ← keygen.HELD + i1
          let i3 ← keygen.levels_len 1#usize
          i2 + i3
        else if «from» != roles.second
             then keygen.CHAIN
             else ok 0#usize
      else if «from» != roles.second
           then keygen.CHAIN
           else ok 0#usize
  | 3 =>
    if «from» = roles.second
    then
      if «to» = roles.dealer
      then let i ← keygen.CHAIN
           let i1 ← keygen.FINAL
           i + i1
      else
        if «from» = roles.second
        then
          let i ← keygen.COEFFS
          let i1 ← keygen.packed i
          let i2 ← keygen.HELD + i1
          let i3 ← keygen.levels_len 2#usize
          let i4 ← i2 + i3
          let i5 ← keygen.FINAL
          i4 + i5
        else if «to» = roles.second
             then keygen.FINAL
             else ok 0#usize
    else
      if «from» = roles.second
      then
        let i ← keygen.COEFFS
        let i1 ← keygen.packed i
        let i2 ← keygen.HELD + i1
        let i3 ← keygen.levels_len 2#usize
        let i4 ← i2 + i3
        let i5 ← keygen.FINAL
        i4 + i5
      else if «to» = roles.second
           then keygen.FINAL
           else ok 0#usize
  | 4 =>
    if «from» != roles.second
    then if «to» != roles.second
         then keygen.FINAL
         else ok 0#usize
    else ok 0#usize
  | 5 => if «from» != roles.dealer
         then ok keygen.TAG
         else ok 0#usize
  | 6 =>
    if «from» = roles.dealer
    then let i ← keygen.opened_t «from» «to»
         keygen.TAG + i
    else ok 0#usize
  | 7 =>
    if «from» != roles.dealer
    then keygen.opened_t «from» «to»
    else ok 0#usize
  | 8 => keygen.ECHO + keygen.SEAL
  | _ => ok 0#usize

/-- [nunatak::keygen::body]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.body
  (job : keygen.Job) (step : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  :
  Result Std.Usize
  := do
  if «from» > 2#usize
  then ok 0#usize
  else
    if «to» > 2#usize
    then ok 0#usize
    else
      if «from» = «to»
      then ok 0#usize
      else
        match step.val with
        | 0 =>
          let i ← 2#usize - «from»
          let i1 ← ext.EK_LEN
          let i2 ← i * i1
          keygen.NONCE + i2
        | 1 => let i ← ext.CT_LEN
               «from» * i
        | 2 =>
          match job with
          | keygen.Job.Generate roles =>
            keygen.generated roles 2#usize «from» «to»
          | keygen.Job.Import => keygen.opened_t «from» «to»
        | 3 =>
          match job with
          | keygen.Job.Generate roles =>
            keygen.generated roles 3#usize «from» «to»
          | keygen.Job.Import => keygen.ECHO + keygen.SEAL
        | _ =>
          match job with
          | keygen.Job.Generate roles =>
            keygen.generated roles step «from» «to»
          | keygen.Job.Import => ok 0#usize

/-- [nunatak::keygen::length]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.length
  (job : keygen.Job) (step : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  :
  Result Std.Usize
  := do
  let n ← keygen.body job step «from» «to»
  if step >= 2#usize
  then if n > 0#usize
       then n + keygen.TAG
       else ok n
  else ok n

/-- [nunatak::keygen::outbound]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.outbound
  (job : keygen.Job) (step : Std.Usize) («from» : Std.Usize) :
  Result Std.Usize
  := do
  if «from» > 2#usize
  then ok 0#usize
  else
    if step < 2#usize
    then
      let i ← «from» + 1#usize
      let i1 ← i % 3#usize
      keygen.length job step «from» i1
    else
      let i ← keygen.length job step «from» 0#usize
      let i1 ← keygen.length job step «from» 1#usize
      let i2 ← i + i1
      let i3 ← keygen.length job step «from» 2#usize
      i2 + i3

/-- [nunatak::keygen::expected]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.expected
  (job : keygen.Job) (step : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  :
  Result Std.Usize
  := do
  if step = 0#usize
  then ok 0#usize
  else let i ← step - 1#usize
       keygen.length job i «from» «to»

/-- [nunatak::keygen::offset]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.offset_loop.body
  (job : keygen.Job) (step : Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some other =>
    let i ← keygen.length job step «from» other
    let at1 ← «at» + i
    ok (cont (iter1, at1))

/-- [nunatak::keygen::offset]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.offset_loop
  (iter : core.ops.range.Range Std.Usize) (job : keygen.Job) (step : Std.Usize)
  («from» : Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => keygen.offset_loop.body job step «from» iter1 at1)
    (iter, «at»)

/-- [nunatak::keygen::offset]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.offset
  (job : keygen.Job) (step : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  :
  Result Std.Usize
  := do
  if step < 2#usize
  then ok 0#usize
  else
    keygen.offset_loop { start := 0#usize, «end» := «to» } job step «from»
      0#usize

/-- [nunatak::keygen::relay]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.relay_loop0.body
  (job : keygen.Job) (step : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some «from» =>
    let v ← Slice.index_usize replies «from»
    let i := alloc.vec.Vec.len v
    let i1 ← keygen.outbound job step «from»
    ok (cont (iter1, ok1 && (i = i1)))

/-- [nunatak::keygen::relay]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.relay_loop0
  (iter : core.ops.range.Range Std.Usize) (job : keygen.Job) (step : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.relay_loop0.body job step replies iter1 ok2)
    (iter, ok1)

/-- [nunatak::keygen::relay]: loop body 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.relay_loop1_loop0.body
  (job : keygen.Job) (step : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («to» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (input : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some «from» =>
    let «at» ← keygen.offset job step «from» «to»
    let v ← Slice.index_usize replies «from»
    let i ← keygen.length job step «from» «to»
    let i1 ← «at» + i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i1 }
    let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
    ok (cont (iter1, input1))

/-- [nunatak::keygen::relay]: loop 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.relay_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (job : keygen.Job) (step : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) («to» : Std.Usize)
  (input : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, input1) => keygen.relay_loop1_loop0.body job step replies «to»
      iter1 input1)
    (iter, input)

/-- [nunatak::keygen::relay]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.relay_loop1.body
  (job : keygen.Job) (step : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (inputs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inputs)
  | some «to» =>
    let i ← step + 1#usize
    let i1 ← lift (UScalar.cast .U8 i)
    let input ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) i1
    let input1 ←
      keygen.relay_loop1_loop0 { start := 0#usize, «end» := 3#usize } job step
        replies «to» input
    let inputs1 ← alloc.vec.Vec.push inputs input1
    ok (cont (iter1, inputs1))

/-- [nunatak::keygen::relay]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.relay_loop1
  (iter : core.ops.range.Range Std.Usize) (job : keygen.Job) (step : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8))
  (inputs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, inputs1) => keygen.relay_loop1.body job step replies iter1
      inputs1)
    (iter, inputs)

/-- [nunatak::keygen::relay]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.relay
  (job : keygen.Job) (step : Std.Usize)
  (replies : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← keygen.last_step job
  if step >= i
  then ok (core.result.Result.Err Abort.Order)
  else
    let i1 := Slice.len replies
    if i1 != 3#usize
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let ok1 ←
        keygen.relay_loop0 { start := 0#usize, «end» := 3#usize } job step
          replies true
      if ok1
      then
        let inputs ←
          keygen.relay_loop1 { start := 0#usize, «end» := 3#usize } job step
            replies (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        ok (core.result.Result.Ok inputs)
      else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::keygen::parties]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.parties
  (roles : Roles) (p : Std.Usize) :
  Result (Std.Usize × Std.Usize × Std.Usize)
  := do
  match p.val with
  | 0 => ok (roles.dealer, roles.first, roles.second)
  | 1 => ok (roles.first, roles.dealer, roles.second)
  | _ => ok (roles.second, roles.dealer, roles.first)

/-- [nunatak::keygen::shape]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.shape_loop.body
  (each : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (products : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some _ =>
    let products1 ← alloc.vec.Vec.push products each
    ok (cont (iter1, products1))

/-- [nunatak::keygen::shape]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.shape_loop
  (iter : core.ops.range.Range Std.Usize) (products : alloc.vec.Vec Std.U32)
  (each : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, products1) => keygen.shape_loop.body each iter1 products1)
    (iter, products)

/-- [nunatak::keygen::shape]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.shape (p : Std.Usize) : Result proof.Shape := do
  let (count, each) ←
    if p = 0#usize
    then do
         let i ← keygen.DEALT
         let i1 ← i / params.LANES
         ok (i1, 3#u32)
    else do
         let i ← keygen.COEFFS
         let i1 ← i / params.LANES
         ok (i1, 4#u32)
  let products ←
    keygen.shape_loop { start := 0#usize, «end» := count } (alloc.vec.Vec.new
      Std.U32) each
  ok { products }

/-- [nunatak::keygen::mod3]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.mod3 (x : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_add x 1#u32)
  let i1 ← i >>> 2#i32
  let i2 ← lift (core.num.U32.wrapping_mul 3#u32 i1)
  ok (core.num.U32.wrapping_sub x i2)

/-- [nunatak::keygen::equal]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.equal (x : Std.U32) (y : Std.U32) : Result Std.U32 := do
  let d ← lift (x ^^^ y)
  let i ← core.num.U32.wrapping_neg d
  let i1 ← lift (d ||| i)
  let i2 ← i1 >>> 31#i32
  ok (1#u32 ^^^ i2)

/-- [nunatak::keygen::same]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (d : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let d1 ← lift (d ||| i3)
    ok (cont (iter1, d1))

/-- [nunatak::keygen::same]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (d : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, d1) => keygen.same_loop.body a b iter1 d1)
    (iter, d)

/-- [nunatak::keygen::same]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let d ← keygen.same_loop { start := 0#usize, «end» := i2 } a b 0#u8
    ok (d = 0#u8)

/-- [nunatak::keygen::coefficients]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.coefficients (xc : Std.U32) : Result (Array Std.U32 3#usize) := do
  let c1 ← keygen.equal xc 1#u32
  let c2 ← keygen.equal xc 2#u32
  let i ← lift (core.num.U32.wrapping_mul 3#u32 c2)
  let i1 ← mldsa.ring.sub 1#u32 i
  let i2 ← lift (core.num.U32.wrapping_add c1 c2)
  let i3 ← lift (core.num.U32.wrapping_mul 3#u32 i2)
  let i4 ← mldsa.ring.sub 2#u32 i3
  ok (Array.make 3#usize [ xc, i1, i4 ])

/-- [nunatak::keygen::negated]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.negated_loop.body
  (x : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← mldsa.ring.sub 0#u32 i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [nunatak::keygen::negated]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.negated_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.negated_loop.body x iter1 out1)
    (iter, out)

/-- [nunatak::keygen::negated]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.negated (x : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len x
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len x
  keygen.negated_loop { start := 0#usize, «end» := i1 } x out

/-- [nunatak::keygen::pack]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.pack_loop0_loop0.body
  (values : Slice Std.U32) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (poly : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done poly)
  | some j =>
    let i ← 256#usize * p
    let i1 ← i + j
    let i2 ← Slice.index_usize values i1
    let a ← Array.update poly j i2
    ok (cont (iter1, a))

/-- [nunatak::keygen::pack]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.pack_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (poly : Array Std.U32 256#usize) (p : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, poly1) => keygen.pack_loop0_loop0.body values p iter1 poly1)
    (iter, poly)

/-- [nunatak::keygen::pack]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.pack_loop0.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (poly : Array Std.U32 256#usize)
  (bytes : Array Std.U8 736#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U32 256#usize) × (Array Std.U8 736#usize))
    ((alloc.vec.Vec Std.U8) × (Array Std.U32 256#usize) × (Array Std.U8
    736#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, poly, bytes))
  | some p =>
    let poly1 ←
      keygen.pack_loop0_loop0 { start := 0#usize, «end» := 256#usize } values
        poly p
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let s1 ← mldsa.encode.pack poly1 23#u32 s 0#usize
    let bytes1 := to_slice_mut_back s1
    let s2 ← lift (Array.to_slice bytes1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    ok (cont (iter1, out1, poly1, bytes1))

/-- [nunatak::keygen::pack]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.pack_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) (poly : Array Std.U32 256#usize)
  (bytes : Array Std.U8 736#usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U32 256#usize) × (Array Std.U8
    736#usize))
  := do
  loop
    (fun (iter1, out1, poly1, bytes1) => keygen.pack_loop0.body values iter1
      out1 poly1 bytes1)
    (iter, out, poly, bytes)

/-- [nunatak::keygen::pack]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.pack
  (values : Slice Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let poly := Array.repeat 256#usize 0#u32
  let bytes := Array.repeat 736#usize 0#u8
  let i := Slice.len values
  let i1 ← i / 256#usize
  let (out1, poly1, bytes1) ←
    keygen.pack_loop0 { start := 0#usize, «end» := i1 } values out poly bytes
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) poly1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok out1

/-- [nunatak::keygen::unpack]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.unpack_loop0_loop0.body
  (poly : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (above : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) ((alloc.vec.Vec Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, above))
  | some j =>
    let i ← mldsa.ring.Q - 1#u32
    let i1 ← Array.index_usize poly j
    let i2 ← lift (core.num.U32.wrapping_sub i i1)
    let i3 ← i2 >>> 31#i32
    let above1 ← lift (above ||| i3)
    let i4 ← Array.index_usize poly j
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1, above1))

/-- [nunatak::keygen::unpack]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.unpack_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (above : Std.U32) (poly : Array Std.U32 256#usize) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, out1, above1) => keygen.unpack_loop0_loop0.body poly iter1
      out1 above1)
    (iter, out, above)

/-- [nunatak::keygen::unpack]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.unpack_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (above : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) ((alloc.vec.Vec Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, above))
  | some p =>
    let i ← keygen.PACKED * p
    let poly ← mldsa.encode.unpack bytes i 23#u32
    let (out1, above1) ←
      keygen.unpack_loop0_loop0 { start := 0#usize, «end» := 256#usize } out
        above poly
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) poly
    ok (cont (iter1, out1, above1))

/-- [nunatak::keygen::unpack]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.unpack_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec Std.U32) (above : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, out1, above1) => keygen.unpack_loop0.body bytes iter1 out1
      above1)
    (iter, out, above)

/-- [nunatak::keygen::unpack]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.unpack
  (bytes : Slice Std.U8) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let i := Slice.len bytes
  let i1 ← keygen.packed count
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let out := alloc.vec.Vec.with_capacity Std.U32 count
    let i2 ← count / 256#usize
    let (out1, above) ←
      keygen.unpack_loop0 { start := 0#usize, «end» := i2 } bytes out 0#u32
    let i3 ← ct.open core.marker.CopyU32 above
    if i3 = 0#u32
    then ok (core.result.Result.Ok out1)
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) out1
      ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::keygen::joined]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.joined
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b

/-- [nunatak::keygen::wipe]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.wipe_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U8) 3#usize)) (Array (alloc.vec.Vec Std.U8) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let (v, index_mut_back) ← Array.index_mut_usize parts i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) v
    let a := index_mut_back v1
    ok (cont (iter1, a))

/-- [nunatak::keygen::wipe]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.wipe_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (Array (alloc.vec.Vec Std.U8) 3#usize)
  := do
  loop
    (fun (iter1, parts1) => keygen.wipe_loop.body iter1 parts1)
    (iter, parts)

/-- [nunatak::keygen::wipe]:
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.wipe
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (Array (alloc.vec.Vec Std.U8) 3#usize)
  := do
  keygen.wipe_loop { start := 0#usize, «end» := 3#usize } parts

/-- [nunatak::keygen::signer]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.signer (job : keygen.Job) (party1 : Std.Usize) : Result Bool := do
  match job with
  | keygen.Job.Generate roles => ok (party1 != roles.dealer)
  | keygen.Job.Import => ok false

/-- [nunatak::keygen::carries_held]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.carries_held
  (job : keygen.Job) (step : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  :
  Result Bool
  := do
  match job with
  | keygen.Job.Generate roles =>
    if step = 2#usize
    then
      if «from» = roles.first
      then
        if «to» = roles.second
        then ok true
        else
          if step = 3#usize
          then
            if «from» = roles.second
            then ok («to» = roles.first)
            else ok false
          else ok false
      else
        if step = 3#usize
        then
          if «from» = roles.second
          then ok («to» = roles.first)
          else ok false
        else ok false
    else
      if step = 3#usize
      then if «from» = roles.second
           then ok («to» = roles.first)
           else ok false
      else ok false
  | keygen.Job.Import => ok false

/-- [nunatak::keygen::between]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.between
  («from» : Std.Usize) («to» : Std.Usize) (x : Std.Usize) (y : Std.Usize) :
  Result Bool
  := do
  if «from» = x
  then
    if «to» = y
    then ok true
    else if «from» = y
         then ok («to» = x)
         else ok false
  else if «from» = y
       then ok («to» = x)
       else ok false

/-- [nunatak::keygen::final_of]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.final_of
  (job : keygen.Job) (step : Std.Usize) («from» : Std.Usize) («to» : Std.Usize)
  :
  Result (Option Std.Usize)
  := do
  match job with
  | keygen.Job.Generate roles =>
    if step = 3#usize
    then
      let b ← keygen.between «from» «to» roles.first roles.second
      if b
      then ok (some 0#usize)
      else
        if step = 3#usize
        then
          let b1 ← keygen.between «from» «to» roles.dealer roles.second
          if b1
          then ok (some 1#usize)
          else
            if step = 4#usize
            then
              let b2 ← keygen.between «from» «to» roles.dealer roles.first
              if b2
              then ok (some 2#usize)
              else ok none
            else ok none
        else
          if step = 4#usize
          then
            let b1 ← keygen.between «from» «to» roles.dealer roles.first
            if b1
            then ok (some 2#usize)
            else ok none
          else ok none
    else
      if step = 3#usize
      then
        let b ← keygen.between «from» «to» roles.dealer roles.second
        if b
        then ok (some 1#usize)
        else
          if step = 4#usize
          then
            let b1 ← keygen.between «from» «to» roles.dealer roles.first
            if b1
            then ok (some 2#usize)
            else ok none
          else ok none
      else
        if step = 4#usize
        then
          let b ← keygen.between «from» «to» roles.dealer roles.first
          if b
          then ok (some 2#usize)
          else ok none
        else ok none
  | keygen.Job.Import => ok none

/-- [nunatak::keygen::this_round]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.this_round
  (step : Std.Usize) (incoming : Slice Std.U8) : Result Bool := do
  if step = 0#usize
  then core.slice.Slice.is_empty incoming
  else
    let b ← core.slice.Slice.is_empty incoming
    if b
    then ok false
    else
      let i ← Slice.index_usize incoming 0#usize
      let i1 ← lift (UScalar.cast .Usize i)
      ok (i1 = step)

/-- [nunatak::keygen::own]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.own
  (seed : Array Std.U8 32#usize) (label : Slice Std.U8) (number : Std.U32) :
  Result mldsa.keccak.Stream
  := do
  let a := Array.repeat 64#usize 0#u8
  hash.stream seed a label number

/-- [nunatak::keygen::own_seed]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.own_seed_loop.body
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fields)
  | some k =>
    let v ← Array.index_usize keys k
    let i := alloc.vec.Vec.len v
    let i1 ← lift (UScalar.cast .U64 i)
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let fields1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 fields s
    let v1 ← Array.index_usize keys k
    let s1 := alloc.vec.Vec.deref v1
    let fields2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 fields1 s1
    ok (cont (iter1, fields2))

/-- [nunatak::keygen::own_seed]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.own_seed_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) (fields : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, fields1) => keygen.own_seed_loop.body keys iter1 fields1)
    (iter, fields)

/-- [nunatak::keygen::own_seed]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.own_seed
  (roles : Std.U8) (party1 : Std.Usize)
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) (seed : Array Std.U8 32#usize)
  (identity : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let v ← Array.index_usize keys 0#usize
  let i := alloc.vec.Vec.len v
  let i1 ← 96#usize + i
  let v1 ← Array.index_usize keys 1#usize
  let i2 := alloc.vec.Vec.len v1
  let i3 ← i1 + i2
  let v2 ← Array.index_usize keys 2#usize
  let i4 := alloc.vec.Vec.len v2
  let i5 ← i3 + i4
  let fields := alloc.vec.Vec.with_capacity Std.U8 i5
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 105#u8, 100#u8, 101#u8,
        110#u8, 116#u8, 105#u8, 116#u8, 121#u8
        ]))
  let fields1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 fields s
  let s1 ← lift (Array.to_slice seed)
  let fields2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 fields1 s1
  let fields3 ← alloc.vec.Vec.push fields2 roles
  let i6 ← lift (UScalar.cast .U8 party1)
  let fields4 ← alloc.vec.Vec.push fields3 i6
  let fields5 ←
    keygen.own_seed_loop { start := 0#usize, «end» := 3#usize } keys fields4
  let out := Array.repeat 32#usize 0#u8
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s3 := alloc.vec.Vec.deref fields5
  let a ← hash.digest identity s3
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := 32#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s4
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) fields5
  ok (to_slice_mut_back s5)

/-- [nunatak::keygen::pair_key]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.pair_key
  (secret : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let key := Array.repeat 32#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 112#u8, 97#u8, 105#u8,
        114#u8
        ]))
  let s1 ← hash.stream secret sid s 0#u32
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut key)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  ok (to_slice_mut_back s3)

/-- [nunatak::keygen::named_digest]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.named_digest
  (salt : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) (p : Std.Usize)
  (place : Std.Usize) (data : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len data
  let i1 ← 66#usize + i
  let named := alloc.vec.Vec.with_capacity Std.U8 i1
  let s ← lift (Array.to_slice sid)
  let named1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 named s
  let i2 ← lift (UScalar.cast .U8 p)
  let named2 ← alloc.vec.Vec.push named1 i2
  let i3 ← lift (UScalar.cast .U8 place)
  let named3 ← alloc.vec.Vec.push named2 i3
  let named4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 named3 data
  let s1 := alloc.vec.Vec.deref named4
  let out ← hash.digest salt s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) named4
  ok out

/-- [nunatak::keygen::start_chain]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.start_chain
  (sid : Array Std.U8 64#usize) (p : Std.Usize) (salt : Array Std.U8 32#usize)
  (statement : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← keygen.CHAIN
  let chain := alloc.vec.Vec.with_capacity Std.U8 i
  let a ← keygen.named_digest salt sid p 0#usize statement
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 chain s

/-- [nunatak::keygen::point]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.point_loop.body
  (sid : Array Std.U8 64#usize) (chain : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (input : alloc.vec.Vec Std.U8)
  (rho : field.Fq11) (bytes : Array Std.U8 33#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × field.Fq11 × (Array Std.U8 33#usize)) ((alloc.vec.Vec Std.U8) ×
    field.Fq11))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (input, rho))
  | some i =>
    let i1 ← keygen.DIGEST * i
    let i2 ← i + 1#usize
    let i3 ← keygen.DIGEST * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) chain { start := i1, «end» := i3 }
    let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
    let s1 := alloc.vec.Vec.deref input1
    let rho1 ← field.Fq11.Insts.NunatakFieldFieldU32.point sid s1
    let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let s3 ← field.Fq11.Insts.NunatakFieldFieldU32.to_bytes rho1 s2
    let bytes1 := to_slice_mut_back s3
    let s4 ← lift (Array.to_slice bytes1)
    let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s4
    ok (cont (iter1, input2, rho1, bytes1))

/-- [nunatak::keygen::point]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.point_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (chain : Slice Std.U8) (input : alloc.vec.Vec Std.U8) (rho : field.Fq11)
  (bytes : Array Std.U8 33#usize) :
  Result ((alloc.vec.Vec Std.U8) × field.Fq11)
  := do
  loop
    (fun (iter1, input1, rho1, bytes1) => keygen.point_loop.body sid chain
      iter1 input1 rho1 bytes1)
    (iter, input, rho, bytes)

/-- [nunatak::keygen::point]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.point
  (sid : Array Std.U8 64#usize) (chain : Slice Std.U8) :
  Result field.Fq11
  := do
  let i := Slice.len chain
  let count ← i / keygen.DIGEST
  let i1 ← keygen.COINS
  let input := alloc.vec.Vec.with_capacity Std.U8 i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) chain { «end» := keygen.DIGEST }
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) chain { «end» := keygen.DIGEST }
  let a ← hash.coin_head sid s1
  let s2 ← lift (Array.to_slice a)
  let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s2
  let rho ← field.Fq11.Insts.NunatakFieldFieldU32.zero
  let bytes := Array.repeat 33#usize 0#u8
  let (input3, rho1) ←
    keygen.point_loop { start := 1#usize, «end» := count } sid chain input2 rho
      bytes
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input3
  ok rho1

/-- [nunatak::keygen::coin]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.coin
  (sid : Array Std.U8 64#usize) (chain : Slice Std.U8) (level : Std.Usize) :
  Result (proof.Coin field.Fq11)
  := do
  if level = 0#usize
  then
    let first := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut first)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) chain
        { «end» := keygen.DIGEST }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let first1 := to_slice_mut_back s2
    ok (proof.Coin.Oracle sid first1)
  else let f ← keygen.point sid chain
       ok (proof.Coin.Point f)

/-- [nunatak::keygen::last_coin]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.last_coin
  (sid : Array Std.U8 64#usize) (chain : Slice Std.U8) :
  Result field.Fq11
  := do
  keygen.point sid chain

/-- [nunatak::keygen::bits_first]: loop body 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.bits_first_loop0_loop0_loop0.body
  (xa : Slice Std.U32) (d : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (u : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done u)
  | some i =>
    let i1 ← Slice.index_usize xa d
    let i2 ← keygen.equal i1 i
    let u1 ← alloc.vec.Vec.push u i2
    ok (cont (iter1, u1))

/-- [nunatak::keygen::bits_first]: loop 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.bits_first_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.U32) (xa : Slice Std.U32)
  (u : alloc.vec.Vec Std.U32) (d : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, u1) => keygen.bits_first_loop0_loop0_loop0.body xa d iter1 u1)
    (iter, u)

/-- [nunatak::keygen::bits_first]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.bits_first_loop0_loop0.body
  (xa : Slice Std.U32) (d : Std.Usize) (iter : core.ops.range.Range Std.I32)
  (u : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done u)
  | some _ =>
    let u1 ←
      keygen.bits_first_loop0_loop0_loop0 { start := 0#u32, «end» := 3#u32 } xa
        u d
    ok (cont (iter1, u1))

/-- [nunatak::keygen::bits_first]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.bits_first_loop0_loop0
  (iter : core.ops.range.Range Std.I32) (xa : Slice Std.U32)
  (u : alloc.vec.Vec Std.U32) (d : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, u1) => keygen.bits_first_loop0_loop0.body xa d iter1 u1)
    (iter, u)

/-- [nunatak::keygen::bits_first]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.bits_first_loop0.body
  (xa : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (u : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some d =>
    let u1 ←
      keygen.bits_first_loop0_loop0 { start := 0#i32, «end» := 2#i32 } xa u d
    ok (cont (iter1, u1))

/-- [nunatak::keygen::bits_first]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.bits_first_loop0
  (iter : core.ops.range.Range Std.Usize) (xa : Slice Std.U32)
  (u : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, u1) => keygen.bits_first_loop0.body xa iter1 u1)
    (iter, u)

/-- [nunatak::keygen::bits_first]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.bits_first
  (xa : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i ← keygen.DEALT
  let i1 ← 3#usize * i
  let u := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 ← keygen.DIGITS
  keygen.bits_first_loop0 { start := 0#usize, «end» := i2 } xa u

/-- [nunatak::keygen::bits_second]: loop body 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.bits_second_loop0_loop0_loop0.body
  (xb : Slice Std.U32) (d : Std.Usize) (bit : Std.U32)
  (iter : core.ops.range.Range Std.U32) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Slice.index_usize xb d
    let i2 ← bit + 3#u32
    let i3 ← i2 - i
    let i4 ← keygen.mod3 i3
    let i5 ← keygen.equal i1 i4
    let v1 ← alloc.vec.Vec.push v i5
    ok (cont (iter1, v1))

/-- [nunatak::keygen::bits_second]: loop 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.bits_second_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.U32) (xb : Slice Std.U32)
  (v : alloc.vec.Vec Std.U32) (d : Std.Usize) (bit : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => keygen.bits_second_loop0_loop0_loop0.body xb d bit
      iter1 v1)
    (iter, v)

/-- [nunatak::keygen::bits_second]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.bits_second_loop0_loop0.body
  (xb : Slice Std.U32) (d : Std.Usize) (iter : core.ops.range.Range Std.U32)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done v)
  | some bit =>
    let v1 ←
      keygen.bits_second_loop0_loop0_loop0 { start := 0#u32, «end» := 3#u32 }
        xb v d bit
    ok (cont (iter1, v1))

/-- [nunatak::keygen::bits_second]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.bits_second_loop0_loop0
  (iter : core.ops.range.Range Std.U32) (xb : Slice Std.U32)
  (v : alloc.vec.Vec Std.U32) (d : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => keygen.bits_second_loop0_loop0.body xb d iter1 v1)
    (iter, v)

/-- [nunatak::keygen::bits_second]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.bits_second_loop0.body
  (xb : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some d =>
    let v1 ←
      keygen.bits_second_loop0_loop0 { start := 1#u32, «end» := 3#u32 } xb v d
    ok (cont (iter1, v1))

/-- [nunatak::keygen::bits_second]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.bits_second_loop0
  (iter : core.ops.range.Range Std.Usize) (xb : Slice Std.U32)
  (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => keygen.bits_second_loop0.body xb iter1 v1)
    (iter, v)

/-- [nunatak::keygen::bits_second]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.bits_second
  (xb : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i ← keygen.DEALT
  let i1 ← 3#usize * i
  let v := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 ← keygen.DIGITS
  keygen.bits_second_loop0 { start := 0#usize, «end» := i2 } xb v

/-- [nunatak::keygen::dealt]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.dealt_loop.body
  (xa : Slice Std.U32) (xb : Slice Std.U32) (dealt1 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (dealt2 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dealt2)
  | some d =>
    let i ← Slice.index_usize xa d
    let i1 ← Slice.index_usize xb d
    let i2 ← lift (core.num.U32.wrapping_add i i1)
    let a ← keygen.mod3 i2
    let i3 ← keygen.equal a 1#u32
    let i4 ← 2#usize * d
    let i5 ← Slice.index_usize dealt1 i4
    let i6 ← mldsa.ring.sub i3 i5
    let dealt21 ← alloc.vec.Vec.push dealt2 i6
    let i7 ← keygen.equal a 2#u32
    let i8 ← 2#usize * d
    let i9 ← i8 + 1#usize
    let i10 ← Slice.index_usize dealt1 i9
    let i11 ← mldsa.ring.sub i7 i10
    let dealt22 ← alloc.vec.Vec.push dealt21 i11
    ok (cont (iter1, dealt22))

/-- [nunatak::keygen::dealt]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.dealt_loop
  (iter : core.ops.range.Range Std.Usize) (xa : Slice Std.U32)
  (xb : Slice Std.U32) (dealt1 : Slice Std.U32)
  (dealt2 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, dealt21) => keygen.dealt_loop.body xa xb dealt1 iter1 dealt21)
    (iter, dealt2)

/-- [nunatak::keygen::dealt]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.dealt
  (xa : Slice Std.U32) (xb : Slice Std.U32) (dealt1 : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← keygen.DEALT
  let dealt2 := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keygen.DIGITS
  keygen.dealt_loop { start := 0#usize, «end» := i1 } xa xb dealt1 dealt2

/-- [nunatak::keygen::dealt_factors]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.dealt_factors_loop.body
  (dealt : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (u : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some i =>
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← i1 >>> 1#i32
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← 2#u32 * i3
    let weight ← 3#u32 - i4
    let i5 ← Slice.index_usize dealt i
    let i6 ← mldsa.ring.mul weight i5
    let u1 ← alloc.vec.Vec.push u i6
    ok (cont (iter1, u1))

/-- [nunatak::keygen::dealt_factors]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.dealt_factors_loop
  (iter : core.ops.range.Range Std.Usize) (dealt : Slice Std.U32)
  (u : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, u1) => keygen.dealt_factors_loop.body dealt iter1 u1)
    (iter, u)

/-- [nunatak::keygen::dealt_factors]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.dealt_factors
  (dealt : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i ← keygen.DEALT
  let u := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keygen.DEALT
  keygen.dealt_factors_loop { start := 0#usize, «end» := i1 } dealt u

/-- [nunatak::keygen::digit_factors]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.digit_factors_loop.body
  (xc : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some d =>
    let i ← Slice.index_usize xc d
    let l ← keygen.coefficients i
    let i1 ← Array.index_usize l 1#usize
    let v1 ← alloc.vec.Vec.push v i1
    let i2 ← Array.index_usize l 2#usize
    let v2 ← alloc.vec.Vec.push v1 i2
    ok (cont (iter1, v2))

/-- [nunatak::keygen::digit_factors]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.digit_factors_loop
  (iter : core.ops.range.Range Std.Usize) (xc : Slice Std.U32)
  (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => keygen.digit_factors_loop.body xc iter1 v1)
    (iter, v)

/-- [nunatak::keygen::digit_factors]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.digit_factors
  (xc : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i ← keygen.DEALT
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keygen.DIGITS
  keygen.digit_factors_loop { start := 0#usize, «end» := i1 } xc v

/-- [nunatak::keygen::signer_values]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.signer_values_loop0_loop0.body
  (u : Slice Std.U32) (v : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← Slice.index_usize u t
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← Slice.index_usize v t
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.U64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [nunatak::keygen::signer_values]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.signer_values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Slice Std.U32)
  (v : Slice Std.U32) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => keygen.signer_values_loop0_loop0.body u v iter1 sum1)
    (iter, sum)

/-- [nunatak::keygen::signer_values]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.signer_values_loop0.body
  (u : Slice Std.U32) (v : Slice Std.U32) (piece : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (d : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some c =>
    let i ← 4#usize * c
    let i1 ← 4#usize * c
    let i2 ← i1 + 4#usize
    let sum ←
      keygen.signer_values_loop0_loop0 { start := i, «end» := i2 } u v 0#u64
    let i3 ← mldsa.ring.reduce sum
    let i4 ← Slice.index_usize piece c
    let i5 ← mldsa.ring.sub i3 i4
    let d1 ← alloc.vec.Vec.push d i5
    ok (cont (iter1, d1))

/-- [nunatak::keygen::signer_values]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.signer_values_loop0
  (iter : core.ops.range.Range Std.Usize) (u : Slice Std.U32)
  (v : Slice Std.U32) (piece : Slice Std.U32) (d : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, d1) => keygen.signer_values_loop0.body u v piece iter1 d1)
    (iter, d)

/-- [nunatak::keygen::signer_values]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.signer_values
  (u : Slice Std.U32) (v : Slice Std.U32) (piece : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← keygen.COEFFS
  let d := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keygen.COEFFS
  keygen.signer_values_loop0 { start := 0#usize, «end» := i1 } u v piece d

/-- [nunatak::keygen::third_piece]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.third_piece_loop.body
  (d1 : Slice Std.U32) (d2 : Slice Std.U32) (xc : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some c =>
    let i ← 2#usize * c
    let i1 ← Slice.index_usize xc i
    let i2 ← lift (core.num.U32.wrapping_mul 3#u32 i1)
    let i3 ← 2#usize * c
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize xc i4
    let digits ← lift (core.num.U32.wrapping_add i2 i5)
    let i6 ← Slice.index_usize d1 c
    let i7 ← Slice.index_usize d2 c
    let i8 ← mldsa.ring.add i6 i7
    let i9 ← mldsa.ring.sub digits 4#u32
    let i10 ← mldsa.ring.add i8 i9
    let s1 ← alloc.vec.Vec.push s i10
    ok (cont (iter1, s1))

/-- [nunatak::keygen::third_piece]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.third_piece_loop
  (iter : core.ops.range.Range Std.Usize) (d1 : Slice Std.U32)
  (d2 : Slice Std.U32) (xc : Slice Std.U32) (s : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, s1) => keygen.third_piece_loop.body d1 d2 xc iter1 s1)
    (iter, s)

/-- [nunatak::keygen::third_piece]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.third_piece
  (d1 : Slice Std.U32) (d2 : Slice Std.U32) (xc : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← keygen.COEFFS
  let s := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keygen.COEFFS
  keygen.third_piece_loop { start := 0#usize, «end» := i1 } d1 d2 xc s

/-- [nunatak::keygen::polys]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.polys_loop0_loop0.body
  (values : Slice Std.U32) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 256#usize * p
    let i1 ← i + j
    let i2 ← Slice.index_usize values i1
    let (a, index_mut_back) ← Array.index_mut_usize out p
    let a1 ← Array.update a j i2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak::keygen::polys]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.polys_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 8#usize) (p : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.polys_loop0_loop0.body values p iter1 out1)
    (iter, out)

/-- [nunatak::keygen::polys]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.polys_loop0.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let out1 ←
      keygen.polys_loop0_loop0 { start := 0#usize, «end» := 256#usize } values
        out p
    ok (cont (iter1, out1))

/-- [nunatak::keygen::polys]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.polys_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.polys_loop0.body values iter1 out1)
    (iter, out)

/-- [nunatak::keygen::polys]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.polys
  (values : Slice Std.U32) (count : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat 8#usize a
  keygen.polys_loop0 { start := 0#usize, «end» := count } values out

/-- [nunatak::keygen::values]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.values_loop0_loop0.body
  (polys : Slice (Array Std.U32 256#usize)) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize polys p
    let i ← Array.index_usize a j
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [nunatak::keygen::values]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (polys : Slice (Array Std.U32 256#usize)) (out : alloc.vec.Vec Std.U32)
  (p : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.values_loop0_loop0.body polys p iter1 out1)
    (iter, out)

/-- [nunatak::keygen::values]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.values_loop0.body
  (polys : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let out1 ←
      keygen.values_loop0_loop0 { start := 0#usize, «end» := 256#usize } polys
        out p
    ok (cont (iter1, out1))

/-- [nunatak::keygen::values]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.values_loop0
  (iter : core.ops.range.Range Std.Usize)
  (polys : Slice (Array Std.U32 256#usize)) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.values_loop0.body polys iter1 out1)
    (iter, out)

/-- [nunatak::keygen::values]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.values
  (polys : Slice (Array Std.U32 256#usize)) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← 256#usize * count
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  keygen.values_loop0 { start := 0#usize, «end» := count } polys out

/-- [nunatak::keygen::public_piece]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.public_piece_loop0_loop0.body
  (piece : Slice Std.U32) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (s1 : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s1)
  | some j =>
    let i ← 256#usize * p
    let i1 ← i + j
    let i2 ← Slice.index_usize piece i1
    let (a, index_mut_back) ← Array.index_mut_usize s1 p
    let a1 ← Array.update a j i2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak::keygen::public_piece]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.public_piece_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (piece : Slice Std.U32)
  (s1 : Array (Array Std.U32 256#usize) 7#usize) (p : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, s11) => keygen.public_piece_loop0_loop0.body piece p iter1
      s11)
    (iter, s1)

/-- [nunatak::keygen::public_piece]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.public_piece_loop0.body
  (piece : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (s1 : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s1)
  | some p =>
    let s11 ←
      keygen.public_piece_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        piece s1 p
    ok (cont (iter1, s11))

/-- [nunatak::keygen::public_piece]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.public_piece_loop0
  (iter : core.ops.range.Range Std.Usize) (piece : Slice Std.U32)
  (s1 : Array (Array Std.U32 256#usize) 7#usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, s11) => keygen.public_piece_loop0.body piece iter1 s11)
    (iter, s1)

/-- [nunatak::keygen::public_piece]: loop body 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.public_piece_loop1.body
  (piece : Slice Std.U32) (t : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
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
    let i4 ← keygen.S1_LEN
    let i5 ← i4 + i
    let i6 ← Slice.index_usize piece i5
    let i7 ← mldsa.ring.add i3 i6
    let out1 ← alloc.vec.Vec.push out i7
    ok (cont (iter1, out1))

/-- [nunatak::keygen::public_piece]: loop 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.public_piece_loop1
  (iter : core.ops.range.Range Std.Usize) (piece : Slice Std.U32)
  (t : Array (Array Std.U32 256#usize) 8#usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.public_piece_loop1.body piece t iter1 out1)
    (iter, out)

/-- [nunatak::keygen::public_piece]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.public_piece
  (a : mldsa.ring.Matrix) (piece : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let s1 := Array.repeat 7#usize a1
  let s11 ←
    keygen.public_piece_loop0 { start := 0#usize, «end» := params.L } piece s1
  let a2 := Array.repeat 256#usize 0#u32
  let t := Array.repeat 8#usize a2
  let s ← lift (Array.to_slice s11)
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut t)
  let s3 ← mldsa.ring.Matrix.times a s s2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) s11
  let i ← keygen.S2_LEN
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keygen.S2_LEN
  let t1 := to_slice_mut_back s3
  keygen.public_piece_loop1 { start := 0#usize, «end» := i1 } piece t1 out

/-- [nunatak::keygen::split_public]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.split_public
  (rho : Array Std.U8 32#usize) (t : Slice Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32))
  := do
  let t1 ← keygen.polys t params.K
  let pk := Array.repeat 1952#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut t1)
  let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut pk)
  let (s2, s3) ← mldsa.sign.split_public mldsa.params.Set.MlDsa65 rho s s1
  let pk1 := to_slice_mut_back1 s3
  let s4 ← lift (Array.to_slice pk1)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
  let t2 := to_slice_mut_back s2
  let s5 ← lift (Array.to_slice t2)
  let v1 ← keygen.values s5 params.K
  ok (v, v1)

/-- [nunatak::keygen::low_part]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.low_part_loop.body
  (t0 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (outside : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some i =>
    let i1 ← Slice.index_usize t0 i
    let c ← mldsa.ring.centre i1
    let i2 ← lift (core.num.I32.wrapping_add c 4095#i32)
    let i3 ← lift (IScalar.hcast .U32 i2)
    let i4 ← lift (core.num.I32.wrapping_sub 4096#i32 c)
    let i5 ← lift (IScalar.hcast .U32 i4)
    let i6 ← lift (i3 ||| i5)
    let i7 ← i6 >>> 31#i32
    let outside1 ← lift (outside ||| i7)
    ok (cont (iter1, outside1))

/-- [nunatak::keygen::low_part]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.low_part_loop
  (iter : core.ops.range.Range Std.Usize) (t0 : Slice Std.U32)
  (outside : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, outside1) => keygen.low_part_loop.body t0 iter1 outside1)
    (iter, outside)

/-- [nunatak::keygen::low_part]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.low_part (t0 : Slice Std.U32) : Result Bool := do
  let i := Slice.len t0
  let outside ← keygen.low_part_loop { start := 0#usize, «end» := i } t0 0#u32
  let i1 ← ct.open core.marker.CopyU32 outside
  ok (i1 = 0#u32)

/-- [nunatak::keygen::short]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.short_loop.body
  (s : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (outside : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some i =>
    let i1 ← Slice.index_usize s i
    let i2 ← mldsa.ring.add i1 4#u32
    let i3 ← lift (core.num.U32.wrapping_add i2 2147483639#u32)
    let i4 ← i3 >>> 31#i32
    let outside1 ← lift (outside ||| i4)
    ok (cont (iter1, outside1))

/-- [nunatak::keygen::short]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.short_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U32)
  (outside : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, outside1) => keygen.short_loop.body s iter1 outside1)
    (iter, outside)

/-- [nunatak::keygen::short]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.short (s : Slice Std.U32) : Result Bool := do
  let i := Slice.len s
  let outside ← keygen.short_loop { start := 0#usize, «end» := i } s 0#u32
  let i1 ← ct.open core.marker.CopyU32 outside
  ok (i1 = 0#u32)

/-- [nunatak::keygen::split_seed]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.split_seed_loop.body
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (data : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some j =>
    let v ← Array.index_usize keys j
    let i := alloc.vec.Vec.len v
    let i1 ← lift (UScalar.cast .U64 i)
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s
    let v1 ← Array.index_usize keys j
    let s1 := alloc.vec.Vec.deref v1
    let data2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data1 s1
    ok (cont (iter1, data2))

/-- [nunatak::keygen::split_seed]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.split_seed_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) (data : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, data1) => keygen.split_seed_loop.body keys iter1 data1)
    (iter, data)

/-- [nunatak::keygen::split_seed]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.split_seed
  (sk : Slice Std.U8) (seed : Array Std.U8 32#usize)
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i := Slice.len sk
  let i1 ← 64#usize + i
  let v ← Array.index_usize keys 0#usize
  let i2 := alloc.vec.Vec.len v
  let i3 ← i1 + i2
  let v1 ← Array.index_usize keys 1#usize
  let i4 := alloc.vec.Vec.len v1
  let i5 ← i3 + i4
  let v2 ← Array.index_usize keys 2#usize
  let i6 := alloc.vec.Vec.len v2
  let i7 ← i5 + i6
  let data := alloc.vec.Vec.with_capacity Std.U8 i7
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 111#u8, 119#u8, 110#u8,
        101#u8, 114#u8
        ]))
  let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s
  let data2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data1 sk
  let data3 ←
    keygen.split_seed_loop { start := 0#usize, «end» := 3#usize } keys data2
  let s1 := alloc.vec.Vec.deref data3
  let long ← hash.digest seed s1
  let out := Array.repeat 32#usize 0#u8
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) long
      { «end» := 32#usize }
  let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) long
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) data3
  ok (to_slice_mut_back s4)

/-- [nunatak::keygen::distinct]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.distinct_loop.body
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let v ← Array.index_usize keys i
    let b ← alloc.vec.Vec.is_empty Global v
    let v1 ← Array.index_usize keys i
    let s := alloc.vec.Vec.deref v1
    let i1 ← i + 1#usize
    let i2 ← i1 % 3#usize
    let v2 ← Array.index_usize keys i2
    let s1 := alloc.vec.Vec.deref v2
    let b1 ← keygen.same s s1
    ok (cont (iter1, ok1 && ((¬ b) && (¬ b1))))

/-- [nunatak::keygen::distinct]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.distinct_loop
  (iter : core.ops.range.Range Std.Usize)
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => keygen.distinct_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [nunatak::keygen::distinct]:
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.distinct
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) : Result Bool := do
  keygen.distinct_loop { start := 0#usize, «end» := 3#usize } keys true

/-- [nunatak::keygen::dealt_bytes]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.dealt_bytes_loop.body
  (pieces1 : Array (alloc.vec.Vec Std.U32) 3#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != i
    then
      let v ← Array.index_usize pieces1 j
      let s := alloc.vec.Vec.deref v
      let out1 ← keygen.pack s out
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak::keygen::dealt_bytes]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.dealt_bytes_loop
  (iter : core.ops.range.Range Std.Usize)
  (pieces1 : Array (alloc.vec.Vec Std.U32) 3#usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.dealt_bytes_loop.body pieces1 i iter1 out1)
    (iter, out)

/-- [nunatak::keygen::dealt_bytes]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.dealt_bytes
  (pk : Slice Std.U8) (t0 : Slice Std.U32)
  (pieces1 : Array (alloc.vec.Vec Std.U32) 3#usize) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i1 ← keygen.DEALT_LEN
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out pk
  let out2 ← keygen.pack t0 out1
  keygen.dealt_bytes_loop { start := 0#usize, «end» := 3#usize } pieces1 i out2

/-- [nunatak::keygen::handing_digest]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.handing_digest
  (party1 : Std.Usize) (body : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len body
  let i1 ← 32#usize + i
  let data := alloc.vec.Vec.with_capacity Std.U8 i1
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 104#u8, 97#u8, 110#u8,
        100#u8, 105#u8, 110#u8, 103#u8
        ]))
  let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s
  let i2 ← lift (UScalar.cast .U8 party1)
  let data2 ← alloc.vec.Vec.push data1 i2
  let data3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data2 body
  let s1 := alloc.vec.Vec.deref data3
  let digest ← hash.sid s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) data3
  ok digest

/-- [nunatak::keygen::closed_bytes]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.closed_bytes
  (pk : Slice Std.U8) (t0 : Slice Std.U32)
  (pieces1 : Array (alloc.vec.Vec Std.U32) 3#usize) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← keygen.dealt_bytes pk t0 pieces1 i
  let s := alloc.vec.Vec.deref out
  let digest ← keygen.handing_digest i s
  let s1 ← lift (Array.to_slice digest)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

/-- [nunatak::keygen::dealer_piece]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.dealer_piece_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (piece : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done piece)
  | some _ =>
    let (i, stream1) ← hash.below_q stream
    let piece1 ← alloc.vec.Vec.push piece i
    ok (cont (iter1, stream1, piece1))

/-- [nunatak::keygen::dealer_piece]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.dealer_piece_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (piece : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, stream1, piece1) => keygen.dealer_piece_loop.body iter1
      stream1 piece1)
    (iter, stream, piece)

/-- [nunatak::keygen::dealer_piece]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.dealer_piece
  (seed : Array Std.U8 32#usize) (i : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 115#u8, 112#u8, 108#u8,
        105#u8, 116#u8
        ]))
  let stream ← keygen.own seed s i
  let i1 ← keygen.COEFFS
  let piece := alloc.vec.Vec.with_capacity Std.U32 i1
  let i2 ← keygen.COEFFS
  keygen.dealer_piece_loop { start := 0#usize, «end» := i2 } stream piece

/-- [nunatak::keygen::share_out]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.share_out_loop.body
  (s : Slice Std.U32) (first : alloc.vec.Vec Std.U32)
  (second : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (third : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done third)
  | some c =>
    let i ← Slice.index_usize s c
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) first
        c
    let i2 ← mldsa.ring.sub i i1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        second c
    let i4 ← mldsa.ring.sub i2 i3
    let third1 ← alloc.vec.Vec.push third i4
    ok (cont (iter1, third1))

/-- [nunatak::keygen::share_out]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.share_out_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U32)
  (first : alloc.vec.Vec Std.U32) (second : alloc.vec.Vec Std.U32)
  (third : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, third1) => keygen.share_out_loop.body s first second iter1
      third1)
    (iter, third)

/-- [nunatak::keygen::share_out]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.share_out
  (s : Slice Std.U32) (seed : Array Std.U8 32#usize) :
  Result (Array (alloc.vec.Vec Std.U32) 3#usize)
  := do
  let first ← keygen.dealer_piece seed 0#u32
  let second ← keygen.dealer_piece seed 1#u32
  let i ← keygen.COEFFS
  let third := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keygen.COEFFS
  let third1 ←
    keygen.share_out_loop { start := 0#usize, «end» := i1 } s first second
      third
  ok (Array.make 3#usize [ first, second, third1 ])

/-- [nunatak::keygen::same_values]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.same_values_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let d1 ← lift (d ||| i3)
    ok (cont (iter1, d1))

/-- [nunatak::keygen::same_values]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.same_values_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (d : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => keygen.same_values_loop.body a b iter1 d1)
    (iter, d)

/-- [nunatak::keygen::same_values]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.same_values
  (a : Slice Std.U32) (b : Slice Std.U32) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← lift (i ^^^ i1)
  let d ← lift (UScalar.cast .U32 i2)
  let i3 := Slice.len a
  let d1 ← keygen.same_values_loop { start := 0#usize, «end» := i3 } a b d
  ok (d1 = 0#u32)

/-- [nunatak::keygen::split_on]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.split_on_loop0.body
  (parts : mldsa.encode.SecretParts) (iter : core.ops.range.Range Std.Usize)
  (s : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (mldsa.encode.SecretParts × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, s))
  | some p =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) s
    let a ← Array.index_usize parts.s1 p
    let s1 ← lift (Array.to_slice a)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s1
    let s2 := deref_mut_back v1
    ok (cont (iter1, s2))

/-- [nunatak::keygen::split_on]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.split_on_loop0
  (iter : core.ops.range.Range Std.Usize) (parts : mldsa.encode.SecretParts)
  (s : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (mldsa.encode.SecretParts × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32)))
  := do
  loop
    (fun (iter1, s1) => keygen.split_on_loop0.body parts iter1 s1)
    (iter, s)

/-- [nunatak::keygen::split_on]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.split_on_loop1.body
  (parts : mldsa.encode.SecretParts) (iter : core.ops.range.Range Std.Usize)
  (s : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (mldsa.encode.SecretParts × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, s))
  | some p =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) s
    let a ← Array.index_usize parts.s2 p
    let s1 ← lift (Array.to_slice a)
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v s1
    let s2 := deref_mut_back v1
    ok (cont (iter1, s2))

/-- [nunatak::keygen::split_on]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.split_on_loop1
  (iter : core.ops.range.Range Std.Usize) (parts : mldsa.encode.SecretParts)
  (s : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (mldsa.encode.SecretParts × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32)))
  := do
  loop
    (fun (iter1, s1) => keygen.split_on_loop1.body parts iter1 s1)
    (iter, s)

/-- [nunatak::keygen::split_on]: loop body 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.split_on_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (pieces1 : Array (alloc.vec.Vec Std.U32) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 3#usize)) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some i =>
    let (v, index_mut_back) ← Array.index_mut_usize pieces1 i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let a := index_mut_back v1
    ok (cont (iter1, a))

/-- [nunatak::keygen::split_on]: loop 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.split_on_loop2
  (iter : core.ops.range.Range Std.Usize)
  (pieces1 : Array (alloc.vec.Vec Std.U32) 3#usize) :
  Result Unit
  := do
  loop
    (fun (iter1, pieces2) => keygen.split_on_loop2.body iter1 pieces2)
    (iter, pieces1)

/-- [nunatak::keygen::split_on]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.split_on
  (sk : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (Array (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
    3#usize) Abort)
  := do
  let i := Slice.len sk
  let i1 ← mldsa.params.Set.sk_len mldsa.params.Set.MlDsa65
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let parts ← mldsa.encode.sk_decode mldsa.params.Set.MlDsa65 sk
    let i2 ← keygen.COEFFS
    let v := alloc.vec.Vec.with_capacity Std.U32 i2
    let s ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let (parts1, s1) ←
      keygen.split_on_loop0 { start := 0#usize, «end» := params.L } parts s
    let (parts2, s2) ←
      keygen.split_on_loop1 { start := 0#usize, «end» := params.K } parts1 s1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) parts2.key
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) parts2.s1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) parts2.s2
    let m ← mldsa.sample.expand_a mldsa.params.Set.MlDsa65 parts2.rho
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) s2
    let s3 := alloc.vec.Vec.deref v1
    let t ← keygen.public_piece m s3
    let s4 := alloc.vec.Vec.deref t
    let (pk, t0) ← keygen.split_public parts2.rho s4
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) t
    let s5 ← lift (Array.to_slice parts2.t0)
    let given ← keygen.values s5 params.K
    let s6 := alloc.vec.Vec.deref t0
    let s7 := alloc.vec.Vec.deref given
    let same_t0 ← keygen.same_values s6 s7
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) given
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) s2
    let s8 := alloc.vec.Vec.deref v2
    let b ← keygen.short s8
    if b
    then
      let s9 := alloc.vec.Vec.deref pk
      let a ← mldsa.hash.tr s9
      let s10 ← lift (Array.to_slice a)
      let s11 ← lift (Array.to_slice parts2.tr)
      let b1 ← keygen.same s10 s11
      let same_t01 ← if b1
                     then ok same_t0
                     else ok false
      let b2 ← ct.open core.core.marker.CopyBool same_t01
      if b2
      then
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) s2
        let s12 := alloc.vec.Vec.deref v3
        let pieces1 ← keygen.share_out s12 seed
        let s13 := alloc.vec.Vec.deref pk
        let s14 := alloc.vec.Vec.deref t0
        let v4 ← keygen.closed_bytes s13 s14 pieces1 0#usize
        let z ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v4
        let s15 := alloc.vec.Vec.deref pk
        let s16 := alloc.vec.Vec.deref t0
        let v5 ← keygen.closed_bytes s15 s16 pieces1 1#usize
        let z1 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v5
        let s17 := alloc.vec.Vec.deref pk
        let s18 := alloc.vec.Vec.deref t0
        let v6 ← keygen.closed_bytes s17 s18 pieces1 2#usize
        let z2 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v6
        keygen.split_on_loop2 { start := 0#usize, «end» := 3#usize } pieces1
        ok (core.result.Result.Ok (Array.make 3#usize [ z, z1, z2 ]))
      else
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) pk
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) t0
        ok (core.result.Result.Err Abort.Malformed)
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) pk
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) t0
      ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::keygen::split]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.split
  (sk : Slice Std.U8) (seed : Array Std.U8 32#usize)
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (core.result.Result (Array (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
    3#usize) Abort)
  := do
  let i := Slice.len sk
  let i1 ← mldsa.params.Set.sk_len mldsa.params.Set.MlDsa65
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let b ← keygen.distinct keys
    if b
    then
      let drawn ← keygen.split_seed sk seed keys
      let dealt ← keygen.split_on sk drawn
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) drawn
      ok dealt
    else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::keygen::closed]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.closed
  (party1 : Std.Usize) (dealt : Slice Std.U8) : Result Bool := do
  let i ← keygen.DEALT_BODY
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) dealt { «end» := i }
  let a ← keygen.handing_digest party1 s
  let s1 ← lift (Array.to_slice a)
  let i1 ← keygen.DEALT_BODY
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) dealt
      { start := i1 }
  let b ← keygen.same s1 s2
  ct.open core.core.marker.CopyBool b

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::blank]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.blank
  (party1 : Std.Usize) (job : keygen.Job) (mine : Array Std.U8 32#usize)
  (clock : Std.U64) :
  Result keygen.Keygen
  := do
  let key := Array.repeat 32#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 104#u8, 101#u8, 100#u8,
        103#u8, 101#u8
        ]))
  let s1 ← keygen.own mine s 0#u32
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut key)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let key1 := to_slice_mut_back s3
  let nonce ← hash.hedge mine clock key1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) key1
  let s4 ← lift (Array.to_slice nonce)
  ct.open_slice core.marker.CopyU8 s4
  let zero ← field.Fq11.Insts.NunatakFieldFieldU32.zero
  let a := Array.repeat 3#usize zero
  let a1 := Array.repeat 3#usize a
  let a2 ← keygen.empty
  let a3 ← keygen.empty
  let a4 ← keygen.empty
  let a5 := Array.repeat 64#usize 0#u8
  let a6 := Array.repeat 3#usize a5
  let a7 := Array.repeat 32#usize 0#u8
  let a8 := Array.repeat 3#usize a7
  let a9 := Array.repeat 64#usize 0#u8
  let a10 := Array.repeat 32#usize 0#u8
  ok
    {
      job,
      party := party1,
      step := 0#usize,
      own := mine,
      nonce,
      heard := (Array.make 2#usize [ a3, a4 ]),
      held := a6,
      keys := a8,
      sid := a9,
      pieces :=
        (Array.make 3#usize [
          alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32,
          alloc.vec.Vec.new Std.U32
          ]),
      work :=
        {
          digits :=
            (Array.make 3#usize [
              alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32,
              alloc.vec.Vec.new Std.U32
              ]),
          dealt1 := (alloc.vec.Vec.new Std.U32),
          dealt2 := (alloc.vec.Vec.new Std.U32),
          d1 := (alloc.vec.Vec.new Std.U32),
          finals := a1,
          chains := a2,
          early :=
            (Array.make 3#usize [
              alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
              alloc.vec.Vec.new Std.U8
              ])
        },
      rho := a10,
      t := (alloc.vec.Vec.new Std.U32),
      pk := (alloc.vec.Vec.new Std.U8),
      t0 := (alloc.vec.Vec.new Std.U32)
    }

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::new]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.new
  (party1 : Std.Usize) (roles : Roles) (mine : Array Std.U8 32#usize)
  (clock : Std.U64) :
  Result (Option keygen.Keygen)
  := do
  let valid ← Roles.new roles.dealer roles.first roles.second
  if party1 > 2#usize
  then ok none
  else
    let b := core.option.Option.is_none valid
    if b
    then ok none
    else
      let k ← keygen.Keygen.blank party1 (keygen.Job.Generate roles) mine clock
      ok (some k)

/-- [nunatak::keygen::copy_of]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.copy_of
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (Array (alloc.vec.Vec Std.U8) 3#usize)
  := do
  let v ← Array.index_usize keys 0#usize
  let s := alloc.vec.Vec.deref v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let v2 ← Array.index_usize keys 1#usize
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let v4 ← Array.index_usize keys 2#usize
  let s2 := alloc.vec.Vec.deref v4
  let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
  ok (Array.make 3#usize [ v1, v3, v5 ])

/-- [nunatak::keygen::{nunatak::keygen::Listed}::new]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Listed.new
  (party1 : Std.Usize) (roles : Roles)
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) (seed : Array Std.U8 32#usize)
  (identity : Array Std.U8 32#usize) (clock : Std.U64) :
  Result (Option keygen.Listed)
  := do
  let b ← Roles.valid roles
  if b
  then
    let i ← Roles.byte roles
    let mine ← keygen.own_seed i party1 keys seed identity
    let state ← keygen.Keygen.new party1 roles mine clock
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) mine
    match state with
    | none => ok none
    | some state1 =>
      let a ← keygen.copy_of keys
      ok (some { state := state1, keys := a })
  else ok none

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::whole_t]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.whole_t_loop.body
  (v : alloc.vec.Vec Std.U32) (t1 : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (t : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let a ← Array.index_usize t1 i1
    let i3 ← Array.index_usize a i2
    let i4 ← i3 <<< 13#i32
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i6 ← mldsa.ring.add i4 i5
    let t2 ← alloc.vec.Vec.push t i6
    ok (cont (iter1, t2))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::whole_t]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.whole_t_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (t1 : Array (Array Std.U32 256#usize) 8#usize) (t : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, t2) => keygen.Keygen.whole_t_loop.body v t1 iter1 t2)
    (iter, t)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::whole_t]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.whole_t (self : keygen.Keygen) : Result keygen.Keygen := do
  let a := Array.repeat 256#usize 0#u32
  let t1 := Array.repeat 8#usize a
  let s := alloc.vec.Vec.deref self.pk
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut t1)
  let (a1, s2) ← mldsa.encode.pk_decode mldsa.params.Set.MlDsa65 s s1
  let s3 ← lift (Array.to_slice a1)
  ct.open_slice core.marker.CopyU8 s3
  let i ← keygen.S2_LEN
  let t := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keygen.S2_LEN
  let t11 := to_slice_mut_back s2
  let t2 ←
    keygen.Keygen.whole_t_loop { start := 0#usize, «end» := i1 } self.t0 t11 t
  ok { self with rho := a1, t := t2 }

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::read_dealt]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.read_dealt_loop.body
  (party1 : Std.Usize) (dealt : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 3#usize) («at» : Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 3#usize) × Std.Usize × Bool) ((Array (alloc.vec.Vec Std.U32)
    3#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, ok1))
  | some j =>
    if j != party1
    then
      let i ← keygen.COEFFS
      let i1 ← keygen.packed i
      let i2 ← «at» + i1
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) dealt
          { start := «at», «end» := i2 }
      let i3 ← keygen.COEFFS
      let r ← keygen.unpack s i3
      let (a1, ok2) ←
        match r with
        | core.result.Result.Ok piece =>
          do
          massert (j < 3#usize)
          let (v, index_mut_back) ← Array.index_mut_usize a j
          let a2 := index_mut_back v
          let a3 ← Array.update a2 j piece
          ok (a3, ok1)
        | core.result.Result.Err _ => ok (a, false)
      let i4 ← keygen.COEFFS
      let i5 ← keygen.packed i4
      let at1 ← «at» + i5
      ok (cont (iter1, a1, at1, ok2))
    else ok (cont (iter1, a, «at», ok1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::read_dealt]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.read_dealt_loop
  (iter : core.ops.range.Range Std.Usize) (party1 : Std.Usize)
  (dealt : Slice Std.U8) (a : Array (alloc.vec.Vec Std.U32) 3#usize)
  («at» : Std.Usize) (ok1 : Bool) :
  Result ((Array (alloc.vec.Vec Std.U32) 3#usize) × Bool)
  := do
  loop
    (fun (iter1, a1, at1, ok2) => keygen.Keygen.read_dealt_loop.body party1
      dealt iter1 a1 at1 ok2)
    (iter, a, «at», ok1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::read_dealt]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.read_dealt
  (party1 : Std.Usize) (dealt : Slice Std.U8) (mine : Array Std.U8 32#usize)
  (clock : Std.U64) :
  Result (core.result.Result keygen.Keygen Abort)
  := do
  let state ← keygen.Keygen.blank party1 keygen.Job.Import mine clock
  let i ← keygen.S2_LEN
  let i1 ← keygen.packed i
  let «at» ← params.PK_LEN + i1
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) dealt { start := params.PK_LEN, «end» := «at» }
  let i2 ← keygen.S2_LEN
  let r ← keygen.unpack s i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 := alloc.vec.Vec.deref val
    let ok1 ← keygen.low_part s1
    let (a, ok2) ←
      keygen.Keygen.read_dealt_loop { start := 0#usize, «end» := 3#usize }
        party1 dealt state.pieces «at» ok1
    if ok2
    then
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt
          { «end» := params.PK_LEN }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      let state1 ←
        keygen.Keygen.whole_t { state with pieces := a, pk := v, t0 := val }
      let s3 := alloc.vec.Vec.deref state1.t
      let (pk, t0) ← keygen.split_public state1.rho s3
      let s4 := alloc.vec.Vec.deref pk
      let s5 := alloc.vec.Vec.deref state1.pk
      let b ← keygen.same s4 s5
      let s6 := alloc.vec.Vec.deref t0
      let s7 := alloc.vec.Vec.deref state1.t0
      let b1 ← keygen.same_values s6 s7
      let b2 ← ct.open core.core.marker.CopyBool (b && b1)
      if b2
      then ok (core.result.Result.Ok state1)
      else ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Keygen (core.convert.FromSame Abort) residual

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::import]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.import
  (party1 : Std.Usize) (dealt : Slice Std.U8) (mine : Array Std.U8 32#usize)
  (clock : Std.U64) :
  Result (core.result.Result keygen.Keygen Abort)
  := do
  if party1 > 2#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i := Slice.len dealt
    let i1 ← keygen.DEALT_LEN
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let b ← keygen.closed party1 dealt
      if b
      then
        let i2 ← keygen.DEALT_BODY
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt
            { «end» := i2 }
        keygen.Keygen.read_dealt party1 s mine clock
      else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::keygen::{nunatak::keygen::Listed}::import]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Listed.import
  (party1 : Std.Usize) (dealt : Slice Std.U8)
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) (seed : Array Std.U8 32#usize)
  (identity : Array Std.U8 32#usize) (clock : Std.U64) :
  Result (core.result.Result keygen.Listed Abort)
  := do
  let mine ← keygen.own_seed 0#u8 party1 keys seed identity
  let state ← keygen.Keygen.import party1 dealt mine clock
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) mine
  let cf ← core.result.Result.Insts.CoreOpsTry.branch state
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← keygen.copy_of keys
    ok (core.result.Result.Ok { state := val, keys := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Listed (core.convert.FromSame Abort) residual

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::pad]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.pad_loop.body
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8)
  (stream : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    mldsa.keccak.Stream) (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some i =>
    let (i1, stream1) ← mldsa.keccak.Stream.byte stream
    let i2 ← Slice.index_usize body i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update body i i3
    ok (cont (iter1, s, stream1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::pad]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.pad_loop
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8)
  (stream : mldsa.keccak.Stream) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, body1, stream1) => keygen.Keygen.pad_loop.body iter1 body1
      stream1)
    (iter, body, stream)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::pad]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.pad
  (self : keygen.Keygen) (key : Std.Usize) (place : Std.Usize)
  (tag : Slice Std.U8) (body : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i ← 64#usize + keygen.TAG
  let «name» := alloc.vec.Vec.with_capacity Std.U8 i
  let s ← lift (Array.to_slice self.sid)
  let name1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 «name» s
  let name2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 name1 tag
  let a ← Array.index_usize self.keys key
  let s1 := alloc.vec.Vec.deref name2
  let a1 ← hash.sid s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 18#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 112#u8, 97#u8, 100#u8
        ]))
  let i1 ← lift (UScalar.cast .U32 place)
  let stream ← hash.stream a a1 s2 i1
  let i2 := Slice.len body
  keygen.Keygen.pad_loop { start := 0#usize, «end» := i2 } body stream

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::seed]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.seed
  (self : keygen.Keygen) (j : Std.Usize) (label : Slice Std.U8)
  (number : Std.U32) :
  Result mldsa.keccak.Stream
  := do
  let a ← Array.index_usize self.keys j
  hash.stream a self.sid label number

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::one_use]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.one_use
  (self : keygen.Keygen) (j : Std.Usize) (label : Slice Std.U8)
  (number : Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let key := Array.repeat 32#usize 0#u8
  let s ← keygen.Keygen.seed self j label number
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut key)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::link_tag]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.link_tag
  (self : keygen.Keygen) (step : Std.Usize) (sender : Std.Usize)
  (receiver : Std.Usize) (body : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← 3#usize - sender
  let i1 ← i - receiver
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 108#u8, 105#u8, 110#u8,
        107#u8
        ]))
  let i2 ← 3#usize * step
  let i3 ← i2 + sender
  let i4 ← lift (UScalar.cast .U32 i3)
  let one ← keygen.Keygen.one_use self i1 s i4
  let i5 ← keygen.CHAIN
  let i6 ← keygen.HELD + i5
  let i7 := Slice.len body
  let i8 ← i6 + i7
  let data := alloc.vec.Vec.with_capacity Std.U8 i8
  let b ← keygen.signer self.job sender
  let data1 ←
    if b
    then
      do
      let a ← Array.index_usize self.held sender
      let s1 ← lift (Array.to_slice a)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s1
    else ok data
  let o ← keygen.final_of self.job step sender receiver
  let data2 ←
    match o with
    | none => ok data1
    | some p =>
      do
      let v ← Array.index_usize self.work.chains p
      let s1 := alloc.vec.Vec.deref v
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data1 s1
  let data3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data2 body
  let s1 ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 108#u8, 105#u8, 110#u8,
        107#u8
        ]))
  let s2 := alloc.vec.Vec.deref data3
  let out ← hash.mac one s1 s2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) data3
  ok out

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::send]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.send_loop.body
  (self : keygen.Keygen) (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) (reply : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U8) 3#usize) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U8) × (Array
    (alloc.vec.Vec Std.U8) 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (reply, out))
  | some «to» =>
    if self.step >= 2#usize
    then
      let v ← Array.index_usize out «to»
      let b ← alloc.vec.Vec.is_empty Global v
      if b
      then
        let v1 ← Array.index_usize out «to»
        let s := alloc.vec.Vec.deref v1
        let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
        ok (cont (iter1, out, reply1))
      else
        let i ← 3#usize - «to»
        let key ← i - self.party
        let i1 ← 3#usize * self.step
        let place ← i1 + self.party
        let v1 ← Array.index_usize out «to»
        let s := alloc.vec.Vec.deref v1
        let tag ← keygen.Keygen.link_tag self self.step self.party «to» s
        let s1 ← lift (Array.to_slice tag)
        let (v2, index_mut_back) ← Array.index_mut_usize out «to»
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
        let s3 ← keygen.Keygen.pad self key place s1 s2
        let v3 := deref_mut_back s3
        let out1 := index_mut_back v3
        let (v4, index_mut_back1) ← Array.index_mut_usize out1 «to»
        let s4 ← lift (Array.to_slice tag)
        let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s4
        let out2 := index_mut_back1 v5
        let v6 ← Array.index_usize out2 «to»
        let s5 := alloc.vec.Vec.deref v6
        let reply1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s5
        ok (cont (iter1, out2, reply1))
    else
      let v ← Array.index_usize out «to»
      let s := alloc.vec.Vec.deref v
      let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
      ok (cont (iter1, out, reply1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::send]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.send_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) (reply : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (Array (alloc.vec.Vec Std.U8) 3#usize))
  := do
  loop
    (fun (iter1, out1, reply1) => keygen.Keygen.send_loop.body self iter1 out1
      reply1)
    (iter, out, reply)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::send]:
    Source: 'nunatak/src/keygen.rs' -/
@[reducible]
def _root_.nunatak.keygen.Keygen.send
  (self : keygen.Keygen) (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array (alloc.vec.Vec Std.U8) 3#usize))
  := do
  keygen.Keygen.send_loop { start := 0#usize, «end» := 3#usize } self out
    (alloc.vec.Vec.new Std.U8)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::take_held]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.take_held
  (self : keygen.Keygen) («from» : Std.Usize) (body : Slice Std.U8) :
  Result keygen.Keygen
  := do
  let i ← self.step - 1#usize
  let b ← keygen.carries_held self.job i «from» self.party
  if b
  then
    let (a, index_mut_back) ← Array.index_mut_usize self.held «from»
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
        { «end» := keygen.HELD }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok { self with held := a2 }
  else ok self

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::receive]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.receive_loop0.body
  (j : keygen.Job) (i : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (total : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some «from» =>
    let i2 ← keygen.expected j i1 «from» i
    let total1 ← total + i2
    ok (cont (iter1, total1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::receive]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.receive_loop0
  (iter : core.ops.range.Range Std.Usize) (j : keygen.Job) (i : Std.Usize)
  (i1 : Std.Usize) (total : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, total1) => keygen.Keygen.receive_loop0.body j i i1 iter1
      total1)
    (iter, total)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::receive]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.receive_loop1.body
  (incoming : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (j : keygen.Job) (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize)
  (a4 : Array (Array Std.U8 32#usize) 3#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a7 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) («at» : Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Job ×
    Std.Usize × Std.Usize × (Array Std.U8 32#usize) × (Array Std.U8 32#usize) ×
    (Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize) × (Array (Array
    Std.U8 64#usize) 3#usize) × (Array (Array Std.U8 32#usize) 3#usize) ×
    (Array Std.U8 64#usize) × (Array (alloc.vec.Vec Std.U32) 3#usize) ×
    keygen.Work × (Array Std.U8 32#usize) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32) × (Array (alloc.vec.Vec
    Std.U8) 3#usize) × Std.Usize × Bool) (keygen.Job × Std.Usize × Std.Usize ×
    (Array Std.U8 32#usize) × (Array Std.U8 32#usize) × (Array (Array
    (alloc.vec.Vec Std.U8) 3#usize) 2#usize) × (Array (Array Std.U8 64#usize)
    3#usize) × (Array (Array Std.U8 32#usize) 3#usize) × (Array Std.U8
    64#usize) × (Array (alloc.vec.Vec Std.U32) 3#usize) × keygen.Work × (Array
    Std.U8 32#usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U32) × (Array (alloc.vec.Vec Std.U8) 3#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (j, i, i1, a, a1, a2, a3, a4, a5, a6, w, a7, v, v1, v2, parts,
      ok1))
  | some «from» =>
    let n ← keygen.expected j i1 «from» i
    if i1 > 2#usize
    then
      if n > 0#usize
      then
        let i2 ← 3#usize - «from»
        let key ← i2 - i
        let i3 ← i1 - 1#usize
        let i4 ← 3#usize * i3
        let place ← i4 + «from»
        let i5 ← «at» + n
        let i6 ← i5 - keygen.TAG
        let i7 ← «at» + n
        let tag ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
            { start := i6, «end» := i7 }
        let i8 ← «at» + n
        let i9 ← i8 - keygen.TAG
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
            { start := «at», «end» := i9 }
        let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        massert («from» < 3#usize)
        let (v4, index_mut_back) ← Array.index_mut_usize parts «from»
        let parts1 := index_mut_back v4
        let parts2 ← Array.update parts1 «from» v3
        let (v5, index_mut_back1) ← Array.index_mut_usize parts2 «from»
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v5)
        let s2 ←
          keygen.Keygen.pad
            {
              job := j,
              party := i,
              step := i1,
              own := a,
              nonce := a1,
              heard := a2,
              held := a3,
              keys := a4,
              sid := a5,
              pieces := a6,
              work := w,
              rho := a7,
              t := v,
              pk := v1,
              t0 := v2
            } key place tag s1
        let v6 := deref_mut_back s2
        let parts3 := index_mut_back1 v6
        let v7 ← Array.index_usize parts3 «from»
        let s3 := alloc.vec.Vec.deref v7
        let self ←
          keygen.Keygen.take_held
            {
              job := j,
              party := i,
              step := i1,
              own := a,
              nonce := a1,
              heard := a2,
              held := a3,
              keys := a4,
              sid := a5,
              pieces := a6,
              work := w,
              rho := a7,
              t := v,
              pk := v1,
              t0 := v2
            } «from» s3
        let i10 ← self.step - 1#usize
        let v8 ← Array.index_usize parts3 «from»
        let s4 := alloc.vec.Vec.deref v8
        let a8 ← keygen.Keygen.link_tag self i10 «from» self.party s4
        let s5 ← lift (Array.to_slice a8)
        let b ← keygen.same s5 tag
        let at1 ← «at» + n
        ok (cont (iter1, self.job, self.party, self.step, self.own, self.nonce,
          self.heard, self.held, self.keys, self.sid, self.pieces, self.work,
          self.rho, self.t, self.pk, self.t0, parts3, at1, ok1 && b))
      else
        let i2 ← «at» + n
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
            { start := «at», «end» := i2 }
        let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        massert («from» < 3#usize)
        let (v4, index_mut_back) ← Array.index_mut_usize parts «from»
        let parts1 := index_mut_back v4
        let a8 ← Array.update parts1 «from» v3
        let at1 ← «at» + n
        ok (cont (iter1, j, i, i1, a, a1, a2, a3, a4, a5, a6, w, a7, v, v1, v2,
          a8, at1, ok1))
    else
      let i2 ← «at» + n
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) incoming
          { start := «at», «end» := i2 }
      let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      massert («from» < 3#usize)
      let (v4, index_mut_back) ← Array.index_mut_usize parts «from»
      let parts1 := index_mut_back v4
      let a8 ← Array.update parts1 «from» v3
      let at1 ← «at» + n
      ok (cont (iter1, j, i, i1, a, a1, a2, a3, a4, a5, a6, w, a7, v, v1, v2,
        a8, at1, ok1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::receive]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.receive_loop1
  (iter : core.ops.range.Range Std.Usize) (j : keygen.Job) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize)
  (a4 : Array (Array Std.U8 32#usize) 3#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a7 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (incoming : Slice Std.U8) (parts : Array (alloc.vec.Vec Std.U8) 3#usize)
  («at» : Std.Usize) (ok1 : Bool) :
  Result (keygen.Job × Std.Usize × Std.Usize × (Array Std.U8 32#usize) × (Array
    Std.U8 32#usize) × (Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize) ×
    (Array (Array Std.U8 64#usize) 3#usize) × (Array (Array Std.U8 32#usize)
    3#usize) × (Array Std.U8 64#usize) × (Array (alloc.vec.Vec Std.U32)
    3#usize) × keygen.Work × (Array Std.U8 32#usize) × (alloc.vec.Vec Std.U32)
    × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32) × (Array (alloc.vec.Vec
    Std.U8) 3#usize) × Bool)
  := do
  loop
    (fun (iter1, j1, i2, i3, a8, a9, a10, a11, a12, a13, a14, w1, a15, v3, v4,
      v5, parts1, at1, ok2) => keygen.Keygen.receive_loop1.body incoming iter1
      j1 i2 i3 a8 a9 a10 a11 a12 a13 a14 w1 a15 v3 v4 v5 parts1 at1 ok2)
    (iter, j, i, i1, a, a1, a2, a3, a4, a5, a6, w, a7, v, v1, v2, parts, «at»,
      ok1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::receive]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.receive
  (self : keygen.Keygen) (incoming : Slice Std.U8) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  let b ← keygen.this_round self.step incoming
  if b
  then
    let total ← if self.step = 0#usize
                then ok 0#usize
                else ok 1#usize
    let total1 ←
      keygen.Keygen.receive_loop0 { start := 0#usize, «end» := 3#usize }
        self.job self.party self.step total
    let i := Slice.len incoming
    if i != total1
    then ok (core.result.Result.Err Abort.Malformed, self)
    else
      let parts ← keygen.empty
      let (j, i1, i2, a, a1, a2, a3, a4, a5, a6, w, a7, v, v1, v2, parts1, ok1)
        ←
        keygen.Keygen.receive_loop1 { start := 0#usize, «end» := 3#usize }
          self.job self.party self.step self.own self.nonce self.heard
          self.held self.keys self.sid self.pieces self.work self.rho 
          self.t self.pk self.t0 incoming parts total true
      let b1 ← ct.open core.core.marker.CopyBool ok1
      if b1
      then
        ok (core.result.Result.Ok parts1,
          {
            job := j,
            party := i1,
            step := i2,
            own := a,
            nonce := a1,
            heard := a2,
            held := a3,
            keys := a4,
            sid := a5,
            pieces := a6,
            work := w,
            rho := a7,
            t := v,
            pk := v1,
            t0 := v2
          })
      else
        let _ ← keygen.wipe parts1
        ok (core.result.Result.Err Abort.Mac,
          {
            job := j,
            party := i1,
            step := i2,
            own := a,
            nonce := a1,
            heard := a2,
            held := a3,
            keys := a4,
            sid := a5,
            pieces := a6,
            work := w,
            rho := a7,
            t := v,
            pk := v1,
            t0 := v2
          })
  else ok (core.result.Result.Err Abort.Order, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::echo_tag]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.echo_tag
  (self : keygen.Keygen) (i : Std.Usize) (j : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i1 ← 3#usize - i
  let i2 ← i1 - j
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 101#u8, 99#u8, 104#u8,
        111#u8
        ]))
  let i3 ← lift (UScalar.cast .U32 i)
  let key ← keygen.Keygen.one_use self i2 s i3
  let i4 ← 32#usize + 64#usize
  let i5 ← i4 + 32#usize
  let i6 ← keygen.S2_LEN
  let i7 ← keygen.packed i6
  let i8 ← i5 + i7
  let i9 ← keygen.COEFFS
  let i10 ← keygen.packed i9
  let i11 ← i8 + i10
  let data := alloc.vec.Vec.with_capacity Std.U8 i11
  let s1 ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 101#u8, 99#u8, 104#u8,
        111#u8
        ]))
  let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s1
  let s2 ← lift (Array.to_slice self.sid)
  let data2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data1 s2
  let s3 ← lift (Array.to_slice self.rho)
  let data3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data2 s3
  let s4 := alloc.vec.Vec.deref self.t
  let data4 ← keygen.pack s4 data3
  let i12 ← 3#usize - i
  let i13 ← i12 - j
  let v ← Array.index_usize self.pieces i13
  let s5 := alloc.vec.Vec.deref v
  let data5 ← keygen.pack s5 data4
  let s6 := alloc.vec.Vec.deref data5
  let out ← hash.digest key s6
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) data5
  ok out

/-- [nunatak::keygen::sealed]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.sealed
  (salt : Array Std.U8 32#usize) (s1 : Slice Std.U32) (s2 : Slice Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← keygen.COEFFS
  let i1 ← keygen.packed i
  let i2 ← 32#usize + i1
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i2
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 115#u8, 101#u8, 97#u8,
        108#u8
        ]))
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
  let bytes2 ← keygen.pack s1 bytes1
  let bytes3 ← keygen.pack s2 bytes2
  let s3 := alloc.vec.Vec.deref bytes3
  let out ← hash.digest salt s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes3
  ok out

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::salt_of]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.salt_of
  (self : keygen.Keygen) (j : Std.Usize) : Result (Array Std.U8 32#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 115#u8, 101#u8, 97#u8,
        108#u8
        ]))
  keygen.Keygen.one_use self j s 0#u32

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::seal_of]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.seal_of
  (self : keygen.Keygen) (j : Std.Usize) : Result (Array Std.U8 64#usize) := do
  let s ← Array.index_usize self.pieces j
  let a ← keygen.Keygen.salt_of self j
  let i ← keygen.S1_LEN
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      s { «end» := i }
  let i1 ← keygen.S1_LEN
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) s { start := i1 }
  keygen.sealed a s1 s2

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::echo]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.echo_loop.body
  (self : keygen.Keygen) (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U8) 3#usize)) (Array (alloc.vec.Vec Std.U8) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != self.party
    then
      let a ← keygen.Keygen.echo_tag self self.party j
      let s ← lift (Array.to_slice a)
      let a1 ← keygen.Keygen.seal_of self j
      let s1 ← lift (Array.to_slice a1)
      let v ← keygen.joined s s1
      massert (j < 3#usize)
      let (v1, index_mut_back) ← Array.index_mut_usize out j
      let out1 := index_mut_back v1
      let a2 ← Array.update out1 j v
      ok (cont (iter1, a2))
    else ok (cont (iter1, out))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::echo]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.echo_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (Array (alloc.vec.Vec Std.U8) 3#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.Keygen.echo_loop.body self iter1 out1)
    (iter, out)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::echo]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.echo
  (self : keygen.Keygen) : Result (Array (alloc.vec.Vec Std.U8) 3#usize) := do
  let out ← keygen.empty
  keygen.Keygen.echo_loop { start := 0#usize, «end» := 3#usize } self out

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::opening_tag]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.opening_tag
  (self : keygen.Keygen) (j : Std.Usize) (what : Std.U32)
  (piece : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← j + 1#usize
  let i1 ← i % 3#usize
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 111#u8, 112#u8, 101#u8,
        110#u8
        ]))
  let i2 ← lift (UScalar.cast .U32 j)
  let i3 ← 2#u32 * i2
  let i4 ← i3 + what
  let key ← keygen.Keygen.one_use self i1 s i4
  let s1 ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 111#u8, 112#u8, 101#u8,
        110#u8
        ]))
  hash.mac key s1 piece

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::take_t]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.take_t_loop.body
  (piece : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) piece
        i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i
    let v1 := index_mut_back i3
    ok (cont (iter1, v1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::take_t]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.take_t_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (piece : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => keygen.Keygen.take_t_loop.body piece iter1 v1)
    (iter, v)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::take_t]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.take_t
  (self : keygen.Keygen) (value : Slice Std.U8) (tag : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keygen.Keygen)
  := do
  let a ← keygen.Keygen.opening_tag self self.party 1#u32 value
  let s ← lift (Array.to_slice a)
  let b ← keygen.same s tag
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then
    let i ← keygen.S2_LEN
    let r ← keygen.unpack value i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← keygen.S2_LEN
      let v ←
        keygen.Keygen.take_t_loop { start := 0#usize, «end» := i1 } self.t val
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) val
      let s1 := alloc.vec.Vec.deref v
      let (pk, t0) ← keygen.split_public self.rho s1
      let b2 ←
        keygen.Job.Insts.CoreCmpPartialEqJob.eq self.job keygen.Job.Import
      if b2
      then
        let s2 := alloc.vec.Vec.deref pk
        let s3 := alloc.vec.Vec.deref self.pk
        let b3 ← keygen.same s2 s3
        let s4 := alloc.vec.Vec.deref t0
        let s5 := alloc.vec.Vec.deref self.t0
        let b4 ← keygen.same_values s4 s5
        let b5 ← ct.open core.core.marker.CopyBool (b3 && b4)
        if b5
        then ok (core.result.Result.Ok (), { self with t := v, pk, t0 })
        else
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) pk
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) t0
          ok (core.result.Result.Err Abort.Key, { self with t := v })
      else ok (core.result.Result.Ok (), { self with t := v, pk, t0 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self)
  else ok (core.result.Result.Err Abort.Key, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::opening]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.opening
  (self : keygen.Keygen) (j : Std.Usize) (what : Std.U32)
  (piece : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← j + 1#usize
  let i1 ← i % 3#usize
  if self.party = i1
  then alloc.slice.Slice.to_vec core.clone.CloneU8 piece
  else
    let a ← keygen.Keygen.opening_tag self j what piece
    let s ← lift (Array.to_slice a)
    alloc.slice.Slice.to_vec core.clone.CloneU8 s

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::t_openings]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.t_openings_loop0_loop0.body
  (piece : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sum i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) piece
        i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        sum i
    let sum1 := index_mut_back i3
    ok (cont (iter1, sum1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::t_openings]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.t_openings_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U32)
  (piece : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, sum1) => keygen.Keygen.t_openings_loop0_loop0.body piece iter1
      sum1)
    (iter, sum)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::t_openings]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.t_openings_loop0.body
  (j : keygen.Job) (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize)
  (a4 : Array (Array Std.U8 32#usize) 3#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a7 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (a8 : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U32) (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (Array (alloc.vec.Vec Std.U8) 3#usize)) ((alloc.vec.Vec Std.U32)
    × (Array (alloc.vec.Vec Std.U8) 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, out))
  | some j1 =>
    if j1 != i
    then
      let v3 ← Array.index_usize a6 j1
      let s := alloc.vec.Vec.deref v3
      let piece ← keygen.public_piece a8 s
      let b ← alloc.vec.Vec.is_empty Global sum
      if b
      then
        let s1 := alloc.vec.Vec.deref piece
        let sum1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
        let i2 ← keygen.S2_LEN
        let i3 ← keygen.packed i2
        let bytes := alloc.vec.Vec.with_capacity Std.U8 i3
        let s2 := alloc.vec.Vec.deref piece
        let bytes1 ← keygen.pack s2 bytes
        let s3 := alloc.vec.Vec.deref bytes1
        let v4 ←
          keygen.Keygen.opening
            {
              job := j,
              party := i,
              step := i1,
              own := a,
              nonce := a1,
              heard := a2,
              held := a3,
              keys := a4,
              sid := a5,
              pieces := a6,
              work := w,
              rho := a7,
              t := v,
              pk := v1,
              t0 := v2
            } j1 1#u32 s3
        massert (j1 < 3#usize)
        let (v5, index_mut_back) ← Array.index_mut_usize out j1
        let out1 := index_mut_back v5
        let a9 ← Array.update out1 j1 v4
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) piece
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) bytes1
        ok (cont (iter1, sum1, a9))
      else
        let i2 ← keygen.S2_LEN
        let sum1 ←
          keygen.Keygen.t_openings_loop0_loop0
            { start := 0#usize, «end» := i2 } sum piece
        let i3 ← keygen.S2_LEN
        let i4 ← keygen.packed i3
        let bytes := alloc.vec.Vec.with_capacity Std.U8 i4
        let s1 := alloc.vec.Vec.deref piece
        let bytes1 ← keygen.pack s1 bytes
        let s2 := alloc.vec.Vec.deref bytes1
        let v4 ←
          keygen.Keygen.opening
            {
              job := j,
              party := i,
              step := i1,
              own := a,
              nonce := a1,
              heard := a2,
              held := a3,
              keys := a4,
              sid := a5,
              pieces := a6,
              work := w,
              rho := a7,
              t := v,
              pk := v1,
              t0 := v2
            } j1 1#u32 s2
        massert (j1 < 3#usize)
        let (v5, index_mut_back) ← Array.index_mut_usize out j1
        let out1 := index_mut_back v5
        let a9 ← Array.update out1 j1 v4
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) piece
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes) bytes1
        ok (cont (iter1, sum1, a9))
    else ok (cont (iter1, sum, out))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::t_openings]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.t_openings_loop0
  (iter : core.ops.range.Range Std.Usize) (j : keygen.Job) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize)
  (a4 : Array (Array Std.U8 32#usize) 3#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a7 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (a8 : mldsa.ring.Matrix) (sum : alloc.vec.Vec Std.U32)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((alloc.vec.Vec Std.U32) × (Array (alloc.vec.Vec Std.U8) 3#usize))
  := do
  loop
    (fun (iter1, sum1, out1) => keygen.Keygen.t_openings_loop0.body j i i1 a a1
      a2 a3 a4 a5 a6 w a7 v v1 v2 a8 iter1 sum1 out1)
    (iter, sum, out)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::t_openings]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.t_openings
  (self : keygen.Keygen) :
  Result ((Array (alloc.vec.Vec Std.U8) 3#usize) × keygen.Keygen)
  := do
  let a ← mldsa.sample.expand_a mldsa.params.Set.MlDsa65 self.rho
  let out ← keygen.empty
  let (sum, out1) ←
    keygen.Keygen.t_openings_loop0 { start := 0#usize, «end» := 3#usize }
      self.job self.party self.step self.own self.nonce self.heard self.held
      self.keys self.sid self.pieces self.work self.rho self.t self.pk 
      self.t0 a (alloc.vec.Vec.new Std.U32) out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.t
  ok (out1, { self with t := sum })

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::last_piece]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.last_piece_loop.body
  (me : Std.Usize) (w : keygen.Work) (d : Std.Usize)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U8) 3#usize)) (keygen.Work × (Array (alloc.vec.Vec Std.U8) 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, t))
  | some j =>
    if j = d
    then
      if me != d
      then
        let v ← Array.index_usize w.early d
        let s := alloc.vec.Vec.deref v
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        massert (j < 3#usize)
        let (v2, index_mut_back) ← Array.index_mut_usize t j
        let t1 := index_mut_back v2
        let a ← Array.update t1 j v1
        ok (cont (iter1, a))
      else
        if j != me
        then
          let v ← Array.index_usize parts j
          let s := alloc.vec.Vec.deref v
          let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
          massert (j < 3#usize)
          let (v2, index_mut_back) ← Array.index_mut_usize t j
          let t1 := index_mut_back v2
          let a ← Array.update t1 j v1
          ok (cont (iter1, a))
        else ok (cont (iter1, t))
    else
      if j != me
      then
        let v ← Array.index_usize parts j
        let s := alloc.vec.Vec.deref v
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        massert (j < 3#usize)
        let (v2, index_mut_back) ← Array.index_mut_usize t j
        let t1 := index_mut_back v2
        let a ← Array.update t1 j v1
        ok (cont (iter1, a))
      else ok (cont (iter1, t))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::last_piece]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.last_piece_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize) (w : keygen.Work)
  (d : Std.Usize) (parts : Array (alloc.vec.Vec Std.U8) 3#usize)
  (t : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (keygen.Work × (Array (alloc.vec.Vec Std.U8) 3#usize))
  := do
  loop
    (fun (iter1, t1) => keygen.Keygen.last_piece_loop.body me w d parts iter1
      t1)
    (iter, t)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::last_piece]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.last_piece
  (self : keygen.Keygen) (roles : Roles)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result Unit Abort) × keygen.Keygen)
  := do
  let t ← keygen.empty
  let (w, t1) ←
    keygen.Keygen.last_piece_loop { start := 0#usize, «end» := 3#usize }
      self.party self.work roles.dealer parts t
  let i ← self.party + 1#usize
  let i1 ← i % 3#usize
  let v ← Array.index_usize t1 i1
  let s := alloc.vec.Vec.deref v
  let i2 ← self.party + 2#usize
  let i3 ← i2 % 3#usize
  let v1 ← Array.index_usize t1 i3
  let s1 := alloc.vec.Vec.deref v1
  let (taken, self1) ← keygen.Keygen.take_t { self with work := w } s s1
  let _ ← keygen.wipe t1
  ok (taken, self1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::rho_piece]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.rho_piece
  (self : keygen.Keygen) (j : Std.Usize) : Result (Array Std.U8 32#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 114#u8, 104#u8, 111#u8
        ]))
  keygen.Keygen.one_use self j s 0#u32

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::take_rho]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.take_rho_loop.body
  (value : Slice Std.U8) (first : Array Std.U8 32#usize)
  (second : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize value i
    let i2 ← Array.index_usize first i
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← Array.index_usize second i
    let i5 ← lift (i3 ^^^ i4)
    let a1 ← Array.update a i i5
    ok (cont (iter1, a1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::take_rho]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.take_rho_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (value : Slice Std.U8) (first : Array Std.U8 32#usize)
  (second : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, a1) => keygen.Keygen.take_rho_loop.body value first second
      iter1 a1)
    (iter, a)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::take_rho]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.take_rho
  (self : keygen.Keygen) (value : Slice Std.U8) (tag : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keygen.Keygen)
  := do
  let a ← keygen.Keygen.opening_tag self self.party 0#u32 value
  let s ← lift (Array.to_slice a)
  let b ← keygen.same s tag
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then
    let i ← self.party + 1#usize
    let i1 ← i % 3#usize
    let first ← keygen.Keygen.rho_piece self i1
    let i2 ← self.party + 2#usize
    let i3 ← i2 % 3#usize
    let second ← keygen.Keygen.rho_piece self i3
    let a1 ←
      keygen.Keygen.take_rho_loop { start := 0#usize, «end» := 32#usize }
        self.rho value first second
    let s1 ← lift (Array.to_slice a1)
    ct.open_slice core.marker.CopyU8 s1
    ok (core.result.Result.Ok (), { self with rho := a1 })
  else ok (core.result.Result.Err Abort.Key, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::signers_open]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.signers_open
  (self : keygen.Keygen) (roles : Roles)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  if self.party = roles.dealer
  then let a ← keygen.empty
       ok (core.result.Result.Ok a, self)
  else
    let rho ← keygen.empty
    let v ← Array.index_usize parts roles.dealer
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := keygen.TAG }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    massert (roles.dealer < 3#usize)
    let (v2, index_mut_back) ← Array.index_mut_usize rho roles.dealer
    let rho1 := index_mut_back v2
    let rho2 ← Array.update rho1 roles.dealer v1
    let i ← 3#usize - roles.dealer
    let i1 ← i - self.party
    let v3 ← Array.index_usize self.work.early i1
    let s1 := alloc.vec.Vec.deref v3
    let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let i2 ← 3#usize - roles.dealer
    let i3 ← i2 - self.party
    massert (i3 < 3#usize)
    let (v5, index_mut_back1) ← Array.index_mut_usize rho2 i3
    let rho3 := index_mut_back1 v5
    let rho4 ← Array.update rho3 i3 v4
    let i4 ← self.party + 1#usize
    let i5 ← i4 % 3#usize
    let v6 ← Array.index_usize rho4 i5
    let s2 := alloc.vec.Vec.deref v6
    let i6 ← self.party + 2#usize
    let i7 ← i6 % 3#usize
    let v7 ← Array.index_usize rho4 i7
    let s3 := alloc.vec.Vec.deref v7
    let (taken, self1) ← keygen.Keygen.take_rho self s2 s3
    let _ ← keygen.wipe rho4
    let cf ← core.result.Result.Insts.CoreOpsTry.branch taken
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v8 ← Array.index_usize parts roles.dealer
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v8 { start := keygen.TAG }
      let v9 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
      massert (roles.dealer < 3#usize)
      let (v10, index_mut_back2) ←
        Array.index_mut_usize self1.work.early roles.dealer
      let a := index_mut_back2 v10
      let a1 ← Array.update a roles.dealer v9
      let (a2, self2) ←
        keygen.Keygen.t_openings
          { self1 with work := { self1.work with early := a1 } }
      ok (core.result.Result.Ok a2, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame Abort)
          residual
      ok (r, self1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::rho_openings]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.rho_openings_loop.body
  (self : keygen.Keygen) (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U8) 3#usize)) (Array (alloc.vec.Vec Std.U8) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != self.party
    then
      let a ← keygen.Keygen.rho_piece self j
      let s ← lift (Array.to_slice a)
      let v ← keygen.Keygen.opening self j 0#u32 s
      massert (j < 3#usize)
      let (v1, index_mut_back) ← Array.index_mut_usize out j
      let out1 := index_mut_back v1
      let a1 ← Array.update out1 j v
      ok (cont (iter1, a1))
    else ok (cont (iter1, out))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::rho_openings]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.rho_openings_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (Array (alloc.vec.Vec Std.U8) 3#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.Keygen.rho_openings_loop.body self iter1 out1)
    (iter, out)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::rho_openings]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.rho_openings
  (self : keygen.Keygen) : Result (Array (alloc.vec.Vec Std.U8) 3#usize) := do
  let out ← keygen.empty
  keygen.Keygen.rho_openings_loop { start := 0#usize, «end» := 3#usize } self
    out

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::dealer_opens]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.dealer_opens_loop.body
  (rho : Array (alloc.vec.Vec Std.U8) 3#usize)
  (t : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U8) 3#usize)) (Array (alloc.vec.Vec Std.U8) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Array.index_usize rho j
    let s := alloc.vec.Vec.deref v
    let v1 ← Array.index_usize t j
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← keygen.joined s s1
    massert (j < 3#usize)
    let (v3, index_mut_back) ← Array.index_mut_usize out j
    let out1 := index_mut_back v3
    let a ← Array.update out1 j v2
    ok (cont (iter1, a))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::dealer_opens]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.dealer_opens_loop
  (iter : core.ops.range.Range Std.Usize)
  (rho : Array (alloc.vec.Vec Std.U8) 3#usize)
  (t : Array (alloc.vec.Vec Std.U8) 3#usize)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (Array (alloc.vec.Vec Std.U8) 3#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.Keygen.dealer_opens_loop.body rho t iter1
      out1)
    (iter, out)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::dealer_opens]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.dealer_opens
  (self : keygen.Keygen) (roles : Roles)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  if self.party != roles.dealer
  then
    let i ← 3#usize - roles.dealer
    let other ← i - self.party
    let v ← Array.index_usize parts other
    let s := alloc.vec.Vec.deref v
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    massert (other < 3#usize)
    let (v2, index_mut_back) ← Array.index_mut_usize self.work.early other
    let a := index_mut_back v2
    let a1 ← Array.update a other v1
    let a2 ← keygen.empty
    ok (core.result.Result.Ok a2,
      { self with work := { self.work with early := a1 } })
  else
    let i ← self.party + 1#usize
    let i1 ← i % 3#usize
    let v ← Array.index_usize parts i1
    let s := alloc.vec.Vec.deref v
    let i2 ← self.party + 2#usize
    let i3 ← i2 % 3#usize
    let v1 ← Array.index_usize parts i3
    let s1 := alloc.vec.Vec.deref v1
    let (r, self1) ← keygen.Keygen.take_rho self s s1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let rho ← keygen.Keygen.rho_openings self1
      let (t, self2) ← keygen.Keygen.t_openings self1
      let out ← keygen.empty
      let out1 ←
        keygen.Keygen.dealer_opens_loop { start := 0#usize, «end» := 3#usize }
          rho t out
      let _ ← keygen.wipe rho
      let _ ← keygen.wipe t
      ok (core.result.Result.Ok out1, self2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame Abort)
          residual
      ok (r1, self1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::agree]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.agree
  (self : keygen.Keygen) (p : Std.Usize) (theirs : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len theirs
  let i1 ← keygen.FINAL
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← field.Fq11.Insts.NunatakFieldFieldU32.BYTES
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) theirs
        { «end» := i2 }
    let o ← field.Fq11.Insts.NunatakFieldFieldU32.from_bytes s
    let i3 ← field.Fq11.Insts.NunatakFieldFieldU32.BYTES
    let i4 ← 2#usize * i3
    let i5 ← field.Fq11.Insts.NunatakFieldFieldU32.BYTES
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) theirs { start := i5, «end» := i4 }
    let o1 ← field.Fq11.Insts.NunatakFieldFieldU32.from_bytes s1
    let i6 ← field.Fq11.Insts.NunatakFieldFieldU32.BYTES
    let i7 ← 2#usize * i6
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) theirs
        { start := i7 }
    let o2 ← field.Fq11.Insts.NunatakFieldFieldU32.from_bytes s2
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some a =>
      match o1 with
      | none => ok (core.result.Result.Err Abort.Malformed)
      | some z =>
        match o2 with
        | none => ok (core.result.Result.Err Abort.Malformed)
        | some last =>
          let mine ← Array.index_usize self.work.finals p
          let f ← ct.open field.Fq11.Insts.CoreMarkerCopy last
          let f1 ← Array.index_usize mine 2#usize
          let f2 ← ct.open field.Fq11.Insts.CoreMarkerCopy f1
          let b ←
            core.cmp.PartialEq.ne.trait_default
              field.Fq11.Insts.CoreCmpPartialEqFq11 f f2
          if b
          then ok (core.result.Result.Err Abort.Proof)
          else
            let f3 ← Array.index_usize mine 0#usize
            let f4 ← Array.index_usize mine 1#usize
            proof.accept field.Fq11.Insts.NunatakFieldFieldU32 f3 a f4 z

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::close]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.close_loop0.body
  (iter : core.ops.range.Range Std.Usize) (w : keygen.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Work)
    keygen.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let (v, index_mut_back) ← Array.index_mut_usize w.digits i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let a := index_mut_back v1
    ok (cont (iter1, { w with digits := a }))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::close]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.close_loop0
  (iter : core.ops.range.Range Std.Usize) (w : keygen.Work) :
  Result keygen.Work
  := do
  loop
    (fun (iter1, w1) => keygen.Keygen.close_loop0.body iter1 w1)
    (iter, w)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::close]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.close_loop1.body
  (iter : core.ops.range.Range Std.Usize) (w : keygen.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Work)
    keygen.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let (v, index_mut_back) ← Array.index_mut_usize w.digits i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let a := index_mut_back v1
    ok (cont (iter1, { w with digits := a }))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::close]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.close_loop1
  (iter : core.ops.range.Range Std.Usize) (w : keygen.Work) :
  Result keygen.Work
  := do
  loop
    (fun (iter1, w1) => keygen.Keygen.close_loop1.body iter1 w1)
    (iter, w)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::close]: loop body 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.close_loop2.body
  (iter : core.ops.range.Range Std.Usize) (w : keygen.Work) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Work)
    keygen.Work)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let (v, index_mut_back) ← Array.index_mut_usize w.digits i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let a := index_mut_back v1
    ok (cont (iter1, { w with digits := a }))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::close]: loop 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.close_loop2
  (iter : core.ops.range.Range Std.Usize) (w : keygen.Work) :
  Result keygen.Work
  := do
  loop
    (fun (iter1, w1) => keygen.Keygen.close_loop2.body iter1 w1)
    (iter, w)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::close]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.close
  (self : keygen.Keygen) (roles : Roles)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result Unit Abort) × keygen.Keygen)
  := do
  if self.party = roles.dealer
  then
    let v ← Array.index_usize parts roles.first
    let s := alloc.vec.Vec.deref v
    let r ← keygen.Keygen.agree self 2#usize s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let w ←
        keygen.Keygen.close_loop0 { start := 0#usize, «end» := 3#usize }
          self.work
      let v1 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) w.dealt1
      let v2 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) w.dealt2
      let v3 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) w.d1
      ok (core.result.Result.Ok (),
        { self with work := { w with dealt1 := v1, dealt2 := v2, d1 := v3 } })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self)
  else
    if self.party = roles.first
    then
      let v ← Array.index_usize parts roles.dealer
      let s := alloc.vec.Vec.deref v
      let r ← keygen.Keygen.agree self 2#usize s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let w ←
          keygen.Keygen.close_loop1 { start := 0#usize, «end» := 3#usize }
            self.work
        let v1 ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) w.dealt1
        let v2 ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) w.dealt2
        let v3 ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) w.d1
        ok (core.result.Result.Ok (),
          { self with work := { w with dealt1 := v1, dealt2 := v2, d1 := v3 } })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, self)
    else
      let w ←
        keygen.Keygen.close_loop2 { start := 0#usize, «end» := 3#usize }
          self.work
      let v ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) w.dealt1
      let v1 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) w.dealt2
      let v2 ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) w.d1
      ok (core.result.Result.Ok (),
        { self with work := { w with dealt1 := v, dealt2 := v1, d1 := v2 } })

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::final_bytes]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.final_bytes_loop.body
  (self : keygen.Keygen) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (buffer : Array Std.U8 33#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 33#usize)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize self.work.finals p
    let f ← Array.index_usize a i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut buffer)
    let s1 ← field.Fq11.Insts.NunatakFieldFieldU32.to_bytes f s
    let buffer1 := to_slice_mut_back s1
    let s2 ← lift (Array.to_slice buffer1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2
    ok (cont (iter1, out1, buffer1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::final_bytes]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.final_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (p : Std.Usize) (out : alloc.vec.Vec Std.U8) (buffer : Array Std.U8 33#usize)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, buffer1) => keygen.Keygen.final_bytes_loop.body self p
      iter1 out1 buffer1)
    (iter, out, buffer)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::final_bytes]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.final_bytes
  (self : keygen.Keygen) (p : Std.Usize) : Result (alloc.vec.Vec Std.U8) := do
  let i ← keygen.FINAL
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let buffer := Array.repeat 33#usize 0#u8
  keygen.Keygen.final_bytes_loop { start := 0#usize, «end» := 3#usize } self p
    out buffer

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::proof_stream]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.proof_stream
  (self : keygen.Keygen) (prover : Std.Usize) (verifier : Std.Usize)
  (p : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let i ← 3#usize - prover
  let i1 ← i - verifier
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 112#u8, 114#u8, 111#u8,
        111#u8, 102#u8
        ]))
  let i2 ← lift (UScalar.cast .U32 p)
  keygen.Keygen.seed self i1 s i2

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::salt]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.salt
  (self : keygen.Keygen) (prover : Std.Usize) (second : Std.Usize)
  (p : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← 3#usize - prover
  let i1 ← i - second
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 115#u8, 97#u8, 108#u8,
        116#u8
        ]))
  let i2 ← lift (UScalar.cast .U32 p)
  let one ← keygen.Keygen.one_use self i1 s i2
  let b ← keygen.signer self.job prover
  if b
  then
    let salt := Array.repeat 32#usize 0#u8
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut salt)
    let a ← Array.index_usize self.held prover
    let s2 ← lift (Array.to_slice a)
    let a1 ← hash.digest one s2
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
        { «end» := 32#usize }
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s3
    ok (to_slice_mut_back s4)
  else ok one

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::verify_second]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.verify_second_loop.body
  (a : Array Std.U8 64#usize) (p : Std.Usize) (message : Slice Std.U8)
  (salt : Array Std.U8 32#usize) (sizes : Array Std.Usize 5#usize)
  (iter : core.ops.range.Range Std.Usize) (chain : alloc.vec.Vec Std.U8)
  (with_prover : mldsa.keccak.Stream) (state : proof.Second field.Fq11 Std.U32)
  («at» : Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × mldsa.keccak.Stream × (proof.Second field.Fq11 Std.U32) ×
    Std.Usize × Bool) ((alloc.vec.Vec Std.U8) × (proof.Second field.Fq11
    Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (chain, state, ok1))
  | some level =>
    let i ← Array.index_usize sizes level
    let i1 ← «at» + i
    let part ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) message { start := «at», «end» := i1 }
    let s := alloc.vec.Vec.deref chain
    let c ← keygen.coin a s level
    let (r, state1, with_prover1) ←
      proof.Second.level field.Fq11.Insts.NunatakFieldFieldU32 state c part
        with_prover
    let b ← core.result.Result.is_ok r
    let i2 ← level + 1#usize
    let a1 ← keygen.named_digest salt a p i2 part
    let s1 ← lift (Array.to_slice a1)
    let chain1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 chain s1
    let i3 ← Array.index_usize sizes level
    let at1 ← «at» + i3
    ok (cont (iter1, chain1, with_prover1, state1, at1, ok1 && b))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::verify_second]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.verify_second_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (p : Std.Usize) (message : Slice Std.U8) (salt : Array Std.U8 32#usize)
  (chain : alloc.vec.Vec Std.U8) (with_prover : mldsa.keccak.Stream)
  (state : proof.Second field.Fq11 Std.U32) (sizes : Array Std.Usize 5#usize)
  («at» : Std.Usize) (ok1 : Bool) :
  Result ((alloc.vec.Vec Std.U8) × (proof.Second field.Fq11 Std.U32) × Bool)
  := do
  loop
    (fun (iter1, chain1, with_prover1, state1, at1, ok2) =>
      keygen.Keygen.verify_second_loop.body a p message salt sizes iter1 chain1
      with_prover1 state1 at1 ok2)
    (iter, chain, with_prover, state, «at», ok1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::verify_second]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.verify_second
  (self : keygen.Keygen) (roles : Roles) (p : Std.Usize) (v : Slice Std.U32)
  (l2 : Slice Std.U32) (message : Slice Std.U8) (statement_len : Std.Usize) :
  Result ((core.result.Result Unit Abort) × keygen.Keygen)
  := do
  let (prover, _, _) ← keygen.parties roles p
  let salt ← keygen.Keygen.salt self prover self.party p
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) message { «end» := statement_len }
  let chain ← keygen.start_chain self.sid p salt s
  let with_prover ← keygen.Keygen.proof_stream self prover self.party p
  let s1 ← keygen.shape p
  let r ← proof.Second.new field.Fq11.Insts.NunatakFieldFieldU32 s1 v l2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let sizes ← keygen.level_sizes p
    let (chain1, state, ok1) ←
      keygen.Keygen.verify_second_loop
        { start := 0#usize, «end» := params.LEVELS } self.sid p message salt
        chain with_prover val sizes statement_len true
    if ok1
    then
      let s2 := alloc.vec.Vec.deref chain1
      let last ← keygen.last_coin self.sid s2
      let r1 ←
        proof.Second.finish field.Fq11.Insts.NunatakFieldFieldU32 state last
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (a, z) := val1
        let a1 ←
          Array.update self.work.finals p (Array.make 3#usize [ a, z, last ] :
            Array field.Fq11 3#usize)
        massert (p < 3#usize)
        let (v1, index_mut_back) ← Array.index_mut_usize self.work.chains p
        let a2 := index_mut_back v1
        let a3 ← Array.update a2 p chain1
        ok (core.result.Result.Ok (),
          { self with work := { self.work with finals := a1, chains := a3 } })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, self)
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) chain1
      ok (core.result.Result.Err Abort.Malformed, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::verify_first]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.verify_first_loop.body
  (a : Array Std.U8 64#usize) (digests : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (with_prover : mldsa.keccak.Stream)
  (state : proof.First field.Fq11 Std.U32) (chain : alloc.vec.Vec Std.U8)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (proof.First field.Fq11 Std.U32) × (alloc.vec.Vec Std.U8) × Bool)
    ((proof.First field.Fq11 Std.U32) × (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (state, chain, ok1))
  | some level =>
    let i ← keygen.DIGEST * level
    let i1 ← level + 1#usize
    let i2 ← keygen.DIGEST * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) digests { start := i, «end» := i2 }
    let chain1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 chain s
    let s1 := alloc.vec.Vec.deref chain1
    let c ← keygen.coin a s1 level
    let (r, state1, with_prover1) ←
      proof.First.level field.Fq11.Insts.NunatakFieldFieldU32 state c
        with_prover
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, with_prover1, state1, chain1, ok1 && b))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::verify_first]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.verify_first_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (digests : Slice Std.U8) (with_prover : mldsa.keccak.Stream)
  (state : proof.First field.Fq11 Std.U32) (chain : alloc.vec.Vec Std.U8)
  (ok1 : Bool) :
  Result ((proof.First field.Fq11 Std.U32) × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, with_prover1, state1, chain1, ok2) =>
      keygen.Keygen.verify_first_loop.body a digests iter1 with_prover1 state1
      chain1 ok2)
    (iter, with_prover, state, chain, ok1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::verify_first]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.verify_first
  (self : keygen.Keygen) (roles : Roles) (p : Std.Usize) (u : Slice Std.U32)
  (l1 : Slice Std.U32) (digests : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × keygen.Keygen)
  := do
  let (prover, _, _) ← keygen.parties roles p
  let with_prover ← keygen.Keygen.proof_stream self prover self.party p
  let s ← keygen.shape p
  let r ← proof.First.new field.Fq11.Insts.NunatakFieldFieldU32 s u l1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← keygen.CHAIN
    let chain := alloc.vec.Vec.with_capacity Std.U8 i
    let (state, chain1, ok1) ←
      keygen.Keygen.verify_first_loop
        { start := 0#usize, «end» := params.LEVELS } self.sid digests
        with_prover val chain true
    if ok1
    then
      let i1 ← keygen.DIGEST * params.LEVELS
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) digests
          { start := i1 }
      let chain2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 chain1 s1
      let s2 := alloc.vec.Vec.deref chain2
      let last ← keygen.last_coin self.sid s2
      let r1 ←
        proof.First.finish field.Fq11.Insts.NunatakFieldFieldU32 state last
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (a, z) := val1
        let a1 ←
          Array.update self.work.finals p (Array.make 3#usize [ a, z, last ] :
            Array field.Fq11 3#usize)
        massert (p < 3#usize)
        let (v, index_mut_back) ← Array.index_mut_usize self.work.chains p
        let a2 := index_mut_back v
        let a3 ← Array.update a2 p chain2
        ok (core.result.Result.Ok (),
          { self with work := { self.work with finals := a1, chains := a3 } })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, self)
    else ok (core.result.Result.Err Abort.Proof, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::settle]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.settle
  (self : keygen.Keygen) (roles : Roles)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  let out ← keygen.empty
  let from_e2 ← Array.index_usize parts roles.second
  if self.party = roles.dealer
  then
    let i ← keygen.CHAIN
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) from_e2 { start := i }
    let r ← keygen.Keygen.agree self 1#usize s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 := alloc.vec.Vec.deref self.work.dealt2
      let v ← keygen.dealt_factors s1
      let u ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
      let i1 ← Roles.b roles
      let v1 ← Array.index_usize self.pieces i1
      let s2 := alloc.vec.Vec.deref v1
      let v2 ← keygen.negated s2
      let l1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) u
      let s3 := alloc.vec.Vec.deref v3
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) l1
      let s4 := alloc.vec.Vec.deref v4
      let i2 ← keygen.CHAIN
      let s5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) from_e2 { «end» := i2 }
      let (r1, self1) ← keygen.Keygen.verify_first self roles 2#usize s3 s4 s5
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v5 ← keygen.Keygen.final_bytes self1 2#usize
        massert (roles.first < 3#usize)
        let (v6, index_mut_back) ← Array.index_mut_usize out roles.first
        let out1 := index_mut_back v6
        let out2 ← Array.update out1 roles.first v5
        ok (core.result.Result.Ok out2, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r2, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame Abort)
          residual
      ok (r1, self)
  else
    if self.party = roles.first
    then
      let body ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) from_e2 { start := keygen.HELD }
      let i ← keygen.COEFFS
      let i1 ← keygen.packed i
      let i2 ← keygen.levels_len 2#usize
      let n ← i1 + i2
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
          { start := n }
      let r ← keygen.Keygen.agree self 0#usize s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i3 ← keygen.COEFFS
        let i4 ← keygen.packed i3
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
            { «end» := i4 }
        let i5 ← keygen.COEFFS
        let r1 ← keygen.unpack s1 i5
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let d2 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) val
          let i6 ← Roles.c roles
          let v ← Array.index_usize self.work.digits i6
          let s2 := alloc.vec.Vec.deref v
          let v1 ← keygen.digit_factors s2
          let v2 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
          let v3 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) d2
          let s3 := alloc.vec.Vec.deref v3
          let v4 ← keygen.negated s3
          let l2 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v4
          let v5 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) v2
          let s4 := alloc.vec.Vec.deref v5
          let v6 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) l2
          let s5 := alloc.vec.Vec.deref v6
          let s6 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) body
              { «end» := n }
          let i7 ← keygen.COEFFS
          let i8 ← keygen.packed i7
          let (r2, self1) ←
            keygen.Keygen.verify_second self roles 2#usize s4 s5 s6 i8
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s7 := alloc.vec.Vec.deref self1.work.d1
            let v7 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) d2
            let s8 := alloc.vec.Vec.deref v7
            let i9 ← Roles.c roles
            let v8 ← Array.index_usize self1.work.digits i9
            let s9 := alloc.vec.Vec.deref v8
            let v9 ← keygen.third_piece s7 s8 s9
            let i10 ← Roles.c roles
            massert (i10 < 3#usize)
            let (v10, index_mut_back) ← Array.index_mut_usize self1.pieces i10
            let a := index_mut_back v10
            let a1 ← Array.update a i10 v9
            let v11 ←
              keygen.Keygen.final_bytes { self1 with pieces := a1 } 2#usize
            massert (roles.dealer < 3#usize)
            let (v12, index_mut_back1) ← Array.index_mut_usize out roles.dealer
            let out1 := index_mut_back1 v12
            let out2 ← Array.update out1 roles.dealer v11
            ok (core.result.Result.Ok out2, { self1 with pieces := a1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
                Abort) residual
            ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
              Abort) residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r1, self)
    else
      let v ← Array.index_usize parts roles.first
      let s := alloc.vec.Vec.deref v
      let r ← keygen.Keygen.agree self 0#usize s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v1 ← Array.index_usize parts roles.dealer
        let s1 := alloc.vec.Vec.deref v1
        let r1 ← keygen.Keygen.agree self 1#usize s1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok out, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
              Abort) residual
          ok (r2, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r1, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::prove]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.prove_loop.body
  (a : Array Std.U8 64#usize) (p : Std.Usize) (salt : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (with_first : mldsa.keccak.Stream)
  (with_second : mldsa.keccak.Stream) (chain : alloc.vec.Vec Std.U8)
  (state : proof.Prover field.Fq11 Std.U32) (levels : alloc.vec.Vec Std.U8)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    mldsa.keccak.Stream × (alloc.vec.Vec Std.U8) × (proof.Prover field.Fq11
    Std.U32) × (alloc.vec.Vec Std.U8) × Bool) ((alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (chain, levels, ok1))
  | some level =>
    let s := alloc.vec.Vec.deref chain
    let c ← keygen.coin a s level
    let (r, state1, with_first1, with_second1) ←
      proof.Prover.level field.Fq11.Insts.NunatakFieldFieldU32 state c
        with_first with_second
    match r with
    | core.result.Result.Ok bytes =>
      let i ← level + 1#usize
      let s1 := alloc.vec.Vec.deref bytes
      let a1 ← keygen.named_digest salt a p i s1
      let s2 ← lift (Array.to_slice a1)
      let chain1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 chain s2
      let s3 := alloc.vec.Vec.deref bytes
      let levels1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 levels s3
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) bytes
      ok (cont (iter1, with_first1, with_second1, chain1, state1, levels1,
        ok1))
    | core.result.Result.Err _ =>
      ok (cont (iter1, with_first1, with_second1, chain, state1, levels,
        false))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::prove]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.prove_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (p : Std.Usize) (salt : Array Std.U8 32#usize)
  (with_first : mldsa.keccak.Stream) (with_second : mldsa.keccak.Stream)
  (chain : alloc.vec.Vec Std.U8) (state : proof.Prover field.Fq11 Std.U32)
  (levels : alloc.vec.Vec Std.U8) (ok1 : Bool) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, with_first1, with_second1, chain1, state1, levels1, ok2) =>
      keygen.Keygen.prove_loop.body a p salt iter1 with_first1 with_second1
      chain1 state1 levels1 ok2)
    (iter, with_first, with_second, chain, state, levels, ok1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::prove]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.prove
  (self : keygen.Keygen) (roles : Roles) (p : Std.Usize) (u : Slice Std.U32)
  (v : Slice Std.U32) (statement : Slice Std.U8) :
  Result (core.result.Result keygen.Messages Abort)
  := do
  let (prover, first, second) ← keygen.parties roles p
  let salt ← keygen.Keygen.salt self prover second p
  let with_first ← keygen.Keygen.proof_stream self prover first p
  let with_second ← keygen.Keygen.proof_stream self prover second p
  let chain ← keygen.start_chain self.sid p salt statement
  let s ← keygen.shape p
  let r ← proof.Prover.new field.Fq11.Insts.NunatakFieldFieldU32 s u v
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← keygen.levels_len p
    let levels := alloc.vec.Vec.with_capacity Std.U8 i
    let (chain1, levels1, ok1) ←
      keygen.Keygen.prove_loop { start := 0#usize, «end» := params.LEVELS }
        self.sid p salt with_first with_second chain val levels true
    if ok1
    then ok (core.result.Result.Ok { digests := chain1, levels := levels1 })
    else ok (core.result.Result.Err Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      keygen.Messages (core.convert.FromSame Abort) residual

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::digits]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.digits_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (i, stream1) ← hash.below stream 3#u32 3#u32
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, stream1, out1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::digits]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.digits_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, stream1, out1) => keygen.Keygen.digits_loop.body iter1 stream1
      out1)
    (iter, stream, out)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::digits]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.digits
  (self : keygen.Keygen) (j : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 100#u8, 105#u8, 103#u8,
        105#u8, 116#u8
        ]))
  let stream ← keygen.Keygen.seed self j s 0#u32
  let i ← keygen.DIGITS
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← keygen.DIGITS
  keygen.Keygen.digits_loop { start := 0#usize, «end» := i1 } stream out

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::uniform]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.uniform_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (i, stream1) ← hash.below_q stream
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, stream1, out1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::uniform]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.uniform_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, stream1, out1) => keygen.Keygen.uniform_loop.body iter1
      stream1 out1)
    (iter, stream, out)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::uniform]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.uniform
  (self : keygen.Keygen) (j : Std.Usize) (label : Slice Std.U8)
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let stream ← keygen.Keygen.seed self j label 0#u32
  let out := alloc.vec.Vec.with_capacity Std.U32 count
  keygen.Keygen.uniform_loop { start := 0#usize, «end» := count } stream out

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::held_digest]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.held_digest
  (self : keygen.Keygen) (seed : Std.Usize) (dealt : Slice Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 104#u8, 101#u8, 108#u8,
        100#u8
        ]))
  let key ← keygen.Keygen.one_use self seed s 0#u32
  let i ← keygen.DEALT
  let i1 ← keygen.packed i
  let i2 ← 32#usize + i1
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i2
  let s1 ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 104#u8, 101#u8, 108#u8,
        100#u8
        ]))
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let bytes2 ← keygen.pack dealt bytes1
  let s2 := alloc.vec.Vec.deref bytes2
  let out ← hash.digest key s2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes2
  ok out

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::second_signer]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.second_signer
  (self : keygen.Keygen) (roles : Roles)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  let b ← Roles.b roles
  let c ← Roles.c roles
  let from_d ← Array.index_usize parts roles.dealer
  let v ← Array.index_usize parts roles.first
  let from_e1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := keygen.HELD }
  let i ← keygen.DEALT
  let i1 ← keygen.packed i
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      from_d { «end» := i1 }
  let i2 ← keygen.DEALT
  let r ← keygen.unpack s i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let dealt2 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) val
    let i3 ← keygen.COEFFS
    let i4 ← keygen.packed i3
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) from_e1
        { «end» := i4 }
    let i5 ← keygen.COEFFS
    let r1 ← keygen.unpack s1 i5
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let d1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) val1
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) dealt2
      let s2 := alloc.vec.Vec.deref v1
      let a ← keygen.Keygen.held_digest self b s2
      let a1 ← Array.update self.held self.party a
      let v2 ← keygen.Keygen.digits { self with held := a1 } c
      let xc ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
      let v3 ← keygen.Keygen.digits { self with held := a1 } b
      let xb ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) xb
      let s3 := alloc.vec.Vec.deref v4
      let v5 ← keygen.bits_second s3
      let bits ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v5
      let v6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) dealt2
      let s4 := alloc.vec.Vec.deref v6
      let v7 ← keygen.negated s4
      let l2 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v7
      let v8 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) bits
      let s5 := alloc.vec.Vec.deref v8
      let v9 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) l2
      let s6 := alloc.vec.Vec.deref v9
      let s7 := alloc.vec.Vec.deref from_d
      let i6 ← keygen.DEALT
      let i7 ← keygen.packed i6
      let (r2, self1) ←
        keygen.Keygen.verify_second { self with held := a1 } roles 0#usize s5
          s6 s7 i7
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v10 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) xc
        let s8 := alloc.vec.Vec.deref v10
        let v11 ← keygen.digit_factors s8
        let v12 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v11
        let v13 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) d1
        let s9 := alloc.vec.Vec.deref v13
        let v14 ← keygen.negated s9
        let l21 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v14
        let v15 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) v12
        let s10 := alloc.vec.Vec.deref v15
        let v16 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) l21
        let s11 := alloc.vec.Vec.deref v16
        let i8 ← keygen.COEFFS
        let i9 ← keygen.packed i8
        let (r3, self2) ←
          keygen.Keygen.verify_second self1 roles 1#usize s10 s11 from_e1 i9
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s12 ←
            lift (Array.to_slice
              (Array.make 20#usize [
                110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8,
                107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 112#u8,
                105#u8, 101#u8, 99#u8, 101#u8
                ]))
          let i10 ← keygen.COEFFS
          let v17 ← keygen.Keygen.uniform self2 b s12 i10
          massert (b < 3#usize)
          let (v18, index_mut_back) ← Array.index_mut_usize self2.pieces b
          let a2 := index_mut_back v18
          let a3 ← Array.update a2 b v17
          let v19 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) dealt2
          let s13 := alloc.vec.Vec.deref v19
          let v20 ← keygen.dealt_factors s13
          let u ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v20
          let v21 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) u
          let s14 := alloc.vec.Vec.deref v21
          let v22 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) v12
          let s15 := alloc.vec.Vec.deref v22
          let v23 ← Array.index_usize a3 b
          let s16 := alloc.vec.Vec.deref v23
          let v24 ← keygen.signer_values s14 s15 s16
          let d2 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v24
          let v25 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) d1
          let s17 := alloc.vec.Vec.deref v25
          let v26 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) d2
          let s18 := alloc.vec.Vec.deref v26
          let v27 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) xc
          let s19 := alloc.vec.Vec.deref v27
          let v28 ← keygen.third_piece s17 s18 s19
          massert (c < 3#usize)
          let (v29, index_mut_back1) ← Array.index_mut_usize a3 c
          let a4 := index_mut_back1 v29
          let a5 ← Array.update a4 c v28
          let i11 ← keygen.length self2.job 3#usize self2.party roles.first
          let body := alloc.vec.Vec.with_capacity Std.U8 i11
          let a6 ← Array.index_usize self2.held self2.party
          let s20 ← lift (Array.to_slice a6)
          let body1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s20
          let v30 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) d2
          let s21 := alloc.vec.Vec.deref v30
          let body2 ← keygen.pack s21 body1
          let v31 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) u
          let s22 := alloc.vec.Vec.deref v31
          let v32 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) v12
          let s23 := alloc.vec.Vec.deref v32
          let s24 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) body2 { start := keygen.HELD }
          let r4 ←
            keygen.Keygen.prove { self2 with pieces := a5 } roles 2#usize s22
              s23 s24
          match r4 with
          | core.result.Result.Ok proof1 =>
            let s25 := alloc.vec.Vec.deref proof1.levels
            let body3 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body2 s25
            let v33 ←
              keygen.Keygen.final_bytes { self2 with pieces := a5 } 0#usize
            let z ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v33
            let v34 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z
            let s26 := alloc.vec.Vec.deref v34
            let body4 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body3 s26
            let out ← keygen.empty
            let s27 := alloc.vec.Vec.deref proof1.digests
            let v35 ←
              keygen.Keygen.final_bytes { self2 with pieces := a5 } 1#usize
            let z1 ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v35
            let v36 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z1
            let s28 := alloc.vec.Vec.deref v36
            let v37 ← keygen.joined s27 s28
            massert (roles.dealer < 3#usize)
            let (v38, index_mut_back2) ← Array.index_mut_usize out roles.dealer
            let out1 := index_mut_back2 v38
            let out2 ← Array.update out1 roles.dealer v37
            massert (roles.first < 3#usize)
            let (v39, index_mut_back3) ← Array.index_mut_usize out2 roles.first
            let out3 := index_mut_back3 v39
            let out4 ← Array.update out3 roles.first body4
            ok (core.result.Result.Ok out4, { self2 with pieces := a5 })
          | core.result.Result.Err e =>
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) body2
            ok (core.result.Result.Err e, { self2 with pieces := a5 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
              Abort) residual
          ok (r4, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame Abort)
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame Abort)
        residual
    ok (r1, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::answer]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.answer
  (self : keygen.Keygen) (roles : Roles)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  let out ← keygen.empty
  if self.party = roles.dealer
  then
    let s := alloc.vec.Vec.deref self.work.dealt1
    let v ← keygen.dealt_factors s
    let u ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let i ← Roles.a roles
    let v1 ← Array.index_usize self.pieces i
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← keygen.negated s1
    let l1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) u
    let s2 := alloc.vec.Vec.deref v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) l1
    let s3 := alloc.vec.Vec.deref v4
    let v5 ← Array.index_usize parts roles.first
    let s4 := alloc.vec.Vec.deref v5
    let (r, self1) ← keygen.Keygen.verify_first self roles 1#usize s2 s3 s4
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v6 ← keygen.Keygen.final_bytes self1 1#usize
      massert (roles.second < 3#usize)
      let (v7, index_mut_back) ← Array.index_mut_usize out roles.second
      let out1 := index_mut_back v7
      let out2 ← Array.update out1 roles.second v6
      ok (core.result.Result.Ok out2, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame Abort)
          residual
      ok (r1, self1)
  else
    if self.party = roles.first
    then
      let i ← Roles.a roles
      let v ← Array.index_usize self.work.digits i
      let s := alloc.vec.Vec.deref v
      let v1 ← keygen.bits_first s
      let u ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
      let s1 := alloc.vec.Vec.deref self.work.dealt1
      let v2 ← keygen.negated s1
      let l1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) u
      let s2 := alloc.vec.Vec.deref v3
      let v4 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) l1
      let s3 := alloc.vec.Vec.deref v4
      let v5 ← Array.index_usize parts roles.dealer
      let s4 := alloc.vec.Vec.deref v5
      let (r, self1) ← keygen.Keygen.verify_first self roles 0#usize s2 s3 s4
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v6 ← keygen.Keygen.final_bytes self1 0#usize
        massert (roles.second < 3#usize)
        let (v7, index_mut_back) ← Array.index_mut_usize out roles.second
        let out1 := index_mut_back v7
        let out2 ← Array.update out1 roles.second v6
        ok (core.result.Result.Ok out2, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r1, self1)
    else
      let (r, self1) ← keygen.Keygen.second_signer self roles parts
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok val, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r1, self1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::first_signer]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.first_signer
  (self : keygen.Keygen) (roles : Roles) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  let a ← Roles.a roles
  let c ← Roles.c roles
  let v ← keygen.Keygen.digits self a
  massert (a < 3#usize)
  let (v1, index_mut_back) ← Array.index_mut_usize self.work.digits a
  let a1 := index_mut_back v1
  let a2 ← Array.update a1 a v
  let v2 ←
    keygen.Keygen.digits { self with work := { self.work with digits := a2 } }
      c
  massert (c < 3#usize)
  let (v3, index_mut_back1) ← Array.index_mut_usize a2 c
  let a3 := index_mut_back1 v3
  let a4 ← Array.update a3 c v2
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 100#u8, 101#u8, 97#u8,
        108#u8, 116#u8
        ]))
  let i ← keygen.DEALT
  let v4 ←
    keygen.Keygen.uniform { self with work := { self.work with digits := a4 } }
      a s i
  let s1 := alloc.vec.Vec.deref v4
  let a5 ←
    keygen.Keygen.held_digest
      { self with work := { self.work with digits := a4, dealt1 := v4 } } a s1
  let a6 ← Array.update self.held self.party a5
  let s2 ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 112#u8, 105#u8, 101#u8,
        99#u8, 101#u8
        ]))
  let i1 ← keygen.COEFFS
  let v5 ←
    keygen.Keygen.uniform
      {
        self
          with
          held := a6, work := { self.work with digits := a4, dealt1 := v4 }
      } a s2 i1
  massert (a < 3#usize)
  let (v6, index_mut_back2) ← Array.index_mut_usize self.pieces a
  let a7 := index_mut_back2 v6
  let a8 ← Array.update a7 a v5
  let s3 := alloc.vec.Vec.deref v4
  let v7 ← keygen.dealt_factors s3
  let u ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v7
  let v8 ← Array.index_usize a4 c
  let s4 := alloc.vec.Vec.deref v8
  let v9 ← keygen.digit_factors s4
  let v10 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v9
  let v11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) u
  let s5 := alloc.vec.Vec.deref v11
  let v12 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) v10
  let s6 := alloc.vec.Vec.deref v12
  let v13 ← Array.index_usize a8 a
  let s7 := alloc.vec.Vec.deref v13
  let v14 ← keygen.signer_values s5 s6 s7
  let i2 ← keygen.length self.job 2#usize self.party roles.second
  let body := alloc.vec.Vec.with_capacity Std.U8 i2
  let a9 ← Array.index_usize a6 self.party
  let s8 ← lift (Array.to_slice a9)
  let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s8
  let s9 := alloc.vec.Vec.deref v14
  let body2 ← keygen.pack s9 body1
  let v15 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) u
  let s10 := alloc.vec.Vec.deref v15
  let v16 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) v10
  let s11 := alloc.vec.Vec.deref v16
  let s12 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      body2 { start := keygen.HELD }
  let r ←
    keygen.Keygen.prove
      {
        self
          with
          held := a6,
          pieces := a8,
          work := { self.work with digits := a4, dealt1 := v4, d1 := v14 }
      } roles 1#usize s10 s11 s12
  match r with
  | core.result.Result.Ok proof1 =>
    let s13 := alloc.vec.Vec.deref proof1.levels
    let body3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body2 s13
    let out ← keygen.empty
    let s14 := alloc.vec.Vec.deref proof1.digests
    let v17 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s14
    massert (roles.dealer < 3#usize)
    let (v18, index_mut_back3) ← Array.index_mut_usize out roles.dealer
    let out1 := index_mut_back3 v18
    let out2 ← Array.update out1 roles.dealer v17
    massert (roles.second < 3#usize)
    let (v19, index_mut_back4) ← Array.index_mut_usize out2 roles.second
    let out3 := index_mut_back4 v19
    let out4 ← Array.update out3 roles.second body3
    ok (core.result.Result.Ok out4,
      {
        self
          with
          held := a6,
          pieces := a8,
          work := { self.work with digits := a4, dealt1 := v4, d1 := v14 }
      })
  | core.result.Result.Err e =>
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) body2
    ok (core.result.Result.Err e,
      {
        self
          with
          held := a6,
          pieces := a8,
          work := { self.work with digits := a4, dealt1 := v4, d1 := v14 }
      })

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::deal]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.deal
  (self : keygen.Keygen) (roles : Roles) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  let a ← Roles.a roles
  let b ← Roles.b roles
  let v ← keygen.Keygen.digits self a
  let xa ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← keygen.Keygen.digits self b
  let xb ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 100#u8, 101#u8, 97#u8,
        108#u8, 116#u8
        ]))
  let i ← keygen.DEALT
  let v2 ← keygen.Keygen.uniform self a s i
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) xa
  let s1 := alloc.vec.Vec.deref v3
  let v4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) xb
  let s2 := alloc.vec.Vec.deref v4
  let s3 := alloc.vec.Vec.deref v2
  let v5 ← keygen.dealt s1 s2 s3
  let s4 := alloc.vec.Vec.deref v2
  let a1 ←
    keygen.Keygen.held_digest
      { self with work := { self.work with dealt1 := v2, dealt2 := v5 } } a s4
  let a2 ← Array.update self.held roles.first a1
  let s5 := alloc.vec.Vec.deref v5
  let a3 ←
    keygen.Keygen.held_digest
      {
        self
          with
          held := a2, work := { self.work with dealt1 := v2, dealt2 := v5 }
      } b s5
  let a4 ← Array.update a2 roles.second a3
  let s6 ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 112#u8, 105#u8, 101#u8,
        99#u8, 101#u8
        ]))
  let i1 ← keygen.COEFFS
  let v6 ←
    keygen.Keygen.uniform
      {
        self
          with
          held := a4, work := { self.work with dealt1 := v2, dealt2 := v5 }
      } a s6 i1
  massert (a < 3#usize)
  let (v7, index_mut_back) ← Array.index_mut_usize self.pieces a
  let a5 := index_mut_back v7
  let a6 ← Array.update a5 a v6
  let s7 ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 112#u8, 105#u8, 101#u8,
        99#u8, 101#u8
        ]))
  let i2 ← keygen.COEFFS
  let v8 ←
    keygen.Keygen.uniform
      {
        self
          with
          held := a4,
          pieces := a6,
          work := { self.work with dealt1 := v2, dealt2 := v5 }
      } b s7 i2
  massert (b < 3#usize)
  let (v9, index_mut_back1) ← Array.index_mut_usize a6 b
  let a7 := index_mut_back1 v9
  let a8 ← Array.update a7 b v8
  let v10 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) xa
  let s8 := alloc.vec.Vec.deref v10
  let v11 ← keygen.bits_first s8
  let u ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v11
  let v12 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) xb
  let s9 := alloc.vec.Vec.deref v12
  let v13 ← keygen.bits_second s9
  let v14 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v13
  let i3 ← keygen.length self.job 2#usize self.party roles.second
  let body := alloc.vec.Vec.with_capacity Std.U8 i3
  let s10 := alloc.vec.Vec.deref v5
  let body1 ← keygen.pack s10 body
  let v15 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) u
  let s11 := alloc.vec.Vec.deref v15
  let v16 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) v14
  let s12 := alloc.vec.Vec.deref v16
  let s13 := alloc.vec.Vec.deref body1
  let r ←
    keygen.Keygen.prove
      {
        self
          with
          held := a4,
          pieces := a8,
          work := { self.work with dealt1 := v2, dealt2 := v5 }
      } roles 0#usize s11 s12 s13
  match r with
  | core.result.Result.Ok proof1 =>
    let s14 := alloc.vec.Vec.deref proof1.levels
    let body2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s14
    let out ← keygen.empty
    let s15 := alloc.vec.Vec.deref proof1.digests
    let v17 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s15
    massert (roles.first < 3#usize)
    let (v18, index_mut_back2) ← Array.index_mut_usize out roles.first
    let out1 := index_mut_back2 v18
    let out2 ← Array.update out1 roles.first v17
    massert (roles.second < 3#usize)
    let (v19, index_mut_back3) ← Array.index_mut_usize out2 roles.second
    let out3 := index_mut_back3 v19
    let out4 ← Array.update out3 roles.second body2
    ok (core.result.Result.Ok out4,
      {
        self
          with
          held := a4,
          pieces := a8,
          work := { self.work with dealt1 := v2, dealt2 := v5 }
      })
  | core.result.Result.Err e =>
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) body1
    ok (core.result.Result.Err e,
      {
        self
          with
          held := a4,
          pieces := a8,
          work := { self.work with dealt1 := v2, dealt2 := v5 }
      })

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::start]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.start
  (self : keygen.Keygen) (roles : Roles) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  if self.party = roles.dealer
  then keygen.Keygen.deal self roles
  else
    if self.party = roles.first
    then keygen.Keygen.first_signer self roles
    else let a ← keygen.empty
         ok (core.result.Result.Ok a, self)

/-- [nunatak::keygen::session]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.session_loop0_loop0.body
  (heard : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (round : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (request : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done request)
  | some i =>
    let a ← Array.index_usize heard round
    let v ← Array.index_usize a i
    let s := alloc.vec.Vec.deref v
    let request1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 request s
    ok (cont (iter1, request1))

/-- [nunatak::keygen::session]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.session_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (heard : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (request : alloc.vec.Vec Std.U8) (round : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, request1) => keygen.session_loop0_loop0.body heard round iter1
      request1)
    (iter, request)

/-- [nunatak::keygen::session]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.session_loop0.body
  (heard : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (request : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done request)
  | some round =>
    let request1 ←
      keygen.session_loop0_loop0 { start := 0#usize, «end» := 3#usize } heard
        request round
    ok (cont (iter1, request1))

/-- [nunatak::keygen::session]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.session_loop0
  (iter : core.ops.range.Range Std.Usize)
  (heard : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (request : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, request1) => keygen.session_loop0.body heard iter1 request1)
    (iter, request)

/-- [nunatak::keygen::session]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.session
  (job : keygen.Job)
  (heard : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8
        ]))
  let request ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
      Std.U8) s
  let request1 ←
    match job with
    | keygen.Job.Generate roles =>
      do
      let i ← Roles.byte roles
      alloc.vec.Vec.push request i
    | keygen.Job.Import => alloc.vec.Vec.push request 0#u8
  let request2 ←
    keygen.session_loop0 { start := 0#usize, «end» := 2#usize } heard request1
  let s1 := alloc.vec.Vec.deref request2
  hash.sid s1

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::kem_seed]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.kem_seed
  (self : keygen.Keygen) (peer : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let seed := Array.repeat 64#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 107#u8, 101#u8, 109#u8
        ]))
  let i ← lift (UScalar.cast .U32 peer)
  let s1 ← keygen.own self.own s i
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  ok (to_slice_mut_back s3)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::decapsulate]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.decapsulate_loop0.body
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Keygen)
    keygen.Keygen)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some «from» =>
    if «from» != self.party
    then
      let v ← Array.index_usize parts «from»
      let s := alloc.vec.Vec.deref v
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let _ ← Array.index_usize self.heard 1#usize
      massert («from» < 3#usize)
      let (a, index_mut_back) ← Array.index_mut_usize self.heard 1#usize
      let (v2, index_mut_back1) ← Array.index_mut_usize a «from»
      let a1 := index_mut_back1 v2
      let a2 := index_mut_back a1
      let (a3, index_mut_back2) ← Array.index_mut_usize a2 1#usize
      let a4 ← Array.update a3 «from» v1
      let a5 := index_mut_back2 a4
      ok (cont (iter1, { self with heard := a5 }))
    else ok (cont (iter1, self))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::decapsulate]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.decapsulate_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result keygen.Keygen
  := do
  loop
    (fun (iter1, self1) => keygen.Keygen.decapsulate_loop0.body parts iter1
      self1)
    (iter, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::decapsulate]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.decapsulate_loop1.body
  (j : keygen.Job) (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize) (a4 : Array Std.U8 64#usize)
  (a5 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a6 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (a7 : Array (Array Std.U8 32#usize) 3#usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 3#usize) × Bool) ((Array (Array Std.U8 32#usize) 3#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a7, ok1))
  | some «from» =>
    let seed ←
      keygen.Keygen.kem_seed
        {
          job := j,
          party := i,
          step := i1,
          own := a,
          nonce := a1,
          heard := a2,
          held := a3,
          keys := a7,
          sid := a4,
          pieces := a5,
          work := w,
          rho := a6,
          t := v,
          pk := v1,
          t0 := v2
        } «from»
    let v3 ← Array.index_usize parts «from»
    let i2 ← ext.CT_LEN
    let i3 ← «at» + i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v3 { start := «at», «end» := i3 }
    let o1 ← ext.decapsulate seed s
    let (a8, ok2) ←
      match o1 with
      | none => ok (a7, false)
      | some key =>
        do
        let a9 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) key
        let i4 ← 3#usize - i
        let i5 ← i4 - «from»
        let a10 ← Array.update a7 i5 a9
        ok (a10, ok1)
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) seed
    ok (cont (iter1, a8, ok2))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::decapsulate]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.decapsulate_loop1
  (iter : core.ops.range.Range Std.Usize) (j : keygen.Job) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize)
  (a4 : Array (Array Std.U8 32#usize) 3#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a7 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) (ok1 : Bool)
  («at» : Std.Usize) :
  Result ((Array (Array Std.U8 32#usize) 3#usize) × Bool)
  := do
  loop
    (fun (iter1, a8, ok2) => keygen.Keygen.decapsulate_loop1.body j i i1 a a1
      a2 a3 a5 a6 w a7 v v1 v2 parts «at» iter1 a8 ok2)
    (iter, a4, ok1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::decapsulate]: loop body 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.decapsulate_loop2.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize)
  (a1 : Array (Array Std.U8 32#usize) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 3#usize)) (Array (Array Std.U8 32#usize) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a1)
  | some j =>
    if j != i
    then
      let a2 ← Array.index_usize a1 j
      let a3 ← keygen.pair_key a2 a
      let a4 ← Array.update a1 j a3
      ok (cont (iter1, a4))
    else ok (cont (iter1, a1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::decapsulate]: loop 2:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.decapsulate_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array (Array Std.U8 32#usize) 3#usize) (a1 : Array Std.U8 64#usize) :
  Result (Array (Array Std.U8 32#usize) 3#usize)
  := do
  loop
    (fun (iter1, a2) => keygen.Keygen.decapsulate_loop2.body i a1 iter1 a2)
    (iter, a)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::decapsulate]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.decapsulate
  (self : keygen.Keygen) (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result Unit Abort) × keygen.Keygen)
  := do
  let self1 ←
    keygen.Keygen.decapsulate_loop0 { start := 0#usize, «end» := 3#usize } self
      parts
  let i ← ext.CT_LEN
  let «at» ← self1.party * i
  let i1 ← self1.party + 1#usize
  let (a, ok1) ←
    keygen.Keygen.decapsulate_loop1 { start := i1, «end» := 3#usize } 
      self1.job self1.party self1.step self1.own self1.nonce self1.heard
      self1.held self1.keys self1.sid self1.pieces self1.work self1.rho 
      self1.t self1.pk self1.t0 parts true «at»
  let a1 ← keygen.session self1.job self1.heard
  let a2 ←
    keygen.Keygen.decapsulate_loop2 { start := 0#usize, «end» := 3#usize }
      self1.party a a1
  let a3 ← keygen.empty
  let a4 ← keygen.empty
  if ok1
  then
    ok (core.result.Result.Ok (),
      {
        self1
          with
          heard := (Array.make 2#usize [ a3, a4 ]), keys := a2, sid := a1
      })
  else
    ok (core.result.Result.Err Abort.Malformed,
      {
        self1
          with
          heard := (Array.make 2#usize [ a3, a4 ]), keys := a2, sid := a1
      })

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::coins]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.coins
  (self : keygen.Keygen) (peer : Std.Usize) (ek : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let mine := Array.repeat 32#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 99#u8, 111#u8, 105#u8,
        110#u8, 115#u8
        ]))
  let i ← lift (UScalar.cast .U32 peer)
  let s1 ← keygen.own self.own s i
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut mine)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let mine1 := to_slice_mut_back s3
  let coins ← hash.coins mine1 ek
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) mine1
  ok coins

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::encapsulate]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.encapsulate_loop0.body
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keygen.Keygen)
    keygen.Keygen)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some «from» =>
    if «from» != self.party
    then
      let v ← Array.index_usize parts «from»
      let s := alloc.vec.Vec.deref v
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let _ ← Array.index_usize self.heard 0#usize
      massert («from» < 3#usize)
      let (a, index_mut_back) ← Array.index_mut_usize self.heard 0#usize
      let (v2, index_mut_back1) ← Array.index_mut_usize a «from»
      let a1 := index_mut_back1 v2
      let a2 := index_mut_back a1
      let (a3, index_mut_back2) ← Array.index_mut_usize a2 0#usize
      let a4 ← Array.update a3 «from» v1
      let a5 := index_mut_back2 a4
      ok (cont (iter1, { self with heard := a5 }))
    else ok (cont (iter1, self))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::encapsulate]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.encapsulate_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result keygen.Keygen
  := do
  loop
    (fun (iter1, self1) => keygen.Keygen.encapsulate_loop0.body parts iter1
      self1)
    (iter, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::encapsulate]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.encapsulate_loop1.body
  (j : keygen.Job) (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize) (a4 : Array Std.U8 64#usize)
  (a5 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a6 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (a7 : Array (Array Std.U8 32#usize) 3#usize)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 3#usize) × (Array (alloc.vec.Vec Std.U8) 3#usize) × Bool) ((Array
    (Array Std.U8 32#usize) 3#usize) × (Array (alloc.vec.Vec Std.U8) 3#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a7, out, ok1))
  | some «to» =>
    let i2 ← i - «to»
    let i3 ← i2 - 1#usize
    let i4 ← ext.EK_LEN
    let i5 ← i3 * i4
    let «at» ← keygen.NONCE + i5
    let v3 ← Array.index_usize parts «to»
    let i6 ← ext.EK_LEN
    let i7 ← «at» + i6
    let ek ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v3 { start := «at», «end» := i7 }
    let coins ←
      keygen.Keygen.coins
        {
          job := j,
          party := i,
          step := i1,
          own := a,
          nonce := a1,
          heard := a2,
          held := a3,
          keys := a7,
          sid := a4,
          pieces := a5,
          work := w,
          rho := a6,
          t := v,
          pk := v1,
          t0 := v2
        } «to» ek
    let o1 ← ext.encapsulate ek coins
    let (a8, out1, ok2) ←
      match o1 with
      | none => ok (a7, out, false)
      | some p =>
        do
        let (ciphertext, key) := p
        let (v4, index_mut_back) ← Array.index_mut_usize out i
        let s := alloc.vec.Vec.deref ciphertext
        let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s
        let a9 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) key
        let i8 ← 3#usize - i
        let i9 ← i8 - «to»
        let a10 ← Array.update a7 i9 a9
        let a11 := index_mut_back v5
        ok (a10, a11, ok1)
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) coins
    ok (cont (iter1, a8, out1, ok2))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::encapsulate]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.encapsulate_loop1
  (iter : core.ops.range.Range Std.Usize) (j : keygen.Job) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize)
  (a4 : Array (Array Std.U8 32#usize) 3#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a7 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) (ok1 : Bool) :
  Result ((Array (Array Std.U8 32#usize) 3#usize) × (Array (alloc.vec.Vec
    Std.U8) 3#usize) × Bool)
  := do
  loop
    (fun (iter1, a8, out1, ok2) => keygen.Keygen.encapsulate_loop1.body j i i1
      a a1 a2 a3 a5 a6 w a7 v v1 v2 parts iter1 a8 out1 ok2)
    (iter, a4, out, ok1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::encapsulate]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.encapsulate
  (self : keygen.Keygen) (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  let self1 ←
    keygen.Keygen.encapsulate_loop0 { start := 0#usize, «end» := 3#usize } self
      parts
  let out ← keygen.empty
  let (a, out1, ok1) ←
    keygen.Keygen.encapsulate_loop1 { start := 0#usize, «end» := self1.party }
      self1.job self1.party self1.step self1.own self1.nonce self1.heard
      self1.held self1.keys self1.sid self1.pieces self1.work self1.rho 
      self1.t self1.pk self1.t0 parts out true
  let v ← Array.index_usize out1 self1.party
  let s := alloc.vec.Vec.deref v
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let _ ← Array.index_usize self1.heard 1#usize
  massert (self1.party < 3#usize)
  let (a1, index_mut_back) ← Array.index_mut_usize self1.heard 1#usize
  let (v2, index_mut_back1) ← Array.index_mut_usize a1 self1.party
  let a2 := index_mut_back1 v2
  let a3 := index_mut_back a2
  let (a4, index_mut_back2) ← Array.index_mut_usize a3 1#usize
  let (_, index_mut_back3) ← Array.index_mut_usize a4 self1.party
  if ok1
  then
    let a5 := index_mut_back3 v1
    let a6 := index_mut_back2 a5
    ok (core.result.Result.Ok out1, { self1 with heard := a6, keys := a })
  else
    let a5 := index_mut_back3 v1
    let a6 := index_mut_back2 a5
    ok (core.result.Result.Err Abort.Malformed,
      { self1 with heard := a6, keys := a })

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::hello]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.hello_loop.body
  (j : keygen.Job) (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize)
  (a4 : Array (Array Std.U8 32#usize) 3#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a7 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U8) 3#usize)) (Array (alloc.vec.Vec Std.U8) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «to» =>
    let seed ←
      keygen.Keygen.kem_seed
        {
          job := j,
          party := i,
          step := i1,
          own := a,
          nonce := a1,
          heard := a2,
          held := a3,
          keys := a4,
          sid := a5,
          pieces := a6,
          work := w,
          rho := a7,
          t := v,
          pk := v1,
          t0 := v2
        } «to»
    let (v3, index_mut_back) ← Array.index_mut_usize out i
    let v4 ← ext.public_key seed
    let s := alloc.vec.Vec.deref v4
    let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v3 s
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) seed
    let a8 := index_mut_back v5
    ok (cont (iter1, a8))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::hello]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.hello_loop
  (iter : core.ops.range.Range Std.Usize) (j : keygen.Job) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 32#usize)
  (a2 : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize)
  (a3 : Array (Array Std.U8 64#usize) 3#usize)
  (a4 : Array (Array Std.U8 32#usize) 3#usize) (a5 : Array Std.U8 64#usize)
  (a6 : Array (alloc.vec.Vec Std.U32) 3#usize) (w : keygen.Work)
  (a7 : Array Std.U8 32#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32)
  (out : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (Array (alloc.vec.Vec Std.U8) 3#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.Keygen.hello_loop.body j i i1 a a1 a2 a3 a4 a5
      a6 w a7 v v1 v2 iter1 out1)
    (iter, out)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::hello]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.hello
  (self : keygen.Keygen) :
  Result ((Array (alloc.vec.Vec Std.U8) 3#usize) × keygen.Keygen)
  := do
  let out ← keygen.empty
  let (v, index_mut_back) ← Array.index_mut_usize out self.party
  let s ← lift (Array.to_slice self.nonce)
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
  let i ← self.party + 1#usize
  let a := index_mut_back v1
  let out1 ←
    keygen.Keygen.hello_loop { start := i, «end» := 3#usize } self.job
      self.party self.step self.own self.nonce self.heard self.held self.keys
      self.sid self.pieces self.work self.rho self.t self.pk self.t0 a
  let v2 ← Array.index_usize out1 self.party
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let _ ← Array.index_usize self.heard 0#usize
  massert (self.party < 3#usize)
  let (a1, index_mut_back1) ← Array.index_mut_usize self.heard 0#usize
  let (v4, index_mut_back2) ← Array.index_mut_usize a1 self.party
  let a2 := index_mut_back2 v4
  let a3 := index_mut_back1 a2
  let (a4, index_mut_back3) ← Array.index_mut_usize a3 0#usize
  let a5 ← Array.update a4 self.party v3
  let a6 := index_mut_back3 a5
  ok (out1, { self with heard := a6 })

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::act]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.act
  (self : keygen.Keygen) (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result ((core.result.Result (Array (alloc.vec.Vec Std.U8) 3#usize) Abort) ×
    keygen.Keygen)
  := do
  match self.step.val with
  | 0 =>
    let (a, self1) ← keygen.Keygen.hello self
    ok (core.result.Result.Ok a, self1)
  | 1 => keygen.Keygen.encapsulate self parts
  | 2 =>
    match self.job with
    | keygen.Job.Generate roles =>
      let (r, self1) ← keygen.Keygen.decapsulate self parts
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        keygen.Keygen.start self1 roles
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r1, self1)
    | keygen.Job.Import =>
      let (r, self1) ← keygen.Keygen.decapsulate self parts
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (a, self2) ← keygen.Keygen.t_openings self1
        ok (core.result.Result.Ok a, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r1, self1)
  | 3 =>
    match self.job with
    | keygen.Job.Generate roles => keygen.Keygen.answer self roles parts
    | keygen.Job.Import =>
      let i ← self.party + 1#usize
      let i1 ← i % 3#usize
      let v ← Array.index_usize parts i1
      let s := alloc.vec.Vec.deref v
      let i2 ← self.party + 2#usize
      let i3 ← i2 % 3#usize
      let v1 ← Array.index_usize parts i3
      let s1 := alloc.vec.Vec.deref v1
      let (r, self1) ← keygen.Keygen.take_t self s s1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← keygen.Keygen.echo self1
        ok (core.result.Result.Ok a, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r1, self1)
  | 4 =>
    match self.job with
    | keygen.Job.Generate roles => keygen.Keygen.settle self roles parts
    | keygen.Job.Import => ok (core.result.Result.Err Abort.Order, self)
  | 5 =>
    match self.job with
    | keygen.Job.Generate roles =>
      let (r, self1) ← keygen.Keygen.close self roles parts
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        if self1.party = roles.dealer
        then let a ← keygen.empty
             ok (core.result.Result.Ok a, self1)
        else
          let a ← keygen.Keygen.rho_openings self1
          ok (core.result.Result.Ok a, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r1, self1)
    | keygen.Job.Import => ok (core.result.Result.Err Abort.Order, self)
  | 6 =>
    match self.job with
    | keygen.Job.Generate roles => keygen.Keygen.dealer_opens self roles parts
    | keygen.Job.Import => ok (core.result.Result.Err Abort.Order, self)
  | 7 =>
    match self.job with
    | keygen.Job.Generate roles => keygen.Keygen.signers_open self roles parts
    | keygen.Job.Import => ok (core.result.Result.Err Abort.Order, self)
  | 8 =>
    match self.job with
    | keygen.Job.Generate roles =>
      let (r, self1) ← keygen.Keygen.last_piece self roles parts
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← keygen.Keygen.echo self1
        ok (core.result.Result.Ok a, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array (alloc.vec.Vec Std.U8) 3#usize) (core.convert.FromSame
            Abort) residual
        ok (r1, self1)
    | keygen.Job.Import => ok (core.result.Result.Err Abort.Order, self)
  | _ => ok (core.result.Result.Err Abort.Order, self)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::advance]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.advance
  (self : keygen.Keygen) (incoming : Slice Std.U8) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i ← keygen.last_step self.job
  if self.step >= i
  then ok (core.result.Result.Err Abort.Order)
  else
    let (r, self1) ← keygen.Keygen.receive self incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (out, self2) ← keygen.Keygen.act self1 val
      let _ ← keygen.wipe val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch out
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (reply, _) ← keygen.Keygen.send self2 val1
        let i1 ← self2.step + 1#usize
        ok (core.result.Result.Ok ({ self2 with step := i1 }, reply))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::round]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.round
  (self : keygen.Keygen) (incoming : Slice Std.U8) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  if self.step = 1#usize
  then ok (core.result.Result.Err Abort.Order)
  else
    if self.step = 2#usize
    then ok (core.result.Result.Err Abort.Order)
    else keygen.Keygen.advance self incoming

/-- [nunatak::keygen::{nunatak::keygen::Listed}::round]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Listed.round
  (self : keygen.Listed) (incoming : Slice Std.U8) :
  Result (core.result.Result (keygen.Listed × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let r ← keygen.Keygen.round self.state incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (state, reply) := val
    ok (core.result.Result.Ok ({ self with state }, reply))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Listed × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [nunatak::keygen::head]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.head
  (party1 : Std.Usize) (digest : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 98#u8, 111#u8, 117#u8,
        110#u8, 100#u8
        ]))
  let out ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
      Std.U8) s
  let i ← lift (UScalar.cast .U8 party1)
  let out1 ← alloc.vec.Vec.push out i
  let s1 ← lift (Array.to_slice digest)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [nunatak::keygen::run_digest]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.run_digest_loop0.body
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (data : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some i =>
    let v ← Array.index_usize keys i
    let i1 := alloc.vec.Vec.len v
    let i2 ← lift (UScalar.cast .U64 i1)
    let a ← lift (core.num.U64.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s
    let v1 ← Array.index_usize keys i
    let s1 := alloc.vec.Vec.deref v1
    let data2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data1 s1
    ok (cont (iter1, data2))

/-- [nunatak::keygen::run_digest]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.run_digest_loop0
  (iter : core.ops.range.Range Std.Usize)
  (keys : Array (alloc.vec.Vec Std.U8) 3#usize) (data : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, data1) => keygen.run_digest_loop0.body keys iter1 data1)
    (iter, data)

/-- [nunatak::keygen::run_digest]: loop body 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.run_digest_loop1.body
  (heard : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (data : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some i =>
    let v ← Array.index_usize heard i
    let s := alloc.vec.Vec.deref v
    let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s
    ok (cont (iter1, data1))

/-- [nunatak::keygen::run_digest]: loop 1:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.run_digest_loop1
  (iter : core.ops.range.Range Std.Usize)
  (heard : Array (alloc.vec.Vec Std.U8) 3#usize) (data : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, data1) => keygen.run_digest_loop1.body heard iter1 data1)
    (iter, data)

/-- [nunatak::keygen::run_digest]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.run_digest
  (job : keygen.Job) (keys : Array (alloc.vec.Vec Std.U8) 3#usize)
  (heard : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8, 114#u8, 117#u8, 110#u8
        ]))
  let data ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.new
      Std.U8) s
  let data1 ←
    match job with
    | keygen.Job.Generate roles =>
      do
      let i ← Roles.byte roles
      alloc.vec.Vec.push data i
    | keygen.Job.Import => alloc.vec.Vec.push data 0#u8
  let data2 ←
    keygen.run_digest_loop0 { start := 0#usize, «end» := 3#usize } keys data1
  let data3 ←
    keygen.run_digest_loop1 { start := 0#usize, «end» := 3#usize } heard data2
  let s1 := alloc.vec.Vec.deref data3
  hash.sid s1

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::bind]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.bind
  (self : keygen.Keygen) (keys : Array (alloc.vec.Vec Std.U8) 3#usize)
  (incoming : Slice Std.U8) :
  Result (core.result.Result (keygen.Bound × (alloc.vec.Vec Std.U8)) Abort)
  := do
  if self.step != 1#usize
  then ok (core.result.Result.Err Abort.Order)
  else
    let b ← keygen.distinct keys
    if b
    then
      let r ← keygen.Keygen.advance self incoming
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (state, ciphertexts) := val
        let a ← Array.index_usize state.heard 0#usize
        let digest ← keygen.run_digest state.job keys a
        let reply ← keygen.head state.party digest
        let s := alloc.vec.Vec.deref ciphertexts
        let reply1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 reply s
        ok (core.result.Result.Ok ({ state, digest }, reply1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (keygen.Bound × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
    else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::keygen::{nunatak::keygen::Listed}::bind]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Listed.bind
  (self : keygen.Listed) (incoming : Slice Std.U8) :
  Result (core.result.Result (keygen.Bound × (alloc.vec.Vec Std.U8)) Abort)
  := do
  keygen.Keygen.bind self.state self.keys incoming

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::sid]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.impl.sid
  (self : keygen.Keygen) : Result (Option (Array Std.U8 64#usize)) := do
  let a := Array.repeat 64#usize 0#u8
  let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.sid a
  if b
  then ok none
  else ok (some self.sid)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::share]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.share_loop.body
  (self : keygen.Keygen) (iter : core.ops.range.Range Std.Usize)
  (s1 : Array (alloc.vec.Vec Std.U32) 3#usize)
  (s2 : Array (alloc.vec.Vec Std.U32) 3#usize)
  (salts : Array (Array Std.U8 32#usize) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 3#usize) × (Array (alloc.vec.Vec Std.U32) 3#usize) × (Array (Array
    Std.U8 32#usize) 3#usize)) (keygen.Keygen × (Array (alloc.vec.Vec Std.U32)
    3#usize) × (Array (alloc.vec.Vec Std.U32) 3#usize) × (Array (Array Std.U8
    32#usize) 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, s1, s2, salts))
  | some j =>
    if j != self.party
    then
      let v ← Array.index_usize self.pieces j
      let i ← keygen.S1_LEN
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U32) v { «end» := i }
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
      massert (j < 3#usize)
      let (v2, index_mut_back) ← Array.index_mut_usize s1 j
      let s11 := index_mut_back v2
      let a ← Array.update s11 j v1
      let v3 ← Array.index_usize self.pieces j
      let i1 ← keygen.S1_LEN
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U32) v3 { start := i1 }
      let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s3
      massert (j < 3#usize)
      let (v5, index_mut_back1) ← Array.index_mut_usize s2 j
      let s21 := index_mut_back1 v5
      let a1 ← Array.update s21 j v4
      let a2 ← keygen.Keygen.salt_of self j
      let a3 ← Array.update salts j a2
      ok (cont (iter1, a, a1, a3))
    else ok (cont (iter1, s1, s2, salts))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::share]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.share_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (s1 : Array (alloc.vec.Vec Std.U32) 3#usize)
  (s2 : Array (alloc.vec.Vec Std.U32) 3#usize)
  (salts : Array (Array Std.U8 32#usize) 3#usize) :
  Result (keygen.Keygen × (Array (alloc.vec.Vec Std.U32) 3#usize) × (Array
    (alloc.vec.Vec Std.U32) 3#usize) × (Array (Array Std.U8 32#usize) 3#usize))
  := do
  loop
    (fun (iter1, s11, s21, salts1) => keygen.Keygen.share_loop.body self iter1
      s11 s21 salts1)
    (iter, s1, s2, salts)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::share]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.share
  (self : keygen.Keygen) («seal» : Array Std.U8 64#usize) :
  Result keygen.Share
  := do
  let a := Array.repeat 32#usize 0#u8
  let salts := Array.repeat 3#usize a
  let (self1, s1, s2, salts1) ←
    keygen.Keygen.share_loop { start := 0#usize, «end» := 3#usize } self
      (Array.make 3#usize [
        alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new
        Std.U32
        ])
      (Array.make 3#usize [
        alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new
        Std.U32
        ]) salts
  let s := alloc.vec.Vec.deref self1.pk
  let pk ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s3 := alloc.vec.Vec.deref self1.t0
  let t0 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s3
  ok
    {
      party := self1.party,
      keys := self1.keys,
      s1,
      s2,
      pk,
      t0,
      salts := salts1,
      «seal»
    }

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::keep]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.Keygen.keep_loop.body
  (self : keygen.Keygen) (parts : Array (alloc.vec.Vec Std.U8) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (keygen.Keygen
    × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, ok1))
  | some j =>
    if j != self.party
    then
      let a ← keygen.Keygen.echo_tag self j self.party
      let s ← lift (Array.to_slice a)
      let v ← Array.index_usize parts j
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v { «end» := keygen.ECHO }
      let b ← keygen.same s s1
      ok (cont (iter1, ok1 && b))
    else ok (cont (iter1, ok1))

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::keep]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.Keygen.keep_loop
  (iter : core.ops.range.Range Std.Usize) (self : keygen.Keygen)
  (parts : Array (alloc.vec.Vec Std.U8) 3#usize) (ok1 : Bool) :
  Result (keygen.Keygen × Bool)
  := do
  loop
    (fun (iter1, ok2) => keygen.Keygen.keep_loop.body self parts iter1 ok2)
    (iter, ok1)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::keep]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.keep
  (self : keygen.Keygen) (parts : Array (alloc.vec.Vec Std.U8) 3#usize) :
  Result (core.result.Result keygen.Share Abort)
  := do
  let (self1, ok1) ←
    keygen.Keygen.keep_loop { start := 0#usize, «end» := 3#usize } self parts
      true
  let b ← ct.open core.core.marker.CopyBool ok1
  if b
  then
    let i ← self1.party + 1#usize
    let i1 ← i % 3#usize
    let v ← Array.index_usize parts i1
    let first ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := keygen.ECHO }
    let i2 ← self1.party + 2#usize
    let i3 ← i2 % 3#usize
    let v1 ← Array.index_usize parts i3
    let second ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := keygen.ECHO }
    let b1 ← keygen.same first second
    let b2 ← ct.open core.core.marker.CopyBool b1
    if b2
    then
      let «seal» := Array.repeat 64#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut «seal»)
      let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s first
      let seal1 := to_slice_mut_back s1
      let s2 ← keygen.Keygen.share self1 seal1
      ok (core.result.Result.Ok s2)
    else ok (core.result.Result.Err Abort.Key)
  else ok (core.result.Result.Err Abort.Mac)

/-- [nunatak::keygen::{nunatak::keygen::Keygen}::finish]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Keygen.finish
  (self : keygen.Keygen) (incoming : Slice Std.U8) :
  Result (core.result.Result keygen.Share Abort)
  := do
  let i ← keygen.last_step self.job
  if self.step != i
  then ok (core.result.Result.Err Abort.Order)
  else
    let (r, self1) ← keygen.Keygen.receive self incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let kept ← keygen.Keygen.keep self1 val
      let _ ← keygen.wipe val
      ok kept
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keygen.Share (core.convert.FromSame Abort) residual

/-- [nunatak::keygen::others]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.others (party1 : Std.Usize) : Result (Std.Usize × Std.Usize) := do
  match party1.val with
  | 0 => ok (1#usize, 2#usize)
  | 1 => ok (0#usize, 2#usize)
  | _ => ok (0#usize, 1#usize)

/-- [nunatak::keygen::{nunatak::keygen::Bound}::names_this_run]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Bound.names_this_run
  (self : keygen.Bound) («from» : Std.Usize) (message : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len message
  let i1 ← keygen.length self.state.job 1#usize «from» self.state.party
  let i2 ← keygen.HEAD
  let i3 ← i2 + i1
  if i != i3
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i4 ← keygen.HEAD
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
        { «end» := i4 }
    let v ← keygen.head «from» self.digest
    let s1 := alloc.vec.Vec.deref v
    let b ← keygen.same s s1
    let b1 ← ct.open core.core.marker.CopyBool b
    if b1
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Order)

/-- [nunatak::keygen::{nunatak::keygen::Bound}::checked]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.Bound.checked
  (self : keygen.Bound) (first : Slice Std.U8) (second : Slice Std.U8) :
  Result (core.result.Result (keygen.Keygen × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let (lower, higher) ← keygen.others self.state.party
  let r ← keygen.Bound.names_this_run self lower first
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← keygen.Bound.names_this_run self higher second
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let input ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) 2#u8
      let i ← keygen.HEAD
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) first
          { start := i }
      let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
      let i1 ← keygen.HEAD
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) second
          { start := i1 }
      let input2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 s1
      let s2 := alloc.vec.Vec.deref input2
      keygen.Keygen.advance self.state s2
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (keygen.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
      residual

/-- [nunatak::keygen::below_q]: loop body 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop_body]
def _root_.nunatak.keygen.below_q_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (above : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done above)
  | some i =>
    let i1 ← mldsa.ring.Q - 1#u32
    let i2 ← Slice.index_usize values i
    let i3 ← lift (core.num.U32.wrapping_sub i1 i2)
    let i4 ← Slice.index_usize values i
    let i5 ← lift (i3 ||| i4)
    let i6 ← i5 >>> 31#i32
    let above1 ← lift (above ||| i6)
    ok (cont (iter1, above1))

/-- [nunatak::keygen::below_q]: loop 0:
    Source: 'nunatak/src/keygen.rs' -/
@[rust_loop]
def _root_.nunatak.keygen.below_q_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (above : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, above1) => keygen.below_q_loop.body values iter1 above1)
    (iter, above)

/-- [nunatak::keygen::below_q]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.below_q (values : Slice Std.U32) : Result Bool := do
  let i := Slice.len values
  let above ← keygen.below_q_loop { start := 0#usize, «end» := i } values 0#u32
  let i1 ← ct.open core.marker.CopyU32 above
  ok (i1 = 0#u32)

/-- [nunatak::keygen::seal]:
    Source: 'nunatak/src/keygen.rs' -/
def _root_.nunatak.keygen.seal
  (salt : Array Std.U8 32#usize) (s1 : Slice Std.U32) (s2 : Slice Std.U32) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let i := Slice.len s1
  let i1 ← keygen.S1_LEN
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len s2
    let i3 ← keygen.S2_LEN
    if i2 != i3
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let b ← keygen.below_q s1
      if b
      then
        let b1 ← keygen.below_q s2
        if b1
        then let a ← keygen.sealed salt s1 s2
             ok (core.result.Result.Ok a)
        else ok (core.result.Result.Err Abort.Malformed)
      else ok (core.result.Result.Err Abort.Malformed)

end nunatak
